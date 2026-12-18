-- Prove2me | solution 1 for CarbonPricingTraffic.section_4_3_equilibrium_travel_times_continuous
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T09:55:16.005175+00:00
-- url     : https://prove2.me/submissions/a78bc917-0d34-4eb5-998f-dbf3a3b436cc

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials
import Theorems.hex_cd.hex_ea.Thm_CarbonPricingTraffic_lemma_3_1_wardrop_existence
import Theorems.hex_34.hex_08.Thm_CarbonPricingTraffic_section_3_1_wardrop_closed_graph
import Theorems.hex_20.hex_3d.Thm_CarbonPricingTraffic_proposition_4_1_equilibrium_costs_unique

namespace CarbonPricingTraffic.Aux

open Inst

lemma feasible_closed (N : Inst) : IsClosed N.feasible := by
  have h1 : IsClosed {x : N.Flow | ∀ ip, 0 ≤ x ip} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun ip => isClosed_le continuous_const (continuous_apply ip)
  have h2 : IsClosed {x : N.Flow | ∀ i, ∑ p : N.P i, x ⟨i, p⟩ = N.d i} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun i => isClosed_eq
      (continuous_finsetSum _ fun p _ => continuous_apply _) continuous_const
  exact h1.inter h2

lemma feasible_le (N : Inst) {x : N.Flow} (hx : x ∈ N.feasible) (ip : N.Path) :
    x ip ≤ N.d ip.1 := by
  obtain ⟨i, p⟩ := ip
  rw [← hx.2 i]
  exact Finset.single_le_sum (f := fun q : N.P i => x ⟨i, q⟩) (fun q _ => hx.1 ⟨i, q⟩)
    (Finset.mem_univ p)

lemma feasible_compact (N : Inst) : IsCompact N.feasible := by
  refine (isCompact_Icc (a := (0 : N.Flow)) (b := fun ip => N.d ip.1)).of_isClosed_subset
    (feasible_closed N) fun x hx => ⟨fun ip => hx.1 ip, fun ip => feasible_le N hx ip⟩

lemma feasible_nonempty (N : Inst) : N.feasible.Nonempty := by
  classical
  let p0 : ∀ i, N.P i := fun i => Classical.arbitrary _
  refine ⟨fun ip => if ip.2 = p0 ip.1 then N.d ip.1 else 0, fun ip => ?_, fun i => ?_⟩
  · dsimp only; split_ifs
    · exact (N.d_pos _).le
    · exact le_refl _
  · simp

lemma feasible_convex (N : Inst) : Convex ℝ N.feasible := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun ip => ?_, fun i => ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hx.1 ip)) (mul_nonneg hb (hy.1 ip))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hx.2 i, hy.2 i]
    rw [← add_mul, hab, one_mul]

/-- linear functionals are continuous -/
lemma continuous_lin {N : Inst} (c : N.Flow) : Continuous fun x : N.Flow => ∑ ip, c ip * x ip :=
  continuous_finsetSum _ fun ip _ => continuous_const.mul (continuous_apply ip)

/-- a pairing of converging sequences converges -/
lemma tendsto_pair {κ : Type} [Fintype κ] {c x : ℕ → κ → ℝ} {c₀ x₀ : κ → ℝ}
    (hc : Filter.Tendsto c Filter.atTop (nhds c₀)) (hx : Filter.Tendsto x Filter.atTop (nhds x₀)) :
    Filter.Tendsto (fun n => ∑ ip, c n ip * x n ip) Filter.atTop (nhds (∑ ip, c₀ ip * x₀ ip)) :=
  tendsto_finsetSum _ fun ip _ =>
    ((continuous_apply ip).tendsto _ |>.comp hc).mul ((continuous_apply ip).tendsto _ |>.comp hx)

/-- composition with a function continuous on `F` -/
lemma tendsto_on {N : Inst} {f : N.Flow → N.Flow} (hf : ContinuousOn f N.feasible)
    {x : ℕ → N.Flow} {x₀ : N.Flow} (hxF : ∀ n, x n ∈ N.feasible) (hx₀ : x₀ ∈ N.feasible)
    (hx : Filter.Tendsto x Filter.atTop (nhds x₀)) :
    Filter.Tendsto (fun n => f (x n)) Filter.atTop (nhds (f x₀)) :=
  (hf x₀ hx₀).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hx, Filter.Eventually.of_forall hxF⟩)

end CarbonPricingTraffic.Aux

open CarbonPricingTraffic CarbonPricingTraffic.Aux in
theorem solution (N : Inst) {J : Type} [Fintype J]
    (τ : N.Flow → N.Flow) (hτ : ContinuousOn τ N.feasible) (Φ : N.Flow → ℝ)
    (hΦ : IsConvexPotential N.feasible Φ τ) (g0 : J → N.Path → ℝ) :
    ∃ T : (J → ℝ) → N.Flow, Continuous T ∧
      ∀ l : J → ℝ, (N.WE τ (Inst.constExt g0) l).Nonempty ∧
        ∀ x ∈ N.WE τ (Inst.constExt g0) l, τ x = T l := by
  classical
  have hne : ∀ l : J → ℝ, (N.WE τ (Inst.constExt g0) l).Nonempty := by
    intro l
    have hpc : Inst.pricedCost τ (Inst.constExt g0) l = fun x ip => τ x ip + ∑ j, l j * g0 j ip :=
      rfl
    have hc : ContinuousOn (Inst.pricedCost τ (Inst.constExt g0) l) N.feasible := by
      rw [hpc]
      exact continuousOn_pi.2 fun ip =>
        ((continuous_apply ip).comp_continuousOn hτ).add continuousOn_const
    obtain ⟨x, -, -, hW⟩ := lemma_3_1_wardrop_existence N _ hc
    exact ⟨x, hW⟩
  choose X hX using hne
  have uniq : ∀ l, ∀ x ∈ N.WE τ (Inst.constExt g0) l, τ x = τ (X l) := fun l x hx =>
    ((proposition_4_1_equilibrium_costs_unique N τ Φ hΦ g0).2 l x hx (X l) (hX l)).1
  have hgc : ∀ j, ContinuousOn (Inst.constExt g0 j) N.feasible := fun j => continuousOn_const
  refine ⟨fun l => τ (X l), ?_, fun l => ⟨⟨X l, hX l⟩, uniq l⟩⟩
  rw [continuous_iff_seqContinuous]
  intro ls l0 hls
  apply Filter.tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨a, ha, φ, hφ, hlim⟩ :=
    (feasible_compact N).tendsto_subseq (x := fun n => X (ls (ns n))) (fun n => (hX _).1)
  refine ⟨φ, ?_⟩
  have hl' : Filter.Tendsto (fun n => ls (ns (φ n))) Filter.atTop (nhds l0) :=
    hls.comp (hns.comp hφ.tendsto_atTop)
  have ha' : a ∈ N.WE τ (Inst.constExt g0) l0 :=
    section_3_1_wardrop_closed_graph N τ hτ (Inst.constExt g0) hgc (fun n => ls (ns (φ n)))
      (fun n => X (ls (ns (φ n)))) l0 a hl' hlim (fun n => hX _)
  have ht := tendsto_on hτ (x := fun n => X (ls (ns (φ n)))) (fun n => (hX _).1) ha hlim
  rw [uniq l0 a ha'] at ht
  exact ht
