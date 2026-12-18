-- Prove2me | solution 1 for CarbonPricingTraffic.lemma_4_1_potential_price_ray
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:03:47.400483+00:00
-- url     : https://prove2.me/submissions/23677b0f-3689-4cec-9e38-5c56d31e0680

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials
import Theorems.hex_c7.hex_4b.Thm_CarbonPricingTraffic_proposition_4_1
import Theorems.hex_7c.hex_7e.Thm_CarbonPricingTraffic_lemma_4_1_potential_monotone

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

namespace CarbonPricingTraffic.C51

open Filter Topology Set

theorem uniqueDiffOn_orthant {ι : Type} [Fintype ι] : UniqueDiffOn ℝ (Ici (0 : ι → ℝ)) := by
  refine uniqueDiffOn_convex (convex_Ici (0 : ι → ℝ)) ⟨fun _ => 1, ?_⟩
  rw [mem_interior]
  refine ⟨Set.pi Set.univ (fun _ => Ioi 0), fun y hy => ?_,
    isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioi), fun i _ => by simp⟩
  exact fun i => (hy i (Set.mem_univ i)).le


/-- `Φ + t Ψ` is a convex potential of `τ + t g` for `t ≥ 0`. -/
theorem pot_add (N : Inst) (τ : N.Flow → N.Flow) (Φ : N.Flow → ℝ)
    (hΦ : IsConvexPotential N.feasible Φ τ) (g : N.Flow → N.Flow) (Ψ : N.Flow → ℝ)
    (hΨ : IsConvexPotential N.feasible Ψ g) (t : ℝ) (ht : 0 ≤ t) :
    IsConvexPotential N.feasible (fun x => Φ x + t * Ψ x)
      (Inst.pricedCost τ (fun (_ : Unit) => g) (fun _ => t)) := by
  obtain ⟨⟨hdΦ, hgΦ⟩, hcΦ⟩ := hΦ
  obtain ⟨⟨hdΨ, hgΨ⟩, hcΨ⟩ := hΨ
  refine ⟨⟨hdΦ.add (hdΨ.const_mul t), fun x hx a => ?_⟩, ?_⟩
  · have hx0 : x ∈ Ici (0 : N.Flow) := hx.1
    have h1 : HasFDerivWithinAt (fun x => Φ x + t * Ψ x)
        (fderivWithin ℝ Φ (Ici 0) x + t • fderivWithin ℝ Ψ (Ici 0) x) (Ici 0) x :=
      (hdΦ x hx0).hasFDerivWithinAt.add ((hdΨ x hx0).hasFDerivWithinAt.const_mul t)
    rw [h1.fderivWithin (uniqueDiffOn_orthant x hx0), ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, hgΦ x hx a, hgΨ x hx a, smul_eq_mul]
    simp only [Inst.pricedCost, Fintype.univ_unit, Finset.sum_singleton]
  · exact hcΦ.add (hcΨ.smul ht)

end CarbonPricingTraffic.C51

open CarbonPricingTraffic CarbonPricingTraffic.C51 in
theorem solution (N : Inst) (τ : N.Flow → N.Flow) (Φ : N.Flow → ℝ)
    (hΦ : IsConvexPotential N.feasible Φ τ) (g : N.Flow → N.Flow) (Ψ : N.Flow → ℝ)
    (hΨ : IsConvexPotential N.feasible Ψ g) (B : ℝ) :
    IsClosed {t : ℝ | 0 ≤ t ∧ ∃ x ∈ N.WE τ (fun (_ : Unit) => g) (fun _ => t), Ψ x ≤ B} ∧
      (∀ t μ, t ∈ {t : ℝ | 0 ≤ t ∧ ∃ x ∈ N.WE τ (fun (_ : Unit) => g) (fun _ => t), Ψ x ≤ B} →
        t < μ → (N.WE τ (fun (_ : Unit) => g) (fun _ => μ)).Nonempty ∧
          ∀ x ∈ N.WE τ (fun (_ : Unit) => g) (fun _ => μ), Ψ x ≤ B) ∧
      ((∃ y ∈ N.feasible, Ψ y < B) → ∃ t₀ : ℝ, 0 ≤ t₀ ∧
        {t : ℝ | 0 ≤ t ∧ ∃ x ∈ N.WE τ (fun (_ : Unit) => g) (fun _ => t), Ψ x ≤ B} = Set.Ici t₀) := by
  set S := {t : ℝ | 0 ≤ t ∧ ∃ x ∈ N.WE τ (fun (_ : Unit) => g) (fun _ => t), Ψ x ≤ B} with hS
  have hK := CarbonPricingTraffic.Aux.feasible_compact N
  have hFne := CarbonPricingTraffic.Aux.feasible_nonempty N
  have hsub : N.feasible ⊆ Set.Ici (0 : N.Flow) := fun z hz => (fun ip => hz.1 ip : (0 : N.Flow) ≤ z)
  have hΦc : ContinuousOn Φ N.feasible := hΦ.1.1.continuousOn.mono hsub
  have hΨc : ContinuousOn Ψ N.feasible := hΨ.1.1.continuousOn.mono hsub
  have hWE : ∀ t, 0 ≤ t → ∀ z ∈ N.feasible,
      (z ∈ N.WE τ (fun (_ : Unit) => g) (fun _ => t) ↔
        ∀ y ∈ N.feasible, Φ z + t * Ψ z ≤ Φ y + t * Ψ y) := fun t ht z hz =>
    (proposition_4_1 N _ _ (pot_add N τ Φ hΦ g Ψ hΨ t ht)).1 z hz
  have hne : ∀ t, 0 ≤ t → (N.WE τ (fun (_ : Unit) => g) (fun _ => t)).Nonempty := fun t ht =>
    (proposition_4_1 N _ _ (pot_add N τ Φ hΦ g Ψ hΨ t ht)).2.1
  -- 2. upward closure
  have hup : ∀ t μ, t ∈ S → t < μ → (N.WE τ (fun (_ : Unit) => g) (fun _ => μ)).Nonempty ∧
      ∀ x ∈ N.WE τ (fun (_ : Unit) => g) (fun _ => μ), Ψ x ≤ B := by
    rintro t μ ⟨ht, x, hx, hxB⟩ htμ
    exact ⟨hne μ (ht.trans htμ.le), fun z hz =>
      ((lemma_4_1_potential_monotone N τ Φ hΦ g Ψ hΨ t μ ht htμ x z hx hz).1).trans hxB⟩
  -- 1. closedness, by compactness of `F`
  have hclosed : IsClosed S := by
    refine IsSeqClosed.isClosed fun {ts} {t} hts hlim => ?_
    choose hts0 xs hxs hxsB using hts
    have hxF : ∀ n, xs n ∈ N.feasible := fun n => (hxs n).1
    obtain ⟨x, hxF0, φ, hφ, hconv⟩ := hK.tendsto_subseq hxF
    have ht0 : 0 ≤ t := ge_of_tendsto' hlim hts0
    have hlimφ : Filter.Tendsto (fun n => ts (φ n)) Filter.atTop (nhds t) :=
      hlim.comp hφ.tendsto_atTop
    have hxφF : ∀ n, xs (φ n) ∈ N.feasible := fun n => hxF (φ n)
    have hin : Filter.Tendsto (fun n => xs (φ n)) Filter.atTop (nhdsWithin x N.feasible) :=
      tendsto_nhdsWithin_iff.2 ⟨hconv, Filter.Eventually.of_forall hxφF⟩
    have hΦl : Filter.Tendsto (fun n => Φ (xs (φ n))) Filter.atTop (nhds (Φ x)) :=
      (hΦc x hxF0).tendsto.comp hin
    have hΨl : Filter.Tendsto (fun n => Ψ (xs (φ n))) Filter.atTop (nhds (Ψ x)) :=
      (hΨc x hxF0).tendsto.comp hin
    refine ⟨ht0, x, (hWE t ht0 x hxF0).2 fun y hy => ?_, ?_⟩
    · have h : ∀ n, Φ (xs (φ n)) + ts (φ n) * Ψ (xs (φ n)) ≤ Φ y + ts (φ n) * Ψ y := fun n =>
        (hWE _ (hts0 _) _ (hxF _)).1 (hxs _) y hy
      exact le_of_tendsto_of_tendsto' (hΦl.add (hlimφ.mul hΨl))
        (tendsto_const_nhds.add (hlimφ.mul tendsto_const_nhds)) h
    · exact le_of_tendsto' hΨl fun n => hxsB (φ n)
  refine ⟨hclosed, hup, ?_⟩
  rintro ⟨y, hy, hyB⟩
  obtain ⟨m, hm⟩ := hK.bddBelow_image hΦc
  have hm' : ∀ z ∈ N.feasible, m ≤ Φ z := fun z hz => hm ⟨z, hz, rfl⟩
  set δ := B - Ψ y with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  set C := Φ y - m with hC
  have hC0 : 0 ≤ C := by have := hm' y hy; rw [hC]; linarith
  set t₁ := C / δ + 1 with ht₁
  have ht₁0 : 0 < t₁ := by rw [ht₁]; have := div_nonneg hC0 hδ0.le; linarith
  have ht₁S : t₁ ∈ S := by
    obtain ⟨x, hx⟩ := hne t₁ ht₁0.le
    refine ⟨ht₁0.le, x, hx, ?_⟩
    have hmin := (hWE t₁ ht₁0.le x hx.1).1 hx y hy
    have hx1 := hm' x hx.1
    have hCt : C ≤ δ * t₁ := by
      rw [ht₁, mul_add, mul_div_cancel₀ _ hδ0.ne']; linarith
    have : t₁ * Ψ x ≤ t₁ * B := by
      have h1 : t₁ * Ψ x ≤ t₁ * Ψ y + C := by rw [hC]; linarith
      have h2 : t₁ * Ψ y = t₁ * (B - δ) := by rw [hδ]; ring
      nlinarith
    exact le_of_mul_le_mul_left this ht₁0
  have hSne : S.Nonempty := ⟨t₁, ht₁S⟩
  have hbdd : BddBelow S := ⟨0, fun t ht => ht.1⟩
  have ht₀S : sInf S ∈ S := hclosed.csInf_mem hSne hbdd
  refine ⟨sInf S, ht₀S.1, Set.Subset.antisymm (fun t ht => csInf_le hbdd ht) fun μ hμ => ?_⟩
  rcases (Set.mem_Ici.1 hμ).lt_or_eq with hlt | heq
  · obtain ⟨⟨x, hx⟩, hall⟩ := hup _ μ ht₀S hlt
    exact ⟨ht₀S.1.trans hlt.le, x, hx, hall x hx⟩
  · rw [← heq]; exact ht₀S
