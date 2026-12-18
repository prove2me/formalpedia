-- Prove2me | solution 1 for CarbonPricingTraffic.section_5_3_prices_dual_maximizers
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T03:35:03.009482+00:00
-- url     : https://prove2.me/submissions/960f1524-936c-47d0-a9d3-338191708a03

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials
import Definitions.hex_72.hex_da.Def_CarbonPricingTraffic_CreditScheme
import Theorems.hex_42.hex_52.Thm_CarbonPricingTraffic_section_4_1_constant_externalities
import Theorems.hex_1e.hex_7a.Thm_CarbonPricingTraffic_section_5_3_market_equilibrium_iff_optimal
import Theorems.hex_c7.hex_4b.Thm_CarbonPricingTraffic_proposition_4_1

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

open Classical in
/-- `Φ + t G` is a convex potential of `c^t` (single class, constant externalities, `t ≥ 0`). -/
theorem pot_price (N : Inst) (τ : N.Flow → N.Flow) (Φ : N.Flow → ℝ)
    (hΦ : IsConvexPotential N.feasible Φ τ) (g0 : N.Path → ℝ) (t : ℝ) (ht : 0 ≤ t) :
    IsConvexPotential N.feasible (fun x => Φ x + t * N.G1 g0 x)
      (Inst.pricedCost τ (N.single g0) (fun _ => t)) := by
  obtain ⟨⟨hd, hg⟩, hc⟩ := hΦ
  set L : N.Flow →L[ℝ] ℝ := t • ∑ ip, g0 ip • ContinuousLinearMap.proj ip with hL
  have hlin : ∀ x, HasFDerivAt (fun x : N.Flow => t * N.G1 g0 x) L x := by
    intro x
    have : (fun x : N.Flow => t * N.G1 g0 x) = fun x => L x := by
      funext y
      simp only [hL, Inst.G1, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul]
    rw [this]
    exact L.hasFDerivAt
  refine ⟨⟨hd.add fun x _ => (hlin x).differentiableAt.differentiableWithinAt, fun x hx a => ?_⟩, ?_⟩
  · have hx0 : x ∈ Ici (0 : N.Flow) := hx.1
    have h1 : HasFDerivWithinAt (fun x => Φ x + t * N.G1 g0 x)
        (fderivWithin ℝ Φ (Ici 0) x + L) (Ici 0) x :=
      (hd x hx0).hasFDerivWithinAt.add (hlin x).hasFDerivWithinAt
    rw [h1.fderivWithin (uniqueDiffOn_orthant x hx0), ContinuousLinearMap.add_apply]
    have h2 := hg x hx a
    have h3 : L (Pi.single a 1) = t * g0 a := by
      simp only [hL, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sum_apply,
        ContinuousLinearMap.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_univ a) h
    have hp : Inst.pricedCost τ (N.single g0) (fun _ => t) x a = τ x a + t * g0 a := by
      simp only [Inst.pricedCost, Inst.single, Fintype.univ_unit, Finset.sum_singleton]
    rw [hp]
    convert congrArg₂ (· + ·) h2 h3 using 3
    all_goals (congr 1; exact Subsingleton.elim _ _)
  · refine hc.add ⟨convex_Ici 0, fun x _ y _ a b _ _ hab => le_of_eq ?_⟩
    simp only [Inst.G1, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun ip _ => by ring

end CarbonPricingTraffic.C51

open CarbonPricingTraffic CarbonPricingTraffic.C51 in
theorem solution (N : Inst) (τ : N.Flow → N.Flow) (Φ : N.Flow → ℝ)
    (hΦ : IsConvexPotential N.feasible Φ τ) (g0 : N.Path → ℝ) (hg0 : ∀ ip, 0 ≤ g0 ip)
    (B : ℝ) (hB : 0 ≤ B) (hfeas : ∃ x ∈ N.feasible, N.G1 g0 x ≤ B) :
    let v : ℝ → ℝ := fun s => sInf ((fun y => Φ y + s * N.G1 g0 y) '' N.feasible)
    ∀ t, 0 ≤ t → (N.IsMarketEqPrice τ g0 B t ↔ ∀ s, 0 ≤ s → v s - s * B ≤ v t - t * B) := by
  intro v t ht
  have hFne : N.feasible.Nonempty := CarbonPricingTraffic.Aux.feasible_nonempty N
  have hGc : Continuous fun y : N.Flow => N.G1 g0 y := by
    simp only [Inst.G1]; fun_prop
  have hΦc : ContinuousOn Φ N.feasible :=
    hΦ.1.1.continuousOn.mono fun y hy => (fun ip => hy.1 ip : (0 : N.Flow) ≤ y)
  have hbdd : ∀ s : ℝ, BddBelow ((fun y => Φ y + s * N.G1 g0 y) '' N.feasible) := fun s =>
    (CarbonPricingTraffic.Aux.feasible_compact N).bddBelow_image
      (hΦc.add (continuous_const.mul hGc).continuousOn)
  have hle : ∀ s, ∀ y ∈ N.feasible, v s ≤ Φ y + s * N.G1 g0 y := fun s y hy =>
    csInf_le (hbdd s) ⟨y, hy, rfl⟩
  have hge : ∀ s c, (∀ y ∈ N.feasible, c ≤ Φ y + s * N.G1 g0 y) → c ≤ v s := by
    intro s c hc
    exact le_csInf (hFne.image _) (by rintro _ ⟨y, hy, rfl⟩; exact hc y hy)
  have hWE : ∀ s, 0 ≤ s → ∀ z ∈ N.feasible,
      (z ∈ N.WE1 τ g0 s ↔ ∀ y ∈ N.feasible, Φ z + s * N.G1 g0 z ≤ Φ y + s * N.G1 g0 y) := by
    intro s hs z hz
    exact (proposition_4_1 N _ _ (pot_price N τ Φ hΦ g0 s hs)).1 z hz
  -- the value of `d` at a market equilibrium price
  have hdME : ∀ s x, N.IsMarketEquilibrium τ g0 B x s → v s - s * B = Φ x := by
    rintro s x ⟨hs, hx, hxB, hcs⟩
    have hvs : v s = Φ x + s * N.G1 g0 x :=
      le_antisymm (hle s x hx.1) (hge s _ ((hWE s hs x hx.1).1 hx))
    have : s * N.G1 g0 x = s * B := by linarith [mul_sub s (N.G1 g0 x) B]
    linarith
  -- weak duality: `d(s) ≤ Φ(x)` for every `x` respecting `B`
  have hweak : ∀ s, 0 ≤ s → ∀ x ∈ N.feasible, N.G1 g0 x ≤ B → v s - s * B ≤ Φ x := by
    intro s hs x hx hxB
    have := hle s x hx
    have := mul_le_mul_of_nonneg_left hxB hs
    linarith
  constructor
  · rintro ⟨x, hME⟩ s hs
    rw [hdME t x hME]
    exact hweak s hs x hME.2.1.1 hME.2.2.1
  · intro hmax
    -- an optimal solution of (P) and a market equilibrium price for it
    have hBF : N.BudgetFeasible (Inst.constExt (fun (_ : Unit) => g0)) (fun _ => B) := by
      obtain ⟨x, hx, hxB⟩ := hfeas
      exact ⟨fun _ => hB, x, hx, fun _ => by
        simpa [Inst.totalExt, Inst.constExt, Inst.G1] using hxB⟩
    obtain ⟨⟨xs, ⟨hxsF, hxsB⟩, hxso⟩, -⟩ := section_4_1_constant_externalities N τ Φ hΦ
      (fun _ => g0) (fun _ => hg0) (fun _ => B) hBF
    have hxsB' : N.G1 g0 xs ≤ B := by simpa [Inst.totalExt, Inst.constExt, Inst.G1] using hxsB ()
    have hopt : ∀ y ∈ N.feasible, N.G1 g0 y ≤ B → Φ xs ≤ Φ y := fun y hy hyB =>
      hxso y ⟨hy, fun _ => by simpa [Inst.totalExt, Inst.constExt, Inst.G1] using hyB⟩
    obtain ⟨t₀, hME₀⟩ := (section_5_3_market_equilibrium_iff_optimal N τ Φ hΦ g0 hg0 B hB xs).2
      ⟨hxsF, hxsB', hopt⟩
    have h1 := hmax t₀ hME₀.1
    rw [hdME t₀ xs hME₀] at h1
    have h2 := hle t xs hxsF
    have h3 : t * N.G1 g0 xs = t * B := by
      have := mul_le_mul_of_nonneg_left hxsB' ht
      linarith
    have hmin : ∀ y ∈ N.feasible, Φ xs + t * N.G1 g0 xs ≤ Φ y + t * N.G1 g0 y := by
      intro y hy
      have := hle t y hy
      linarith
    refine ⟨xs, ht, (hWE t ht xs hxsF).2 hmin, hxsB', ?_⟩
    rw [mul_sub, h3, sub_self]
