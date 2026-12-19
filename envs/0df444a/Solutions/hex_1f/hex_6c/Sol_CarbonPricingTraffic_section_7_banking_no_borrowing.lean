-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_banking_no_borrowing
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T18:50:23.264895+00:00
-- url     : https://prove2.me/submissions/956dd383-630a-4f8f-ad2e-60b5ba1c9a37

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials
import Theorems.hex_c7.hex_4b.Thm_CarbonPricingTraffic_proposition_4_1

namespace CarbonPricingTraffic.BNB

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

end CarbonPricingTraffic.BNB

open CarbonPricingTraffic CarbonPricingTraffic.BNB in
theorem solution {n : ℕ} (N : Fin n → Inst)
    (τ : ∀ s, (N s).Flow → (N s).Flow) (Φ : ∀ s, (N s).Flow → ℝ)
    (hΦ : ∀ s, IsConvexPotential (N s).feasible (Φ s) (τ s)) (g0 : ∀ s, (N s).Path → ℝ)
    (A μ : Fin n → ℝ) (hμ : ∀ r, 0 ≤ μ r) (x : ∀ s, (N s).Flow)
    (hx : ∀ s, x s ∈ (N s).WE1 (τ s) (g0 s) (∑ r ∈ Finset.univ.filter (fun r => s ≤ r), μ r))
    (hA : ∀ r, ∑ s ∈ Finset.univ.filter (fun s => s ≤ r), (N s).G1 (g0 s) (x s) ≤ A r)
    (hcs : ∀ r, μ r * (A r - ∑ s ∈ Finset.univ.filter (fun s => s ≤ r), (N s).G1 (g0 s) (x s)) = 0) :
    (∀ s s' : Fin n, s ≤ s' → ∑ r ∈ Finset.univ.filter (fun r => s' ≤ r), μ r ≤
      ∑ r ∈ Finset.univ.filter (fun r => s ≤ r), μ r) ∧
    ∀ y : ∀ s, (N s).Flow, (∀ s, y s ∈ (N s).feasible) →
      (∀ r, ∑ s ∈ Finset.univ.filter (fun s => s ≤ r), (N s).G1 (g0 s) (y s) ≤ A r) →
      ∑ s, Φ s (x s) ≤ ∑ s, Φ s (y s) := by
  set p : Fin n → ℝ := fun s => ∑ r ∈ Finset.univ.filter (fun r => s ≤ r), μ r with hpdef
  have hp0 : ∀ s, 0 ≤ p s := fun s => Finset.sum_nonneg fun r _ => hμ r
  refine ⟨fun s s' hss' => ?_, fun y hy hyA => ?_⟩
  · refine Finset.sum_le_sum_of_subset_of_nonneg (fun r hr => ?_) (fun r _ _ => hμ r)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
    exact hss'.trans hr
  have hmin : ∀ s, Φ s (x s) + p s * (N s).G1 (g0 s) (x s) ≤
      Φ s (y s) + p s * (N s).G1 (g0 s) (y s) := by
    intro s
    have P := proposition_4_1 (N s) _ _ (pot_price (N s) (τ s) (Φ s) (hΦ s) (g0 s) (p s) (hp0 s))
    exact (P.1 (x s) (hx s).1).1 (hx s) (y s) (hy s)
  have swap : ∀ z : ∀ s, (N s).Flow, ∑ s, p s * (N s).G1 (g0 s) (z s) =
      ∑ r, μ r * ∑ s ∈ Finset.univ.filter (fun s => s ≤ r), (N s).G1 (g0 s) (z s) := by
    intro z
    simp only [hpdef, Finset.sum_filter, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    split_ifs <;> ring
  have hsum := Finset.sum_le_sum fun s (_ : s ∈ Finset.univ) => hmin s
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, swap x, swap y] at hsum
  have hxA : ∑ r, μ r * ∑ s ∈ Finset.univ.filter (fun s => s ≤ r), (N s).G1 (g0 s) (x s) =
      ∑ r, μ r * A r := by
    refine Finset.sum_congr rfl fun r _ => ?_
    have := hcs r
    linarith [this]
  have hyA' : ∑ r, μ r * ∑ s ∈ Finset.univ.filter (fun s => s ≤ r), (N s).G1 (g0 s) (y s) ≤
      ∑ r, μ r * A r :=
    Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hyA r) (hμ r)
  linarith
