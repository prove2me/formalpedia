-- Prove2me | solution 1 for CarbonPricingTraffic.section_5_3_market_equilibrium_iff_optimal
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T03:10:24.510593+00:00
-- url     : https://prove2.me/submissions/25feb8d8-beda-4bdc-b4f6-1bf787f2d014

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials
import Definitions.hex_72.hex_da.Def_CarbonPricingTraffic_CreditScheme
import Theorems.hex_c7.hex_4b.Thm_CarbonPricingTraffic_proposition_4_1
import Theorems.hex_42.hex_52.Thm_CarbonPricingTraffic_section_4_1_constant_externalities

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
theorem solution (N : Inst) (τ : N.Flow → N.Flow)
    (Φ : N.Flow → ℝ) (hΦ : IsConvexPotential N.feasible Φ τ) (g0 : N.Path → ℝ)
    (hg0 : ∀ ip, 0 ≤ g0 ip) (B : ℝ) (hB : 0 ≤ B) (x : N.Flow) :
    (∃ t, N.IsMarketEquilibrium τ g0 B x t) ↔
      (x ∈ N.feasible ∧ N.G1 g0 x ≤ B ∧ ∀ y ∈ N.feasible, N.G1 g0 y ≤ B → Φ x ≤ Φ y) := by
  have hWE : ∀ t, 0 ≤ t → ∀ z ∈ N.feasible,
      (z ∈ N.WE1 τ g0 t ↔ ∀ y ∈ N.feasible, Φ z + t * N.G1 g0 z ≤ Φ y + t * N.G1 g0 y) := by
    intro t ht0 z hz
    exact (proposition_4_1 N _ _ (pot_price N τ Φ hΦ g0 t ht0)).1 z hz
  constructor
  · rintro ⟨t, ht0, hx, hle, hcs⟩
    refine ⟨hx.1, hle, fun y hy hyB => ?_⟩
    have h1 := (hWE t ht0 x hx.1).1 hx y hy
    have h2 : t * N.G1 g0 y ≤ t * B := mul_le_mul_of_nonneg_left hyB ht0
    have h3 : t * N.G1 g0 x = t * B := by linarith [hcs, mul_sub t (N.G1 g0 x) B]
    linarith
  · rintro ⟨hx, hle, hopt⟩
    rcases hle.lt_or_eq with hlt | heq
    · -- slack budget: `x` minimizes `Φ` over all of `F`, so price `0` works
      have hmin : ∀ y ∈ N.feasible, Φ x ≤ Φ y := by
        intro y hy
        have hcx := hΦ.2
        -- a step `θ ∈ (0,1]` towards `y` keeps the budget
        obtain ⟨θ, hθ0, hθ1, hθB⟩ : ∃ θ : ℝ, 0 < θ ∧ θ ≤ 1 ∧
            N.G1 g0 x + θ * (N.G1 g0 y - N.G1 g0 x) ≤ B := by
          by_cases hyx : N.G1 g0 y ≤ N.G1 g0 x
          · exact ⟨1, one_pos, le_rfl, by linarith⟩
          · push_neg at hyx
            refine ⟨min 1 ((B - N.G1 g0 x) / (N.G1 g0 y - N.G1 g0 x)),
              lt_min one_pos (div_pos (by linarith) (by linarith)), min_le_left _ _, ?_⟩
            have := min_le_right 1 ((B - N.G1 g0 x) / (N.G1 g0 y - N.G1 g0 x))
            have := mul_le_mul_of_nonneg_right this (by linarith : (0 : ℝ) ≤ N.G1 g0 y - N.G1 g0 x)
            rw [div_mul_cancel₀ _ (by linarith)] at this
            linarith
        set z : N.Flow := (1 - θ) • x + θ • y with hz
        have hzF : z ∈ N.feasible := by
          refine ⟨fun ip => ?_, fun i => ?_⟩
          · simp only [hz, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            have := hx.1 ip; have := hy.1 ip
            have : 0 ≤ 1 - θ := by linarith
            positivity
          · simp only [hz, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
              ← Finset.mul_sum, hx.2 i, hy.2 i]
            ring
        have hzG : N.G1 g0 z = N.G1 g0 x + θ * (N.G1 g0 y - N.G1 g0 x) := by
          simp only [hz, Inst.G1, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add,
            Finset.sum_add_distrib, Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]
          have e1 : ∑ ip, g0 ip * ((1 - θ) * x ip) = ∑ ip, g0 ip * x ip - ∑ ip, θ * (g0 ip * x ip) := by
            rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
          have e2 : ∑ ip, g0 ip * (θ * y ip) = ∑ ip, θ * (g0 ip * y ip) :=
            Finset.sum_congr rfl fun _ _ => by ring
          rw [e1, e2]; ring
        have hzopt := hopt z hzF (by rw [hzG]; exact hθB)
        have hconv := hcx.2 (x := x) (y := y) (fun ip => hx.1 ip) (fun ip => hy.1 ip)
          (by linarith : (0 : ℝ) ≤ 1 - θ) hθ0.le (by ring)
        simp only [smul_eq_mul] at hconv
        have : θ * Φ x ≤ θ * Φ y := by nlinarith
        exact le_of_mul_le_mul_left this hθ0
      refine ⟨0, le_rfl, (hWE 0 le_rfl x hx).2 fun y hy => by simpa using hmin y hy,
        hle, by ring⟩
    · -- tight budget: the KKT price of Section 4.1 works
      have hBF : N.BudgetFeasible (Inst.constExt (fun (_ : Unit) => g0)) (fun _ => B) :=
        ⟨fun _ => hB, x, hx, fun _ => by
          simpa [Inst.totalExt, Inst.constExt, Inst.G1] using hle⟩
      obtain ⟨-, price, hp, hall⟩ := section_4_1_constant_externalities N τ Φ hΦ
        (fun _ => g0) (fun _ => hg0) (fun _ => B) hBF
      have hxopt : N.IsOptimalP Φ (fun j y => Inst.totalExt (Inst.constExt (fun (_ : Unit) => g0)) j y)
          (fun _ => B) x := by
        refine ⟨⟨hx, fun _ => by simpa [Inst.totalExt, Inst.constExt, Inst.G1] using hle⟩,
          fun y hy => hopt y hy.1 ?_⟩
        simpa [Inst.totalExt, Inst.constExt, Inst.G1] using hy.2 ()
      obtain ⟨hxWE, -⟩ := hall x hxopt
      refine ⟨price (), hp (), ?_, hle, by rw [heq]; ring⟩
      have hpr : price = fun _ => price () := funext fun u => by cases u; rfl
      have : x ∈ N.WE τ (N.single g0) price := hxWE
      rw [hpr] at this
      exact this
