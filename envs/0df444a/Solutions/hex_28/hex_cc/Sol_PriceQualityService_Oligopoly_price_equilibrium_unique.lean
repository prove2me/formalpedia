-- Prove2me | solution 1 for PriceQualityService.Oligopoly.price_equilibrium_unique
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-07T09:13:40.322425+00:00
-- url     : https://prove2.me/submissions/bdce2bfa-3b8d-44a0-944b-1eeef71cae84

import Mathlib
import Definitions.hex_b8.hex_b7.Def_PriceQualityService_Oligopoly_PriceRoot
import Definitions.hex_c6.hex_f9.Def_PriceQualityService_Oligopoly_Model
import Theorems.hex_f1.hex_ec.Thm_PriceQualityService_Oligopoly_priceRoot_spec

namespace PriceEqUniqueAux

open PriceQualityService.Oligopoly

/-- For `B > 0`, the price first-order condition at aggregate `B + exp(w - p)` is
`(p - k) B = B + exp(w - p)`. -/
theorem isPriceRoot_iff (k w B p : ℝ) (hB : 0 < B) :
    IsPriceRoot k w (B + Real.exp (w - p)) p ↔ (p - k) * B = B + Real.exp (w - p) := by
  have he := Real.exp_pos (w - p)
  have hA : 0 < B + Real.exp (w - p) := by linarith
  have h1 : 1 - Real.exp (w - p) / (B + Real.exp (w - p)) = B / (B + Real.exp (w - p)) := by
    field_simp; ring
  constructor
  · rintro ⟨-, -, h⟩
    rw [h1] at h
    field_simp at h
    linarith
  · intro h
    refine ⟨?_, by linarith, ?_⟩
    · by_contra hc
      push Not at hc
      have : (p - k) * B ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hB.le
      linarith
    · rw [h1]; field_simp; linarith

/-- Profit of a single firm as a function of its own price, other firms summarized by `B`. -/
noncomputable def f (k w B x : ℝ) : ℝ :=
  (x - k) * Real.exp (w - x) / (B + Real.exp (w - x))

theorem f_le (k w B p x : ℝ) (hB : 0 < B) (hfoc : (p - k) * B = B + Real.exp (w - p)) :
    f k w B x ≤ f k w B p := by
  unfold f
  have hex := Real.exp_pos (w - x)
  have hep := Real.exp_pos (w - p)
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  have hE : Real.exp (w - p) = Real.exp (w - x) * Real.exp (x - p) := by
    rw [← Real.exp_add]; ring_nf
  have hd : Real.exp (w - x) * (x - p + 1) ≤ Real.exp (w - p) := by
    rw [hE]; exact mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) hex.le
  have hid : (p - k) * Real.exp (w - p) * (B + Real.exp (w - x)) -
      (x - k) * Real.exp (w - x) * (B + Real.exp (w - p)) =
      (B + Real.exp (w - p)) * (Real.exp (w - p) - Real.exp (w - x) * (x - p + 1)) := by
    linear_combination (Real.exp (w - p) - Real.exp (w - x)) * hfoc
  have : 0 ≤ (B + Real.exp (w - p)) * (Real.exp (w - p) - Real.exp (w - x) * (x - p + 1)) :=
    mul_nonneg (by linarith) (by linarith)
  linarith

theorem f_lt (k w B p x : ℝ) (hB : 0 < B) (hfoc : (p - k) * B = B + Real.exp (w - p))
    (hx : x ≠ p) : f k w B x < f k w B p := by
  unfold f
  have hex := Real.exp_pos (w - x)
  have hep := Real.exp_pos (w - p)
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  have hE : Real.exp (w - p) = Real.exp (w - x) * Real.exp (x - p) := by
    rw [← Real.exp_add]; ring_nf
  have hd : Real.exp (w - x) * (x - p + 1) < Real.exp (w - p) := by
    rw [hE]; exact mul_lt_mul_of_pos_left (Real.add_one_lt_exp (sub_ne_zero.mpr hx)) hex
  have hid : (p - k) * Real.exp (w - p) * (B + Real.exp (w - x)) -
      (x - k) * Real.exp (w - x) * (B + Real.exp (w - p)) =
      (B + Real.exp (w - p)) * (Real.exp (w - p) - Real.exp (w - x) * (x - p + 1)) := by
    linear_combination (Real.exp (w - p) - Real.exp (w - x)) * hfoc
  have : 0 < (B + Real.exp (w - p)) * (Real.exp (w - p) - Real.exp (w - x) * (x - p + 1)) :=
    mul_pos (by linarith) (by linarith)
  linarith

theorem exists_foc (k w B : ℝ) (hB : 0 < B) : ∃ q, (q - k) * B = B + Real.exp (w - q) := by
  set g : ℝ → ℝ := fun q => (q - k) * B - B - Real.exp (w - q) with hg
  have hc : Continuous g := by rw [hg]; fun_prop
  set q1 := k + 1 + Real.exp (w - k - 1) / B
  have hq1 : k + 1 ≤ q1 := by
    have := div_pos (Real.exp_pos (w - k - 1)) hB; simp only [q1]; linarith
  have hg0 : g (k + 1) ≤ 0 := by
    simp only [hg]; have := Real.exp_pos (w - (k + 1)); nlinarith
  have hg1 : 0 ≤ g q1 := by
    simp only [hg]
    have h1 : (q1 - k) * B - B = Real.exp (w - k - 1) := by
      simp only [q1]; field_simp; ring
    have h2 : Real.exp (w - q1) ≤ Real.exp (w - k - 1) := Real.exp_le_exp.mpr (by linarith)
    linarith
  obtain ⟨q, -, hq⟩ := intermediate_value_Icc hq1 hc.continuousOn ⟨hg0, hg1⟩
  exact ⟨q, by simp only [hg] at hq; linarith⟩

theorem best_response_iff (k w B p : ℝ) (hB : 0 < B) :
    (∀ x, f k w B x ≤ f k w B p) ↔ (p - k) * B = B + Real.exp (w - p) := by
  constructor
  · intro h
    obtain ⟨q, hq⟩ := exists_foc k w B hB
    by_cases hpq : p = q
    · subst hpq; exact hq
    · have := f_lt k w B q p hB hq hpq
      have := h q
      linarith
  · intro h x; exact f_le k w B p x hB h

/-- `priceRoot` exceeds `k + 1` and attains every value above `k + 1`. -/
theorem priceRoot_gt (k w A : ℝ) (hA : 0 < A) : k + 1 < priceRoot k w A := by
  obtain ⟨⟨hk, he, heq⟩, -⟩ := (priceRoot_spec k w).1 A hA
  have h0 : 0 < 1 - Real.exp (w - priceRoot k w A) / A := by
    rw [sub_pos, div_lt_one hA]; exact he
  have h1 : 1 - Real.exp (w - priceRoot k w A) / A < 1 := by
    have := div_pos (Real.exp_pos (w - priceRoot k w A)) hA; linarith
  by_contra hc
  push Not at hc
  have : (priceRoot k w A - k) * (1 - Real.exp (w - priceRoot k w A) / A) < 1 := by
    calc (priceRoot k w A - k) * (1 - Real.exp (w - priceRoot k w A) / A)
        ≤ 1 * (1 - Real.exp (w - priceRoot k w A) / A) :=
          mul_le_mul_of_nonneg_right (by linarith) h0.le
      _ < 1 := by linarith
  linarith

theorem priceRoot_surj (k w p : ℝ) (hp : k + 1 < p) : ∃ A, 0 < A ∧ priceRoot k w A = p := by
  have hd : 0 < p - k - 1 := by linarith
  have he := Real.exp_pos (w - p)
  have hpk : 0 < p - k := by linarith
  have hA : 0 < Real.exp (w - p) * (p - k) / (p - k - 1) := div_pos (mul_pos he hpk) hd
  refine ⟨Real.exp (w - p) * (p - k) / (p - k - 1), hA, ?_⟩
  symm
  apply ((priceRoot_spec k w).1 _ hA).2
  refine ⟨by linarith, ?_, ?_⟩
  · rw [lt_div_iff₀ hd]; nlinarith
  · have h1 : Real.exp (w - p) / (Real.exp (w - p) * (p - k) / (p - k - 1)) =
        (p - k - 1) / (p - k) := by
      field_simp
    rw [h1]; field_simp; ring

theorem priceRoot_continuousAt (k w A : ℝ) (hA : 0 < A) : ContinuousAt (priceRoot k w) A := by
  have hmono : StrictMonoOn (fun A => -priceRoot k w A) (Set.Ioi 0) := by
    intro x hx y hy hxy
    have := (priceRoot_spec k w).2.1 hx hy hxy
    simp only; linarith
  have hgt := priceRoot_gt k w A hA
  have hc : ContinuousAt (fun A => -priceRoot k w A) A := by
    apply hmono.continuousAt_of_image_mem_nhds (Ioi_mem_nhds hA)
    apply Filter.mem_of_superset (Iio_mem_nhds (show -priceRoot k w A < -(k + 1) by linarith))
    intro y hy
    obtain ⟨B, hB, hBp⟩ := priceRoot_surj k w (-y) (by simp at hy; linarith)
    exact ⟨B, hB, by simp only [hBp]; ring⟩
  convert hc.neg using 1
  funext x; simp

end PriceEqUniqueAux

open PriceEqUniqueAux PriceQualityService.Oligopoly in
theorem solution {N : ℕ} (α a b c s q t : Fin N → ℝ) :
    ∃ Ao : ℝ, (0 < Ao ∧ IsAggregateRoot α a b c s q t Ao ∧
        ∀ A : ℝ, 0 < A → IsAggregateRoot α a b c s q t A → A = Ao) ∧
      ∀ p : Fin N → ℝ, IsPriceEquilibrium α a b c s q t p ↔
        ∀ i, p i = priceRoot (unitCost a b c q t i) (baseUtility α s q t i) Ao := by
  set k := unitCost a b c q t with hk
  set w := baseUtility α s q t with hw
  set φ : Fin N → ℝ → ℝ := fun j A => priceRoot (k j) (w j) A with hφ
  set H : ℝ → ℝ := fun A => 1 / A + ∑ j, Real.exp (w j - φ j A) / A with hH
  have hroot : ∀ A, IsAggregateRoot α a b c s q t A ↔ H A = 1 := fun A => Iff.rfl
  -- H is strictly decreasing on (0, ∞)
  have hHanti : StrictAntiOn H (Set.Ioi 0) := by
    intro x hx y hy hxy
    have hx0 : (0 : ℝ) < x := hx
    simp only [hH]
    have h1 : 1 / y < 1 / x := one_div_lt_one_div_of_lt hx0 hxy
    have h2 : ∑ j, Real.exp (w j - φ j y) / y ≤ ∑ j, Real.exp (w j - φ j x) / x :=
      Finset.sum_le_sum fun j _ => ((priceRoot_spec (k j) (w j)).2.2 hx hy hxy).le
    linarith
  -- existence
  set E : ℝ := ∑ j, Real.exp (w j - k j - 1) with hE
  have hE0 : 0 ≤ E := Finset.sum_nonneg fun j _ => (Real.exp_pos _).le
  have hcont : ContinuousOn H (Set.Icc 1 (1 + E)) := by
    intro A hA
    have hA0 : 0 < A := by linarith [hA.1]
    apply ContinuousAt.continuousWithinAt
    simp only [hH]
    apply ContinuousAt.add
    · exact continuousAt_const.div continuousAt_id hA0.ne'
    · refine tendsto_finsetSum _ (fun j _ => ?_)
      apply ContinuousAt.div _ continuousAt_id hA0.ne'
      exact Real.continuous_exp.continuousAt.comp
        (continuousAt_const.sub (priceRoot_continuousAt (k j) (w j) A hA0))
  have hH1 : 1 ≤ H 1 := by
    simp only [hH]
    have : 0 ≤ ∑ j, Real.exp (w j - φ j 1) / 1 :=
      Finset.sum_nonneg fun j _ => div_nonneg (Real.exp_pos _).le zero_le_one
    linarith
  have hHE : H (1 + E) ≤ 1 := by
    simp only [hH]
    have hpos : 0 < 1 + E := by linarith
    rw [← Finset.sum_div, ← add_div, div_le_one hpos]
    have : ∑ j, Real.exp (w j - φ j (1 + E)) ≤ E :=
      Finset.sum_le_sum fun j _ => Real.exp_le_exp.mpr
        (by have := priceRoot_gt (k j) (w j) (1 + E) hpos; simp only [hφ]; linarith)
    linarith
  obtain ⟨Ao, hAoI, hAo⟩ :=
    intermediate_value_Icc' (show (1 : ℝ) ≤ 1 + E by linarith) hcont ⟨hHE, hH1⟩
  have hAo0 : 0 < Ao := by linarith [hAoI.1]
  have huniq : ∀ A : ℝ, 0 < A → H A = 1 → A = Ao := by
    intro A hA hHA
    exact hHanti.injOn hA hAo0 (by rw [hHA, hAo])
  refine ⟨Ao, ⟨hAo0, hAo, huniq⟩, ?_⟩
  -- the equilibrium characterization
  intro p
  set S : ℝ := 1 + ∑ j, Real.exp (w j - p j) with hS
  have hS0 : 0 < S := by
    have : 0 ≤ ∑ j, Real.exp (w j - p j) := Finset.sum_nonneg fun j _ => (Real.exp_pos _).le
    linarith
  -- profit formula
  have hprof : ∀ (p' : Fin N → ℝ) i, firmProfit α a b c s p' q t i =
      (p' i - k i) * Real.exp (w i - p' i) / (1 + ∑ j, Real.exp (w j - p' j)) := by
    intro p' i
    have hatt : ∀ j, PriceQualityService.Joint.attraction α s p' q t j = Real.exp (w j - p' j) := by
      intro j
      simp only [PriceQualityService.Joint.attraction, hw, baseUtility]
      congr 1; ring
    simp only [firmProfit, PriceQualityService.Joint.choiceProb, hatt,
      PriceQualityService.Joint.markup, hk, unitCost]
    ring
  set R : Fin N → ℝ := fun i => 1 + ∑ j ∈ Finset.univ.erase i, Real.exp (w j - p j) with hR
  have hR0 : ∀ i, 0 < R i := by
    intro i
    have : 0 ≤ ∑ j ∈ Finset.univ.erase i, Real.exp (w j - p j) :=
      Finset.sum_nonneg fun j _ => (Real.exp_pos _).le
    simp only [hR]; linarith
  have hupd : ∀ i x, firmProfit α a b c s (Function.update p i x) q t i = f (k i) (w i) (R i) x := by
    intro i x
    rw [hprof]
    simp only [Function.update_self, f, hR]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [Function.update_self]
    rw [Finset.sum_congr rfl (fun j hj => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)])]
    ring
  have hSR : ∀ i, R i + Real.exp (w i - p i) = S := by
    intro i
    simp only [hR, hS]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    ring
  -- Nash ↔ every price is a root at aggregate S
  have hnash : IsPriceEquilibrium α a b c s q t p ↔ ∀ i, IsPriceRoot (k i) (w i) S (p i) := by
    unfold IsPriceEquilibrium CarbonDoubleCount.Planner.IsPureNash
    constructor
    · rintro ⟨-, h⟩ i
      have hbr : ∀ x, f (k i) (w i) (R i) x ≤ f (k i) (w i) (R i) (p i) := by
        intro x
        have := h i x (Set.mem_univ _)
        simp only at this
        rw [hupd] at this
        have h2 := hupd i (p i)
        rw [Function.update_eq_self] at h2
        rw [← h2]; exact this
      rw [← hSR i, isPriceRoot_iff _ _ _ _ (hR0 i)]
      exact (best_response_iff _ _ _ _ (hR0 i)).1 hbr
    · intro h
      refine ⟨fun _ => Set.mem_univ _, fun i x _ => ?_⟩
      have hfoc := h i
      rw [← hSR i, isPriceRoot_iff _ _ _ _ (hR0 i)] at hfoc
      have h2 := hupd i (p i)
      rw [Function.update_eq_self] at h2
      show firmProfit α a b c s (Function.update p i x) q t i ≤ firmProfit α a b c s p q t i
      rw [hupd, h2]
      exact (best_response_iff _ _ _ _ (hR0 i)).2 hfoc x
  rw [hnash]
  constructor
  · intro h
    have hp : ∀ i, p i = φ i S := fun i => ((priceRoot_spec (k i) (w i)).1 S hS0).2 _ (h i)
    have hHS : H S = 1 := by
      simp only [hH]
      have : ∀ j, w j - φ j S = w j - p j := fun j => by rw [← hp j]
      simp only [this]
      rw [← Finset.sum_div, ← add_div, hS, div_self (by rw [← hS]; exact hS0.ne')]
    have := huniq S hS0 hHS
    intro i
    rw [hp i, this]
  · intro h i
    have hSA : S = Ao := by
      have hA := hAo
      simp only [hH] at hA
      rw [← Finset.sum_div, ← add_div, div_eq_one_iff_eq hAo0.ne'] at hA
      rw [hS, ← hA]
      congr 1
      exact Finset.sum_congr rfl fun j _ => by rw [h j]
    rw [hSA, h i]
    exact ((priceRoot_spec (k i) (w i)).1 Ao hAo0).1
