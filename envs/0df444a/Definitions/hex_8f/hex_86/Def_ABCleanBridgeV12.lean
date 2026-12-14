-- Prove2me | Definitions.hex_8f.hex_86.Def_ABCleanBridgeV12
-- name    : ABCleanBridgeV12
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-14T08:23:47.530222+00:00
-- url     : https://prove2.me/theorems/8f866ae2-d85d-56cc-bddf-8569d8b167f7
-- title:
--   AB bridge b-full
-- statement:
--   Complete clean bridge pack with all b-solution lemmas.
-- source:
--   calr3/ternary-goldbach

import Mathlib
import Definitions.hex_5e.hex_b6.Def_TG27C3Pub
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Definitions.hex_ef.hex_bb.Def_Helfgott_WeightedCounting
import Definitions.hex_7a.hex_59.Def_Helfgott_MinorTotalNumerics
import Definitions.hex_34.hex_d8.Def_TG16_SecondNumerics
import Theorems.hex_ab.hex_0b.Thm_WeakGoldbach_platt_grh_verification
import Theorems.hex_39.hex_15.Thm_Helfgott_ramare_moebius_book
set_option maxHeartbeats 4000000
open MeasureTheory
open Real
open scoped BigOperators Classical
open TernaryGoldbach.MinorArcs

namespace Helfgott
noncomputable def typeII (α : AddCircle (1 : ℝ)) (x : ℝ) (U V : ℕ) : ℂ :=
  ∑ m ∈ Finset.Icc 1 ⌊x⌋₊,
    (if Odd m then
      (∑ d ∈ m.divisors.filter (U < ·), ((ArithmeticFunction.moebius d : ℝ) : ℂ)) *
        expSum (fun n => if Odd n ∧ V < n then
          (((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
            ((etaTwo (((m * n : ℕ) : ℝ) / x) : ℝ) : ℂ)) else 0)
          ((m : ℕ) • α)
    else 0)
end Helfgott

namespace TernaryGoldbach.MinorArcs
theorem approx2_abs {α x δ Q : ℝ} {a : ℤ} {q : ℕ} (_hx : 0 < x) (h : Approx2 α x δ a q Q) :
    ∃ k : ℤ, |2 * α - a / q - k| ≤ 1 / (q * Q) := by
  obtain ⟨-, -, ⟨k, hk⟩, hδ, -⟩ := h
  exact ⟨k, by rw [show 2 * α - a / q - k = δ / x by rw [hk]; ring]; exact hδ⟩
end TernaryGoldbach.MinorArcs

namespace TernaryGoldbach.MinorArcs
theorem pi_two_div_sq_le : 2 / π ^ 2 ≤ 0.2026425 := by
  have := Real.pi_gt_d6
  rw [div_le_iff₀ (by positivity)]; nlinarith

/-! ### `κ₁` and simple parameter facts -/

/-- `κ₁ ≤ 0.24083` at the second parameters. -/
theorem kap1_le_second {T : ℝ} (hT : 6e6 ≤ T) : kap1 (T ^ 3) (U2 T) (V2 T) ≤ 0.24083 := by
  have hT0 : 0 < T := by linarith
  have hU := U2_ge' hT
  have hV := V2_ge' hT
  have hz := zeta3_le
  have hz0 := zeta3_nonneg
  have h1 : √(T ^ 3 / V2 T) ≤ 1.73207 * T := by
    rw [Real.sqrt_le_left (by positivity), div_le_iff₀ (by linarith)]
    have : T ^ 3 = T * T ^ 2 := by ring
    nlinarith [sq_nonneg T]
  have h2 : zeta3 * √(T ^ 3 / V2 T) / U2 T ≤ 27 * (1.73207 * T) / (1224.99 * T) := by
    rw [div_le_div_iff₀ (by linarith) (by positivity)]
    have := mul_le_mul hz h1 (Real.sqrt_nonneg _) (by norm_num)
    have : 0 ≤ zeta3 * √(T ^ 3 / V2 T) := by positivity
    nlinarith
  have h3 : 27 * (1.73207 * T) / (1224.99 * T) ≤ 0.0381766 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  unfold kap1
  have := pi_two_div_sq_le
  linarith
end TernaryGoldbach.MinorArcs

namespace TernaryGoldbach.MinorArcs
theorem a1_M4_le {T : ℝ} (hT : 6e6 ≤ T) :
    8 * 1.4262 * T ^ 3 * √(kap1 (T ^ 3) (U2 T) (V2 T) * (1 / 2 + 1 / U2 T)) / √(V2 T) ≤
    8 * 1.4262 * 1.73207 * √(0.24083 * 0.50001) * (T ^ 2 * √T) := by
  have hT0 : 0 < T := by linarith
  have hκ := kap1_le_second hT
  have hκ0 : 0 ≤ kap1 (T ^ 3) (U2 T) (V2 T) := by unfold kap1; have := zeta3_nonneg; positivity
  have hU := U2_ge' hT
  have hV := V2_ge' hT
  have hsV : 0 < √(V2 T : ℝ) := Real.sqrt_pos.2 (by linarith)
  have h1 : kap1 (T ^ 3) (U2 T) (V2 T) * (1 / 2 + 1 / U2 T) ≤ 0.24083 * 0.50001 := by
    have : 1 / (U2 T : ℝ) ≤ 0.00001 := by rw [div_le_iff₀ (by linarith)]; linarith
    nlinarith
  have h2 : T ^ 3 / √(V2 T) ≤ 1.73207 * (T ^ 2 * √T) := by
    rw [div_le_iff₀ hsV]
    have h3 : √(0.33333 * T) ≤ √(V2 T) := Real.sqrt_le_sqrt hV
    have h4 : √(0.33333 * T) = √0.33333 * √T := Real.sqrt_mul (by norm_num) T
    have h5 : 1 ≤ 1.73207 * √0.33333 := by
      have : 0.577347 ≤ √0.33333 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
      linarith
    have hsT : √T * √T = T := Real.mul_self_sqrt hT0.le
    have : T ^ 3 ≤ 1.73207 * (T ^ 2 * √T) * √(0.33333 * T) := by
      rw [h4]
      have : T ^ 3 = T ^ 2 * (√T * √T) := by rw [hsT]; ring
      rw [this]
      have : 0 ≤ T ^ 2 * √T * √T := by positivity
      nlinarith
    calc T ^ 3 ≤ 1.73207 * (T ^ 2 * √T) * √(0.33333 * T) := this
      _ ≤ _ := by gcongr
  calc 8 * 1.4262 * T ^ 3 * √(kap1 (T ^ 3) (U2 T) (V2 T) * (1 / 2 + 1 / U2 T)) / √(V2 T)
      = 8 * 1.4262 * √(kap1 (T ^ 3) (U2 T) (V2 T) * (1 / 2 + 1 / U2 T)) * (T ^ 3 / √(V2 T)) := by
        ring
    _ ≤ 8 * 1.4262 * √(0.24083 * 0.50001) * (1.73207 * (T ^ 2 * √T)) := by gcongr
    _ = _ := by ring

/-- `y ↦ √y + 1/√y` is increasing on `[1, ∞)`. -/
theorem sqrt2_le : √(2 : ℝ) ≤ 1.414214 := by
  rw [Real.sqrt_le_iff]
  constructor <;> norm_num
theorem sqrtK4_le : √(0.24083 * 0.50001 : ℝ) ≤ 0.347014 := by
  rw [Real.sqrt_le_iff]
  constructor <;> norm_num
end TernaryGoldbach.MinorArcs

namespace Bridge
theorem etaTwo_eq_eta2 (t : ℝ) : Helfgott.etaTwo t = TernaryGoldbach.Helfgott.eta2 t := rfl
lemma etaTwo_eq_zero_of_one_le {t : ℝ} (h : 1 ≤ t) : Helfgott.etaTwo t = 0 := by
  rw [etaTwo_eq_eta2, TernaryGoldbach.Helfgott.eta2]
  have h0 : 0 < t := by linarith
  rw [if_pos h0]
  have hle : Real.log 2 ≤ |Real.log (2 * t)| := by
    rw [abs_of_nonneg (Real.log_nonneg (by linarith))]
    exact Real.log_le_log (by norm_num) (by linarith)
  rw [max_eq_right (by linarith), mul_zero]
theorem fourier_nsmul_coe (m : ℕ) (θ : ℝ) (n : ℤ) :
    fourier n ((m : ℕ) • (θ : AddCircle (1 : ℝ)))
      = TernaryGoldbach.e (θ * (m : ℝ) * (n : ℝ)) := by
  rw [← AddCircle.coe_nsmul, fourier_coe_apply]
  have h : ((m • θ : ℝ)) = (m : ℝ) * θ := by rw [nsmul_eq_mul]
  rw [h]
  unfold TernaryGoldbach.e
  congr 1
  push_cast
  ring
theorem expSum_II {θ x : ℝ} (hx : 0 < x) {m : ℕ} (hm : 1 ≤ m) (V : ℕ) :
    Helfgott.expSum (fun n => if Odd n ∧ V < n then
        (((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
          ((Helfgott.etaTwo (((m * n : ℕ) : ℝ) / x) : ℝ) : ℂ)) else 0)
        ((m : ℕ) • (θ : AddCircle (1 : ℝ)))
      = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊,
          (if Odd n ∧ V < n then ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
            TernaryGoldbach.e (θ * m * n) *
            (TernaryGoldbach.Helfgott.eta2 (((m * n : ℕ) : ℝ) / x) : ℂ) else 0) := by
  unfold Helfgott.expSum
  set f : ℕ → ℂ := fun n =>
    (if Odd n ∧ V < n then ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
      ((Helfgott.etaTwo (((m * n : ℕ) : ℝ) / x) : ℝ) : ℂ) else 0) *
      fourier (n : ℤ) ((m : ℕ) • (θ : AddCircle (1 : ℝ))) with hf
  have hf0 : f 0 = 0 := by simp [hf]
  have hsupp' : ∀ n ∉ Finset.Icc 1 ⌊x⌋₊, f n = 0 := by
    intro n hn
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · exact hf0
    · have hn' : ¬ (n ≤ ⌊x⌋₊) := fun h => hn (Finset.mem_Icc.2 ⟨by omega, h⟩)
      have hnlt : ⌊x⌋₊ < n := Nat.lt_of_not_le hn'
      have hxn : x < (n : ℝ) := by
        have h1 : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
        have h2 : (⌊x⌋₊ : ℝ) + 1 ≤ (n : ℝ) := by
          have : ⌊x⌋₊ + 1 ≤ n := by omega
          exact_mod_cast this
        linarith
      have hmn : x < ((m * n : ℕ) : ℝ) := by
        have h1 : (n : ℝ) ≤ ((m * n : ℕ) : ℝ) := by
          exact_mod_cast Nat.le_mul_of_pos_left n (by omega : 0 < m)
        linarith
      have hnx : 1 ≤ ((m * n : ℕ) : ℝ) / x := by
        rw [le_div_iff₀ hx]; linarith
      have heta := etaTwo_eq_zero_of_one_le hnx
      simp only [hf, heta, Complex.ofReal_zero, mul_zero, zero_mul, ite_self]
  rw [tsum_eq_sum (s := Finset.Icc 1 ⌊x⌋₊) hsupp']
  refine Finset.sum_congr rfl fun n hn => ?_
  by_cases hcn : Odd n ∧ V < n
  · have hc : (Odd n ∧ V < n) = True := by simp [hcn]
    simp only [hf, hc, if_true]
    rw [fourier_nsmul_coe, etaTwo_eq_eta2]
    push_cast
    ring
  · simp only [hf, hcn, if_false]
    ring
theorem typeII_coe (θ x : ℝ) (U V : ℕ) (hx : 0 < x) :
    Helfgott.typeII (θ : AddCircle (1 : ℝ)) x U V = TernaryGoldbach.MinorArcs.typeII θ x U V := by
  unfold Helfgott.typeII TernaryGoldbach.MinorArcs.typeII
  refine Finset.sum_congr rfl fun m hm => ?_
  by_cases hoddm : Odd m
  · simp only [hoddm, if_true]
    rw [expSum_II hx (Finset.mem_Icc.1 hm).1 V]
    congr 1
    refine Finset.sum_congr rfl fun d hd => ?_
    push_cast
    ring
  · simp only [hoddm, if_false]
end Bridge


namespace TernaryGoldbach.MinorArcs
noncomputable def a1F0 (L : ℝ) : ℝ := 1.7882 * Real.log (L - 1.7917) + 0.9549

noncomputable def a1G (L : ℝ) : ℝ := Real.log (L - 6.0119) - 0.732

noncomputable def a1X0 (L : ℝ) : ℝ := (L - 8.09) + (L - 1.0986) * a1G L

noncomputable def a1B0 (L : ℝ) : ℝ := 0.15107 * (L - 8.09) + 0.0501

noncomputable def a1F2 (L : ℝ) : ℝ := 1.7882 * Real.log (2 * L) + 0.9549

/-- The secondary terms of case (a1), divided by `T^{5/2}`. -/

noncomputable def a1SEC (L : ℝ) : ℝ :=
  4 * (0.49075 * (√6 / 4 * (√1.03 * 2.0795 * √(L + 0.9809)) +
    0.007143 * (√(2 * L - 7.1106) * (L - 6.0119)) +
    1.73207 * (√(L - 1.0986) + 1 / √(L - 1.0986)) + 0.028572 * √(2 * L - 7.1106))) +
  8 * 1.4262 * 1.73207 * √(0.24083 * 0.50001) +
  4 * √(0.24083 * a1F2 L / 2) * (0.057144 + 0.13418 * √(2 * L))

noncomputable def bG (L : ℝ) : ℝ := Real.log (L - 6.1452) - 1.2037

noncomputable def bX0 (L : ℝ) : ℝ := (L - 9.4778) + (L - 0.9654) * bG L

noncomputable def bB0 (L : ℝ) : ℝ := 0.15107 * (L - 9.4778) + 0.0366

/-- The secondary terms of case (b), divided by `T^{5/2}`. -/

noncomputable def bSEC (L : ℝ) : ℝ :=
  4 * (0.49075 * (0.612373 * (3.4658 * √(L + 2.3672)) +
    0.0019072 * (√(2 * L - 7.1106) * (L - 6.0119)) +
    0.70712 * 1.73207 * (√(L - 1.0986) + 1 / √(L - 1.0986)) + 0.02158 * √(2 * L - 7.1106))) +
  8 * 1.4262 * 1.73207 * √(0.24083 * 0.50001) +
  4 * √(0.24083 * a1F0 L / 2) * (0.057144 + 0.0848 * √(L + 4.603))
end TernaryGoldbach.MinorArcs


namespace TernaryGoldbach.MinorArcs
theorem log6_ge : (1.7917 : ℝ) ≤ Real.log 6 := by
  have := le_log_num (z := 6) 1 0.7917 (by norm_num) (by norm_num) (by norm_num [taylor6])
  norm_num at this ⊢; linarith

theorem log3_ge : (1.0986 : ℝ) ≤ Real.log 3 := by
  have := le_log_num (z := 3) 1 0.0986 (by norm_num) (by norm_num) (by norm_num [taylor6])
  norm_num at this ⊢; linarith

theorem log3_le : Real.log 3 ≤ 1.0987 := by
  have := log_le_num (z := 3) 1 0.0987 (by norm_num) (by norm_num) (by norm_num [taylor6])
  norm_num at this ⊢; linarith

theorem log_3266_ge : (8.09 : ℝ) ≤ Real.log 3266.64 := by
  have := le_log_num (z := 3266.64) 8 0.09 (by norm_num) (by norm_num) (by norm_num [taylor6])
  norm_num at this ⊢; linarith

theorem log_408_ge : (6.0119 : ℝ) ≤ Real.log 408.33 := by
  have := le_log_num (z := 408.33) 6 0.0119 (by norm_num) (by norm_num) (by norm_num [taylor6])
  norm_num at this ⊢; linarith

theorem log_1224_ge : (7.1106 : ℝ) ≤ Real.log 1224.99 := by
  have := le_log_num (z := 1224.99) 7 0.1106 (by norm_num) (by norm_num) (by norm_num [taylor6])
  norm_num at this ⊢; linarith

theorem log_408326_ge : (6.0119 : ℝ) ≤ Real.log 408.32 := by
  have := le_log_num (z := 408.32) 6 0.0119 (by norm_num) (by norm_num) (by norm_num [taylor6])
  norm_num at this ⊢; linarith

theorem log8_le : Real.log 8 ≤ 2.0795 := by
  have := log_le_num (z := 8) 2 0.0795 (by norm_num) (by norm_num) (by norm_num [taylor6])
  norm_num at this ⊢; linarith

theorem log_8_3_le : Real.log (8 / 3) ≤ 0.9809 := by
  rw [Real.log_div (by norm_num) (by norm_num)]
  linarith [log8_le, log3_ge]

theorem log_8_le : Real.log 8.0001 ≤ 2.0795 := by
  have := log_le_num (z := 8.0001) 2 0.0795 (by norm_num) (by norm_num) (by norm_num [taylor6])
  norm_num at this ⊢; linarith

theorem log8_ge : (2.0794 : ℝ) ≤ Real.log 8 := by
  have := le_log_num (z := 8) 2 0.0794 (by norm_num) (by norm_num) (by norm_num [taylor6])
  norm_num at this ⊢; linarith

theorem loglog8_ge : (0.732 : ℝ) ≤ Real.log (Real.log 8) := by
  have h := log8_ge
  have h2 : (0.732 : ℝ) ≤ Real.log 2.0794 := by
    have := le_log_num (z := 2.0794) 0 0.732 (by norm_num) (by norm_num) (by norm_num [taylor6])
    norm_num at this ⊢; linarith
  exact h2.trans (Real.log_le_log (by norm_num) h)

theorem log_1e6_ge : (13.81 : ℝ) ≤ Real.log 1e6 := by
  have := le_log_num (z := 1e6) 13 0.81 (by norm_num) (by norm_num) (by norm_num [taylor6])
  norm_num at this ⊢; linarith

theorem log_1381_ge : (2.625 : ℝ) ≤ Real.log 13.81 := by
  have := le_log_num (z := 13.81) 2 0.625 (by norm_num) (by norm_num) (by norm_num [taylor6])
  norm_num at this ⊢; linarith
end TernaryGoldbach.MinorArcs


namespace TernaryGoldbach.MinorArcs
theorem sqrt_add_inv_sqrt_mono {y₁ y₂ : ℝ} (h1 : 1 ≤ y₁) (h12 : y₁ ≤ y₂) :
    √y₁ + 1 / √y₁ ≤ √y₂ + 1 / √y₂ := by
  have hs1 : 1 ≤ √y₁ := by rw [Real.le_sqrt (by norm_num) (by linarith)]; linarith
  have hs12 : √y₁ ≤ √y₂ := Real.sqrt_le_sqrt h12
  have hs2 : 1 ≤ √y₂ := hs1.trans hs12
  rw [← sub_nonneg]
  have e : √y₂ + 1 / √y₂ - (√y₁ + 1 / √y₁) = (√y₂ - √y₁) * (1 - 1 / (√y₁ * √y₂)) := by
    field_simp; ring
  rw [e]
  apply mul_nonneg (by linarith)
  rw [sub_nonneg, div_le_one (by positivity)]; nlinarith

theorem decay_M3 {L' ℓ : ℝ} (hL : 16.5 ≤ L') (hℓ : 0 ≤ ℓ) :
    (2.0795 + ℓ) ^ 2 * (L' + ℓ) ≤ 1.03 * 2.0795 ^ 2 * L' * rexp ℓ := by
  have he := Real.sum_le_exp_of_nonneg hℓ 4
  norm_num [Finset.sum_range_succ, Nat.factorial] at he
  have h3 : 0 ≤ ℓ ^ 3 := by positivity
  have h2 : 0 ≤ ℓ ^ 2 := by positivity
  have hL0 : 0 ≤ L' := by linarith
  nlinarith [mul_nonneg hL0 hℓ, mul_nonneg hL0 h2, mul_nonneg hL0 h3, mul_le_mul_of_nonneg_left he
    (by positivity : (0 : ℝ) ≤ 1.03 * 2.0795 ^ 2 * L')]

/-- `(2/3)(a√a - b√b) ≤ √a (a - b)` for `0 ≤ b ≤ a`. -/

theorem three_halves_sub_le {a b : ℝ} (hb : 0 ≤ b) (hab : b ≤ a) :
    2 / 3 * (a * √a - b * √b) ≤ √a * (a - b) := by
  have ha : 0 ≤ a := hb.trans hab
  have hsa := Real.sq_sqrt ha
  have hsb := Real.sq_sqrt hb
  have hs : √b ≤ √a := Real.sqrt_le_sqrt hab
  have h0 : 0 ≤ √b := Real.sqrt_nonneg _
  -- `a√a - b√b = (√a - √b)(a + √a√b + b)` and `a + √(ab) + b ≤ 3a/2 + ... `
  nlinarith [mul_nonneg (sub_nonneg.2 hs) (sq_nonneg (√a - √b)), mul_nonneg h0 (sub_nonneg.2 hs),
    mul_nonneg (mul_nonneg h0 h0) (sub_nonneg.2 hs)]

/-! ### Definitions of the bounding functions -/

theorem decay_FX {F₀ X₀ G ℓ : ℝ} (hF : 1 ≤ F₀) (hX : 14 * G ≤ X₀) (hG : 0 ≤ G) (hℓ : 0 ≤ ℓ) :
    (F₀ + 0.1296 * ℓ) * (X₀ + G * ℓ) ≤ F₀ * X₀ * rexp ℓ := by
  have he := Real.quadratic_le_exp_of_nonneg hℓ
  have hX0 : 0 ≤ X₀ := by linarith
  have h1 : F₀ + 0.1296 * ℓ ≤ F₀ * (1 + 0.1296 * ℓ) := by nlinarith
  have h2 : X₀ + G * ℓ ≤ X₀ * (1 + ℓ / 14) := by nlinarith
  calc (F₀ + 0.1296 * ℓ) * (X₀ + G * ℓ) ≤ F₀ * (1 + 0.1296 * ℓ) * (X₀ * (1 + ℓ / 14)) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)
    _ = F₀ * X₀ * ((1 + 0.1296 * ℓ) * (1 + ℓ / 14)) := by ring
    _ ≤ F₀ * X₀ * rexp ℓ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        nlinarith [mul_nonneg hℓ hℓ]

/-- `(c + ℓ)²(L' + ℓ) ≤ 1.03 c² L' e^ℓ` for `c = 2.0795`, `L' ≥ 16.5`, `ℓ ≥ 0`. -/

theorem a1_facts {T : ℝ} {q : ℕ} (hT : 6e6 ≤ T) (hq : T / 6 < q)
    (hq16 : 16 * (q : ℝ) ≤ T ^ 3 / U2 T) :
    (q : ℝ) * 19599.84 ≤ T ^ 2 ∧ T ^ 3 / U2 T ≤ T ^ 2 / 1224.99 ∧ (1e6 : ℝ) ≤ q := by
  have h1 := xU2_le hT
  have h2 : 16 * (q : ℝ) * 1224.99 ≤ T ^ 2 := by
    have := hq16.trans h1; rwa [le_div_iff₀ (by norm_num)] at this
  refine ⟨by linarith, h1, by linarith⟩

theorem a1_M3_le {T : ℝ} {q : ℕ} (hT : 6e6 ≤ T) (hq : T / 6 < q)
    (hq16 : 16 * (q : ℝ) ≤ T ^ 3 / U2 T) :
    4 * (√(kap1 (T ^ 3) (U2 T) (V2 T)) * (√((T ^ 3) ^ 2 / (16 * q) + q * T ^ 3) * (2 / 3 *
      (Real.log (2 * 8 * q) * √(Real.log (2 * 8 * q)) - Real.log (V2 T) * √(Real.log (V2 T)))) +
      T ^ 3 * (√(Real.log (V2 T)) + 1 / √(Real.log (V2 T))) / √(V2 T) +
      √(T ^ 3) * √(Real.log (2 * 8 * q)) * √(2 * 8 * q))) ≤
    4 * (0.49075 * (√6 / 4 * (√1.03 * 2.0795 * √(Real.log T + 0.9809)) +
      0.007143 * (√(2 * Real.log T - 7.1106) * (Real.log T - 6.0119)) +
      1.73207 * (√(Real.log T - 1.0986) + 1 / √(Real.log T - 1.0986)) +
      0.028572 * √(2 * Real.log T - 7.1106))) * (T ^ 2 * √T) := by
  obtain ⟨hqT, hxU, hq6⟩ := a1_facts hT hq hq16
  have hT0 : 0 < T := by linarith
  have hq0 : (0 : ℝ) < q := by linarith
  set L := Real.log T with hLdef
  have hL := fifteen_six_le_log hT
  have hV := V2_ge' hT
  have hVle := V2_le hT0
  have hV0 : (0 : ℝ) < V2 T := by linarith
  have hsT : 0 < √T := Real.sqrt_pos.2 hT0
  have hss : √T * √T = T := Real.mul_self_sqrt hT0.le
  -- `u`, `ℓ`.
  set u := 6 * q / T with hudef
  have hu1 : 1 ≤ u := by rw [hudef, le_div_iff₀ hT0]; linarith
  have hu0 : 0 < u := by linarith
  set ℓ := Real.log u with hℓdef
  have hℓ : 0 ≤ ℓ := Real.log_nonneg hu1
  have hexp : rexp ℓ = u := Real.exp_log hu0
  have hqu : (q : ℝ) = T / 6 * u := by rw [hudef]; field_simp
  -- logs.
  set A := Real.log (2 * 8 * q) with hAdef
  set Vl := Real.log (V2 T) with hVldef
  have hVl1 : 1 ≤ Vl := by
    rw [hVldef, Real.le_log_iff_exp_le hV0]; linarith [Real.exp_one_lt_d9]
  have hVlL : Vl ≤ L - 1.0986 := by
    have := Real.log_le_log hV0 hVle
    rw [Real.log_div hT0.ne' (by norm_num)] at this; linarith [log3_ge]
  have hVA : Vl ≤ A := Real.log_le_log hV0 (by linarith)
  have hA1 : A ≤ L + 0.9809 + ℓ := by
    have : (2 : ℝ) * 8 * q = T * (8 / 3) * u := by rw [hqu]; ring
    rw [hAdef, this, Real.log_mul (by positivity) hu0.ne', Real.log_mul hT0.ne' (by norm_num)]
    linarith [log_8_3_le]
  have hA2 : A ≤ 2 * L - 7.1106 := by
    have h1 : (2 : ℝ) * 8 * q ≤ T ^ 2 / 1224.99 := by rw [le_div_iff₀ (by norm_num)]; linarith
    have := Real.log_le_log (by positivity) h1
    rw [Real.log_div (by positivity) (by norm_num), Real.log_pow] at this
    push_cast at this; rw [hAdef, hLdef]; linarith [log_1224_ge]
  have hAV1 : A - Vl ≤ 2.0795 + ℓ := by
    have h1 : (2 : ℝ) * 8 * q / V2 T ≤ 8.0001 * u := by
      rw [div_le_iff₀ hV0, hqu]; nlinarith [mul_le_mul_of_nonneg_left hV hu0.le, mul_pos hu0 hT0]
    have := Real.log_le_log (by positivity) h1
    rw [Real.log_div (by positivity) hV0.ne', Real.log_mul (by norm_num) hu0.ne'] at this
    rw [hAdef, hVldef, hℓdef]; linarith [log_8_le]
  have hAV2 : A - Vl ≤ L - 6.0119 := by
    have h1 : (2 : ℝ) * 8 * q / V2 T ≤ T / 408.32 := by
      rw [div_le_div_iff₀ hV0 (by norm_num)]
      have : 2 * 8 * (q : ℝ) * 1224.99 ≤ T ^ 2 := by linarith
      nlinarith [mul_le_mul_of_nonneg_left hV hT0.le]
    have := Real.log_le_log (by positivity) h1
    rw [Real.log_div (by positivity) hV0.ne', Real.log_div hT0.ne' (by norm_num)] at this
    rw [hAdef, hVldef, hLdef]; linarith [log_408326_ge]
  have hA0 : 0 ≤ A := by linarith
  -- `√κ`.
  have hκ := kap1_le_second hT
  have hsκ : √(kap1 (T ^ 3) (U2 T) (V2 T)) ≤ 0.49075 := by
    rw [Real.sqrt_le_left (by norm_num)]; linarith
  -- The four pieces.
  have hW : 2 / 3 * (A * √A - Vl * √Vl) ≤ √A * (A - Vl) :=
    three_halves_sub_le (by linarith) hVA
  have hM : √((T ^ 3) ^ 2 / (16 * q) + q * T ^ 3) ≤ T ^ 3 / (4 * √q) + √q * (T * √T) := by
    have h1 : √((T ^ 3) ^ 2 / (16 * q)) = T ^ 3 / (4 * √q) := by
      rw [Real.sqrt_div' _ (by positivity), Real.sqrt_sq (by positivity),
        Real.sqrt_mul (by norm_num), show √(16 : ℝ) = 4 by
          rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    have h2 : √(q * T ^ 3) = √q * (T * √T) := by
      rw [Real.sqrt_mul hq0.le, show T ^ 3 = T ^ 2 * T by ring, Real.sqrt_mul (by positivity),
        Real.sqrt_sq hT0.le]
    rw [← h1, ← h2]
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [Real.sq_sqrt (show 0 ≤ (T ^ 3) ^ 2 / (16 * q) by positivity),
      Real.sq_sqrt (show 0 ≤ (q : ℝ) * T ^ 3 by positivity),
      mul_nonneg (Real.sqrt_nonneg ((T ^ 3) ^ 2 / (16 * q))) (Real.sqrt_nonneg (q * T ^ 3))]
  -- piece 1a.
  have hP1a : T ^ 3 / (4 * √q) * (√A * (A - Vl)) ≤
      √6 / 4 * (√1.03 * 2.0795 * √(L + 0.9809)) * (T ^ 2 * √T) := by
    have hsu : 0 < √u := Real.sqrt_pos.2 hu0
    have hsq : √(q : ℝ) = √(T / 6) * √u := by rw [hqu, Real.sqrt_mul (by positivity)]
    have hT6 : √(T / 6) = √T / √6 := Real.sqrt_div' _ (by norm_num)
    have hs6 : 0 < √(6 : ℝ) := by positivity
    have e : T ^ 3 / (4 * √q) = √6 / 4 * (T ^ 2 * √T) / √u := by
      rw [hsq, hT6]
      have : T ^ 3 = T ^ 2 * (√T * √T) := by rw [hss]; ring
      rw [this]; field_simp
    rw [e]
    have hk : √A * (A - Vl) / √u ≤ √1.03 * 2.0795 * √(L + 0.9809) := by
      have h1 : √A * (A - Vl) ≤ √(L + 0.9809 + ℓ) * (2.0795 + ℓ) :=
        mul_le_mul (Real.sqrt_le_sqrt hA1) hAV1 (by linarith) (Real.sqrt_nonneg _)
      have h2 := decay_M3 (L' := L + 0.9809) (by linarith) hℓ
      rw [hexp] at h2
      rw [div_le_iff₀ hsu]
      have h3 : √(L + 0.9809 + ℓ) * (2.0795 + ℓ) ≤ √1.03 * 2.0795 * √(L + 0.9809) * √u := by
        rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 2.0795 + ℓ by linarith), ← Real.sqrt_mul (by positivity),
          ← Real.sqrt_sq (show (0 : ℝ) ≤ 2.0795 by norm_num), ← Real.sqrt_mul (by norm_num),
          ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
        apply Real.sqrt_le_sqrt
        nlinarith
      linarith
    calc √6 / 4 * (T ^ 2 * √T) / √u * (√A * (A - Vl))
        = √6 / 4 * (T ^ 2 * √T) * (√A * (A - Vl) / √u) := by ring
      _ ≤ √6 / 4 * (T ^ 2 * √T) * (√1.03 * 2.0795 * √(L + 0.9809)) := by gcongr
      _ = _ := by ring
  -- piece 1b.
  have hP1b : √q * (T * √T) * (√A * (A - Vl)) ≤
      0.007143 * (√(2 * L - 7.1106) * (L - 6.0119)) * (T ^ 2 * √T) := by
    have h1 : √(q : ℝ) ≤ 0.007143 * T := by
      rw [Real.sqrt_le_left (by positivity)]; nlinarith [sq_nonneg T]
    have h2 : √A * (A - Vl) ≤ √(2 * L - 7.1106) * (L - 6.0119) :=
      mul_le_mul (Real.sqrt_le_sqrt hA2) hAV2 (by linarith) (Real.sqrt_nonneg _)
    calc √q * (T * √T) * (√A * (A - Vl))
        ≤ 0.007143 * T * (T * √T) * (√(2 * L - 7.1106) * (L - 6.0119)) := by
          gcongr
      _ = _ := by ring
  -- piece 2.
  have hP2 : T ^ 3 * (√Vl + 1 / √Vl) / √(V2 T) ≤
      1.73207 * (√(L - 1.0986) + 1 / √(L - 1.0986)) * (T ^ 2 * √T) := by
    have h1 := sqrt_add_inv_sqrt_mono hVl1 hVlL
    have hsV : 0 < √(V2 T : ℝ) := Real.sqrt_pos.2 hV0
    have h2 : T ^ 3 / √(V2 T) ≤ 1.73207 * (T ^ 2 * √T) := by
      rw [div_le_iff₀ hsV]
      have h3 : √(0.33333 * T) ≤ √(V2 T) := Real.sqrt_le_sqrt hV
      have h4 : √(0.33333 * T) = √0.33333 * √T := Real.sqrt_mul (by norm_num) T
      have h5 : 1 ≤ 1.73207 * √0.33333 := by
        have : 0.577347 ≤ √0.33333 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
        linarith
      have : T ^ 3 ≤ 1.73207 * (T ^ 2 * √T) * √(0.33333 * T) := by
        rw [h4]
        have : T ^ 3 = T ^ 2 * (√T * √T) := by rw [hss]; ring
        rw [this]
        have : 0 ≤ T ^ 2 * √T * √T := by positivity
        nlinarith
      calc T ^ 3 ≤ 1.73207 * (T ^ 2 * √T) * √(0.33333 * T) := this
        _ ≤ _ := by gcongr
    have hpos : 0 ≤ √Vl + 1 / √Vl := by positivity
    calc T ^ 3 * (√Vl + 1 / √Vl) / √(V2 T) = T ^ 3 / √(V2 T) * (√Vl + 1 / √Vl) := by ring
      _ ≤ 1.73207 * (T ^ 2 * √T) * (√(L - 1.0986) + 1 / √(L - 1.0986)) :=
          mul_le_mul h2 h1 hpos (by positivity)
      _ = _ := by ring
  -- piece 3.
  have hP3 : √(T ^ 3) * √A * √(2 * 8 * q) ≤ 0.028572 * √(2 * L - 7.1106) * (T ^ 2 * √T) := by
    have h1 : √(T ^ 3) = T * √T := by
      rw [show T ^ 3 = T ^ 2 * T by ring, Real.sqrt_mul (by positivity), Real.sqrt_sq hT0.le]
    have h2 : √(2 * 8 * (q : ℝ)) ≤ 0.028572 * T := by
      rw [Real.sqrt_le_left (by positivity)]; nlinarith [sq_nonneg T]
    rw [h1]
    calc T * √T * √A * √(2 * 8 * q) ≤ T * √T * √(2 * L - 7.1106) * (0.028572 * T) := by
          gcongr
      _ = _ := by ring
  -- Assemble.
  have hW0 : 0 ≤ 2 / 3 * (A * √A - Vl * √Vl) := by
    have := Real.sqrt_le_sqrt hVA
    have : 0 ≤ √Vl := Real.sqrt_nonneg _
    nlinarith
  have hsum : √((T ^ 3) ^ 2 / (16 * q) + q * T ^ 3) * (2 / 3 * (A * √A - Vl * √Vl)) ≤
      T ^ 3 / (4 * √q) * (√A * (A - Vl)) + √q * (T * √T) * (√A * (A - Vl)) := by
    calc √((T ^ 3) ^ 2 / (16 * q) + q * T ^ 3) * (2 / 3 * (A * √A - Vl * √Vl))
        ≤ (T ^ 3 / (4 * √q) + √q * (T * √T)) * (√A * (A - Vl)) :=
          mul_le_mul hM hW hW0 (by positivity)
      _ = _ := by ring
  have hin : √((T ^ 3) ^ 2 / (16 * q) + q * T ^ 3) * (2 / 3 * (A * √A - Vl * √Vl)) +
      T ^ 3 * (√Vl + 1 / √Vl) / √(V2 T) + √(T ^ 3) * √A * √(2 * 8 * q) ≤
      (√6 / 4 * (√1.03 * 2.0795 * √(L + 0.9809)) +
      0.007143 * (√(2 * L - 7.1106) * (L - 6.0119)) +
      1.73207 * (√(L - 1.0986) + 1 / √(L - 1.0986)) +
      0.028572 * √(2 * L - 7.1106)) * (T ^ 2 * √T) := by
    nlinarith
  have hin0 : 0 ≤ √((T ^ 3) ^ 2 / (16 * q) + q * T ^ 3) * (2 / 3 * (A * √A - Vl * √Vl)) +
      T ^ 3 * (√Vl + 1 / √Vl) / √(V2 T) + √(T ^ 3) * √A * √(2 * 8 * q) := by positivity
  calc 4 * (√(kap1 (T ^ 3) (U2 T) (V2 T)) *
        (√((T ^ 3) ^ 2 / (16 * q) + q * T ^ 3) * (2 / 3 * (A * √A - Vl * √Vl)) +
          T ^ 3 * (√Vl + 1 / √Vl) / √(V2 T) + √(T ^ 3) * √A * √(2 * 8 * q)))
      ≤ 4 * (0.49075 * ((√6 / 4 * (√1.03 * 2.0795 * √(L + 0.9809)) +
          0.007143 * (√(2 * L - 7.1106) * (L - 6.0119)) +
          1.73207 * (√(L - 1.0986) + 1 / √(L - 1.0986)) +
          0.028572 * √(2 * L - 7.1106)) * (T ^ 2 * √T))) := by
        gcongr
    _ = _ := by ring

/-- `|2α - a/q - k| ≤ 1/(qQ)` from `Approx2`. -/

theorem log_13066_ge : (9.4778 : ℝ) ≤ Real.log 13066.56 := by
  have := le_log_num (z := 13066.56) 9 0.4778 (by norm_num) (by norm_num) (by norm_num [taylor6])
  norm_num at this ⊢; linarith

theorem log_28_ge : (3.3325 : ℝ) ≤ Real.log 28.0099 := by
  have := le_log_num (z := 28.0099) 3 0.3325 (by norm_num) (by norm_num) (by norm_num [taylor6])
  norm_num at this ⊢; linarith

theorem log_2_6259_ge : (0.9654 : ℝ) ≤ Real.log 2.6259 := by
  have := le_log_num (z := 2.6259) 0 0.9654 (by norm_num) (by norm_num) (by norm_num [taylor6])
  norm_num at this ⊢; linarith

theorem log_3_3325_ge : (1.2037 : ℝ) ≤ Real.log 3.3325 := by
  have := le_log_num (z := 3.3325) 1 0.2037 (by norm_num) (by norm_num) (by norm_num [taylor6])
  norm_num at this ⊢; linarith

theorem log_466_ge : (6.1452 : ℝ) ≤ Real.log 466.49 := by
  have := le_log_num (z := 466.49) 6 0.1452 (by norm_num) (by norm_num) (by norm_num [taylor6])
  norm_num at this ⊢; linarith

theorem log_99_le : Real.log 99.68 ≤ 4.603 := by
  have := log_le_num (z := 99.68) 4 0.603 (by norm_num) (by norm_num) (by norm_num [taylor6])
  norm_num at this ⊢; linarith
end TernaryGoldbach.MinorArcs


namespace TernaryGoldbach.MinorArcs
theorem b_facts {α δ T : ℝ} {a : ℤ} {q : ℕ} (hT : 6e6 ≤ T)
    (h : Approx2 α (T ^ 3) δ a q (Q2 T)) (hδq : 8 * (T / 6) < |δ| * q) :
    4 * T / 3 < |δ| * q ∧ |δ| * q ≤ 349 * T := by
  have hT0 : 0 < T := by linarith
  obtain ⟨hq1, -, -, hδQ, -⟩ := h
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
  refine ⟨by linarith, ?_⟩
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < T ^ 3), div_le_div_iff₀ (by positivity)
    (by unfold Q2; positivity), one_mul] at hδQ
  unfold Q2 at hδQ
  have : |δ| * q * T ^ 2 ≤ 349 * T * T ^ 2 := by nlinarith
  exact le_of_mul_le_mul_right this (by positivity)
end TernaryGoldbach.MinorArcs


namespace TernaryGoldbach.MinorArcs
variable [Fact TernaryGoldbach.PlattGRH] [Fact TernaryGoldbach.RamareMoebius]
theorem log_32_3_le : Real.log (32 / 3) ≤ 2.3672 := by
  have := log_le_num (z := 32 / 3) 2 0.3672 (by norm_num) (by norm_num) (by norm_num [taylor6])
  norm_num at this ⊢; linarith

theorem log_32_le : Real.log 32.0004 ≤ 3.4658 := by
  have := log_le_num (z := 32.0004) 3 0.4658 (by norm_num) (by norm_num) (by norm_num [taylor6])
  norm_num at this ⊢; linarith

theorem decay_M3b {L' ℓ : ℝ} (hL : 17 ≤ L') (hℓ : 0 ≤ ℓ) :
    (3.4658 + ℓ) ^ 2 * (L' + ℓ) ≤ 3.4658 ^ 2 * L' * rexp ℓ := by
  have he := Real.sum_le_exp_of_nonneg hℓ 4
  norm_num [Finset.sum_range_succ, Nat.factorial] at he
  have h3 : 0 ≤ ℓ ^ 3 := by positivity
  have h2 : 0 ≤ ℓ ^ 2 := by positivity
  have hL0 : 0 ≤ L' := by linarith
  nlinarith [mul_nonneg hL0 hℓ, mul_nonneg hL0 h2, mul_nonneg hL0 h3, mul_le_mul_of_nonneg_left he
    (by positivity : (0 : ℝ) ≤ 3.4658 ^ 2 * L')]

/-- Common facts for case (b): `4T/3 < |δ|q ≤ 349T`. -/

theorem eps1_bounds {T : ℝ} (hT : 6e6 ≤ T) :
    0.142448 ≤ T ^ 3 / (2 * U2 T * Q2 T) ∧ T ^ 3 / (2 * U2 T * Q2 T) ≤ 0.142451 := by
  have hT0 : 0 < T := by linarith
  have hU := U2_le hT0
  have hU' := U2_ge' hT
  have hU0 := U2_pos hT
  have e : T ^ 3 / (2 * U2 T * Q2 T) = 349 * T / (2 * U2 T) := by unfold Q2; field_simp
  rw [e]
  constructor
  · rw [le_div_iff₀ (by positivity)]; nlinarith
  · rw [div_le_iff₀ (by positivity)]; nlinarith

theorem b_M3_le {α δ T : ℝ} {a : ℤ} {q : ℕ} (hT : 6e6 ≤ T)
    (h : Approx2 α (T ^ 3) δ a q (Q2 T)) (_hq : (q : ℝ) ≤ T / 6) (hδq : 8 * (T / 6) < |δ| * q) :
    4 * (√(kap1 (T ^ 3) (U2 T) (V2 T)) * (√((T ^ 3) ^ 2 / (2 * |δ| * q) +
      (T ^ 3) ^ 2 / (16 * (1 - T / 6 / Q2 T) * Q2 T)) * (2 / 3 *
      (Real.log (8 * |δ| * q) * √(Real.log (8 * |δ| * q)) - Real.log (V2 T) * √(Real.log (V2 T)))) +
      √(1 / (2 * (1 - T / 6 / Q2 T))) * T ^ 3 * (√(Real.log (V2 T)) + 1 / √(Real.log (V2 T))) /
        √(V2 T) +
      √(T ^ 3) * √(Real.log (8 * |δ| * q)) * √(8 * |δ| * q))) ≤
    4 * (0.49075 * (0.612373 * (3.4658 * √(Real.log T + 2.3672)) +
      0.0019072 * (√(2 * Real.log T - 7.1106) * (Real.log T - 6.0119)) +
      0.70712 * 1.73207 * (√(Real.log T - 1.0986) + 1 / √(Real.log T - 1.0986)) +
      0.02158 * √(2 * Real.log T - 7.1106))) * (T ^ 2 * √T) := by
  obtain ⟨hD1, hD2⟩ := b_facts hT h hδq
  have hT0 : 0 < T := by linarith
  have hsT := sqrt_ge_2449 hT
  have hss : √T * √T = T := Real.mul_self_sqrt hT0.le
  set L := Real.log T with hLdef
  have hL := fifteen_six_le_log hT
  have hV := V2_ge' hT
  have hVle := V2_le hT0
  have hV0 : (0 : ℝ) < V2 T := by linarith
  have hxU := xU2_le hT
  set D := |δ| * q with hDdef
  have hD0 : 0 < D := by linarith
  set u := 3 * D / (4 * T) with hudef
  have hu1 : 1 ≤ u := by rw [hudef, le_div_iff₀ (by positivity)]; linarith
  have hu0 : 0 < u := by linarith
  set ℓ := Real.log u with hℓdef
  have hℓ : 0 ≤ ℓ := Real.log_nonneg hu1
  have hexp : rexp ℓ = u := Real.exp_log hu0
  have hDu : D = 4 * T / 3 * u := by rw [hudef]; field_simp
  have h8D' : 8 * |δ| * q = 8 * D := by rw [hDdef]; ring
  have h8D : 8 * D ≤ T ^ 3 / U2 T := by
    have : 8 * D ≤ 2792 * T := by linarith
    have : 2792 * T ≤ T ^ 2 / 1225 := by rw [le_div_iff₀ (by norm_num)]; nlinarith
    linarith [xU2_ge hT]
  have hpos8 : 0 < 8 * |δ| * q := by rw [h8D']; linarith
  -- logs.
  set A := Real.log (8 * |δ| * q) with hAdef
  set Vl := Real.log (V2 T) with hVldef
  have hVl1 : 1 ≤ Vl := by
    rw [hVldef, Real.le_log_iff_exp_le hV0]; linarith [Real.exp_one_lt_d9, V2_ge_50000 hT]
  have hVlL : Vl ≤ L - 1.0986 := by
    have := Real.log_le_log hV0 hVle
    rw [Real.log_div hT0.ne' (by norm_num)] at this; rw [hVldef, hLdef]; linarith [log3_ge]
  have hVA : Vl ≤ A := Real.log_le_log hV0 (by rw [h8D']; linarith)
  have hA1 : A ≤ L + 2.3672 + ℓ := by
    have : 8 * |δ| * q = T * (32 / 3) * u := by rw [h8D', hDu]; ring
    rw [hAdef, this, Real.log_mul (by positivity) hu0.ne', Real.log_mul hT0.ne' (by norm_num)]
    linarith [log_32_3_le]
  have hA2 : A ≤ 2 * L - 7.1106 := by
    have h1 : 8 * |δ| * q ≤ T ^ 2 / 1224.99 := by rw [h8D']; linarith
    have := Real.log_le_log hpos8 h1
    rw [Real.log_div (by positivity) (by norm_num), Real.log_pow] at this
    push_cast at this; rw [hAdef, hLdef]; linarith [log_1224_ge]
  have hAV1 : A - Vl ≤ 3.4658 + ℓ := by
    have h1 : 8 * |δ| * q / V2 T ≤ 32.0004 * u := by
      rw [div_le_iff₀ hV0, h8D', hDu]; nlinarith [mul_le_mul_of_nonneg_left hV hu0.le, mul_pos hu0 hT0]
    have := Real.log_le_log (div_pos hpos8 hV0) h1
    rw [Real.log_div hpos8.ne' hV0.ne', Real.log_mul (by norm_num) hu0.ne'] at this
    rw [hAdef, hVldef, hℓdef]; linarith [log_32_le]
  have hAV2 : A - Vl ≤ L - 6.0119 := by
    have h1 : 8 * |δ| * q / V2 T ≤ T / 408.32 := by
      rw [div_le_div_iff₀ hV0 (by norm_num)]
      have : 8 * |δ| * q * 1224.99 ≤ T ^ 2 := by
        have := h8D.trans hxU; rw [h8D']; rwa [le_div_iff₀ (by norm_num)] at this
      nlinarith [mul_le_mul_of_nonneg_left hV hT0.le]
    have := Real.log_le_log (div_pos hpos8 hV0) h1
    rw [Real.log_div hpos8.ne' hV0.ne', Real.log_div hT0.ne' (by norm_num)] at this
    rw [hAdef, hVldef, hLdef]; linarith [log_408326_ge]
  have hA0 : 0 ≤ A := by linarith
  have hκ := kap1_le_second hT
  have hsκ : √(kap1 (T ^ 3) (U2 T) (V2 T)) ≤ 0.49075 := by
    rw [Real.sqrt_le_left (by norm_num)]; linarith
  -- `ρ = 349/6T`.
  have hQ0 : 0 < Q2 T := by unfold Q2; positivity
  have hρQ : (1 - T / 6 / Q2 T) * Q2 T ≥ 0.99999 * Q2 T := by
    have : T / 6 / Q2 T ≤ 0.00001 := by
      unfold Q2; rw [div_le_iff₀ (by positivity)]; nlinarith
    nlinarith
  have hρ0 : 0.99999 ≤ 1 - T / 6 / Q2 T := by
    have : T / 6 / Q2 T ≤ 0.00001 := by
      unfold Q2; rw [div_le_iff₀ (by positivity)]; nlinarith
    linarith
  have hW : 2 / 3 * (A * √A - Vl * √Vl) ≤ √A * (A - Vl) :=
    three_halves_sub_le (by linarith) hVA
  have hW0 : 0 ≤ 2 / 3 * (A * √A - Vl * √Vl) := by
    have := Real.sqrt_le_sqrt hVA
    have : 0 ≤ √Vl := Real.sqrt_nonneg _
    nlinarith
  -- `√M ≤ x/√(2D) + x/(4√((1-ρ)Q₀))`.
  have hM : √((T ^ 3) ^ 2 / (2 * |δ| * q) + (T ^ 3) ^ 2 / (16 * (1 - T / 6 / Q2 T) * Q2 T)) ≤
      0.612373 * (T ^ 2 * √T) / √u + 0.0019072 * (T ^ 2 * √T) := by
    have h1 : √((T ^ 3) ^ 2 / (2 * |δ| * q)) ≤ 0.612373 * (T ^ 2 * √T) / √u := by
      have hsu : 0 < √u := Real.sqrt_pos.2 hu0
      rw [Real.sqrt_le_left (by positivity), div_pow, mul_pow, mul_pow, sq (√T), hss,
        Real.sq_sqrt hu0.le, show 2 * |δ| * q = 2 * D by rw [hDdef]; ring, hDu,
        div_le_div_iff₀ (by positivity) hu0]
      nlinarith [pow_pos hT0 5, mul_pos (pow_pos hT0 6) hu0]
    have h2 : √((T ^ 3) ^ 2 / (16 * (1 - T / 6 / Q2 T) * Q2 T)) ≤ 0.0019072 * (T ^ 2 * √T) := by
      rw [Real.sqrt_le_left (by positivity), div_le_iff₀ (by positivity)]
      have h3 : 16 * (0.99999 * Q2 T) ≤ 16 * ((1 - T / 6 / Q2 T) * Q2 T) := by linarith
      have h4 : (0.0019072 * (T ^ 2 * √T)) ^ 2 = 0.0019072 ^ 2 * T ^ 5 := by
        rw [mul_pow, mul_pow, sq (√T), hss]; ring
      rw [h4]; unfold Q2 at h3 ⊢
      have hTT : 2449 ^ 2 ≤ T := by nlinarith
      nlinarith [pow_pos hT0 6, pow_pos hT0 7]
    have h12 : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → √(a + b) ≤ √a + √b := fun a b ha hb => by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sqrt_nonneg a, Real.sqrt_nonneg b,
        mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)]
    refine (h12 _ _ (by positivity) (by positivity)).trans (by linarith)
  -- piece 1a.
  have hP1a : 0.612373 * (T ^ 2 * √T) / √u * (√A * (A - Vl)) ≤
      0.612373 * (3.4658 * √(L + 2.3672)) * (T ^ 2 * √T) := by
    have hsu : 0 < √u := Real.sqrt_pos.2 hu0
    have hk : √A * (A - Vl) / √u ≤ 3.4658 * √(L + 2.3672) := by
      have h1 : √A * (A - Vl) ≤ √(L + 2.3672 + ℓ) * (3.4658 + ℓ) :=
        mul_le_mul (Real.sqrt_le_sqrt hA1) hAV1 (by linarith) (Real.sqrt_nonneg _)
      have h2 := decay_M3b (L' := L + 2.3672) (by linarith) hℓ
      rw [hexp] at h2
      rw [div_le_iff₀ hsu]
      have h3 : √(L + 2.3672 + ℓ) * (3.4658 + ℓ) ≤ 3.4658 * √(L + 2.3672) * √u := by
        rw [← Real.sqrt_sq (show (0 : ℝ) ≤ 3.4658 + ℓ by linarith), ← Real.sqrt_mul (by positivity),
          ← Real.sqrt_sq (show (0 : ℝ) ≤ 3.4658 by norm_num), ← Real.sqrt_mul (by norm_num),
          ← Real.sqrt_mul (by positivity)]
        apply Real.sqrt_le_sqrt
        nlinarith
      linarith
    calc 0.612373 * (T ^ 2 * √T) / √u * (√A * (A - Vl))
        = 0.612373 * (T ^ 2 * √T) * (√A * (A - Vl) / √u) := by ring
      _ ≤ 0.612373 * (T ^ 2 * √T) * (3.4658 * √(L + 2.3672)) := by gcongr
      _ = _ := by ring
  -- piece 1b.
  have hP1b : 0.0019072 * (T ^ 2 * √T) * (√A * (A - Vl)) ≤
      0.0019072 * (√(2 * L - 7.1106) * (L - 6.0119)) * (T ^ 2 * √T) := by
    have h2 : √A * (A - Vl) ≤ √(2 * L - 7.1106) * (L - 6.0119) :=
      mul_le_mul (Real.sqrt_le_sqrt hA2) hAV2 (by linarith) (Real.sqrt_nonneg _)
    have : 0 ≤ T ^ 2 * √T := by positivity
    nlinarith
  -- piece 2.
  have hP2 : √(1 / (2 * (1 - T / 6 / Q2 T))) * T ^ 3 * (√Vl + 1 / √Vl) / √(V2 T) ≤
      0.70712 * 1.73207 * (√(L - 1.0986) + 1 / √(L - 1.0986)) * (T ^ 2 * √T) := by
    have h0 : √(1 / (2 * (1 - T / 6 / Q2 T))) ≤ 0.70712 := by
      rw [Real.sqrt_le_left (by norm_num), div_le_iff₀ (by linarith)]; nlinarith
    have h1 := sqrt_add_inv_sqrt_mono hVl1 hVlL
    have hsV : 0 < √(V2 T : ℝ) := Real.sqrt_pos.2 hV0
    have h2 : T ^ 3 / √(V2 T) ≤ 1.73207 * (T ^ 2 * √T) := by
      rw [div_le_iff₀ hsV]
      have h3 : √(0.33333 * T) ≤ √(V2 T) := Real.sqrt_le_sqrt hV
      have h4 : √(0.33333 * T) = √0.33333 * √T := Real.sqrt_mul (by norm_num) T
      have h5 : 1 ≤ 1.73207 * √0.33333 := by
        have : 0.577347 ≤ √0.33333 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
        linarith
      have : T ^ 3 ≤ 1.73207 * (T ^ 2 * √T) * √(0.33333 * T) := by
        rw [h4]
        have : T ^ 3 = T ^ 2 * (√T * √T) := by rw [hss]; ring
        rw [this]
        have : 0 ≤ T ^ 2 * √T * √T := by positivity
        nlinarith
      calc T ^ 3 ≤ 1.73207 * (T ^ 2 * √T) * √(0.33333 * T) := this
        _ ≤ _ := by gcongr
    have hpos : 0 ≤ √Vl + 1 / √Vl := by positivity
    calc √(1 / (2 * (1 - T / 6 / Q2 T))) * T ^ 3 * (√Vl + 1 / √Vl) / √(V2 T)
        = √(1 / (2 * (1 - T / 6 / Q2 T))) * (T ^ 3 / √(V2 T)) * (√Vl + 1 / √Vl) := by ring
      _ ≤ 0.70712 * (1.73207 * (T ^ 2 * √T)) * (√(L - 1.0986) + 1 / √(L - 1.0986)) := by
          gcongr
      _ = _ := by ring
  -- piece 3.
  have hP3 : √(T ^ 3) * √A * √(8 * |δ| * q) ≤ 0.02158 * √(2 * L - 7.1106) * (T ^ 2 * √T) := by
    have h1 : √(T ^ 3) = T * √T := by
      rw [show T ^ 3 = T ^ 2 * T by ring, Real.sqrt_mul (by positivity), Real.sqrt_sq hT0.le]
    have h2 : √(8 * |δ| * q) ≤ 0.02158 * T := by
      rw [Real.sqrt_le_left (by positivity), h8D']
      have : 8 * D ≤ 2792 * T := by linarith
      nlinarith
    rw [h1]
    calc T * √T * √A * √(8 * |δ| * q) ≤ T * √T * √(2 * L - 7.1106) * (0.02158 * T) := by
          gcongr
      _ = _ := by ring
  -- Assemble.
  have hsum : √((T ^ 3) ^ 2 / (2 * |δ| * q) + (T ^ 3) ^ 2 / (16 * (1 - T / 6 / Q2 T) * Q2 T)) *
      (2 / 3 * (A * √A - Vl * √Vl)) ≤
      0.612373 * (T ^ 2 * √T) / √u * (√A * (A - Vl)) + 0.0019072 * (T ^ 2 * √T) * (√A * (A - Vl)) := by
    calc _ ≤ (0.612373 * (T ^ 2 * √T) / √u + 0.0019072 * (T ^ 2 * √T)) * (√A * (A - Vl)) :=
          mul_le_mul hM hW hW0 (by positivity)
      _ = _ := by ring
  have hin0 : 0 ≤ √((T ^ 3) ^ 2 / (2 * |δ| * q) + (T ^ 3) ^ 2 / (16 * (1 - T / 6 / Q2 T) * Q2 T)) *
      (2 / 3 * (A * √A - Vl * √Vl)) +
      √(1 / (2 * (1 - T / 6 / Q2 T))) * T ^ 3 * (√Vl + 1 / √Vl) / √(V2 T) +
      √(T ^ 3) * √A * √(8 * |δ| * q) := by positivity
  have hin : √((T ^ 3) ^ 2 / (2 * |δ| * q) + (T ^ 3) ^ 2 / (16 * (1 - T / 6 / Q2 T) * Q2 T)) *
      (2 / 3 * (A * √A - Vl * √Vl)) +
      √(1 / (2 * (1 - T / 6 / Q2 T))) * T ^ 3 * (√Vl + 1 / √Vl) / √(V2 T) +
      √(T ^ 3) * √A * √(8 * |δ| * q) ≤
      (0.612373 * (3.4658 * √(L + 2.3672)) +
      0.0019072 * (√(2 * L - 7.1106) * (L - 6.0119)) +
      0.70712 * 1.73207 * (√(L - 1.0986) + 1 / √(L - 1.0986)) +
      0.02158 * √(2 * L - 7.1106)) * (T ^ 2 * √T) := by nlinarith
  calc 4 * (√(kap1 (T ^ 3) (U2 T) (V2 T)) *
        (√((T ^ 3) ^ 2 / (2 * |δ| * q) + (T ^ 3) ^ 2 / (16 * (1 - T / 6 / Q2 T) * Q2 T)) *
          (2 / 3 * (A * √A - Vl * √Vl)) +
        √(1 / (2 * (1 - T / 6 / Q2 T))) * T ^ 3 * (√Vl + 1 / √Vl) / √(V2 T) +
        √(T ^ 3) * √A * √(8 * |δ| * q)))
      ≤ 4 * (0.49075 * ((0.612373 * (3.4658 * √(L + 2.3672)) +
          0.0019072 * (√(2 * L - 7.1106) * (L - 6.0119)) +
          0.70712 * 1.73207 * (√(L - 1.0986) + 1 / √(L - 1.0986)) +
          0.02158 * √(2 * L - 7.1106)) * (T ^ 2 * √T))) := by gcongr
    _ = _ := by ring
end TernaryGoldbach.MinorArcs


