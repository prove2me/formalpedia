-- Prove2me | Definitions.hex_aa.hex_6c.Def_ABCleanBridgeV5
-- name    : ABCleanBridgeV5
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-14T06:38:23.541482+00:00
-- url     : https://prove2.me/theorems/aa6cfc8a-2a24-5987-8165-d097e043fbc7
-- title:
--   AB bridge + log constants
-- statement:
--   Clean bridge pack with a1/b coefficients and logarithmic lower bounds.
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


