-- Prove2me | Definitions.hex_4a.hex_c7.Def_BookBridge
-- name    : BookBridge
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T00:27:26.418774+00:00
-- url     : https://prove2.me/theorems/4ac77fc9-1a83-546e-ac73-04196e81842e
-- title:
--   Type I port chunk BookBridge
-- statement:
--   Ported chunk of the calr3/ternary-goldbach formalization: BookBridge
-- source:
--   https://github.com/calr3/ternary-goldbach

import Mathlib
import Definitions.hex_c9.hex_3e.Def_Helfgott_Smoothings
import Definitions.hex_ef.hex_bb.Def_Helfgott_WeightedCounting
import Definitions.hex_d1.hex_ab.Def_Helfgott_MinorArcTypeSums
import Definitions.hex_60.hex_36.Def_TG10_TypeI
import Definitions.hex_bc.hex_33.Def_TG3_Eta2
import Definitions.hex_3d.hex_61.Def_TG2_Circle
open MeasureTheory
open scoped BigOperators Classical
open Finset

/-!
# Bridge: platform Helfgott definitions ↔ repository definitions

The platform ships its own `Helfgott.etaTwo`/`Helfgott.expSum`/`Helfgott.typeILog` (in
`Def_Helfgott_Smoothings`, `Def_Helfgott_WeightedCounting`, `Def_Helfgott_MinorArcTypeSums`),
while the already-published repository blocks define `TernaryGoldbach.e` (TG2_Circle),
`TernaryGoldbach.Helfgott.eta2` (TG3_Eta2) and `TernaryGoldbach.MinorArcs.typeILog`
(TG10_TypeI).  The lemmas below connect the two representations so that the platform's
statement of `typeI1_book` (which uses `Helfgott.typeILog`/`etaTwo`) can be reduced to the
repository's `typeI1_second` (which uses `TernaryGoldbach.MinorArcs.typeILog`).
-/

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

theorem fourier_coe_ofNat (m n : ℕ) (θ : ℝ) :
    fourier ((m * n : ℕ) : ℤ) (θ : AddCircle (1 : ℝ))
      = TernaryGoldbach.e (θ * (m : ℝ) * (n : ℝ)) := by
  rw [fourier_coe_apply]
  unfold TernaryGoldbach.e
  congr 1
  push_cast
  ring

theorem expSum_eq_sum {θ x : ℝ} (hx : 0 < x) {m : ℕ} (hm : 1 ≤ m) :
    Helfgott.expSum (fun n => if Odd n then
        ((Real.log (n : ℝ) : ℂ) * (((Helfgott.etaTwo (((m * n : ℕ) : ℝ) / x) : ℝ) : ℝ) : ℂ)) else 0)
        ((m : ℕ) • (θ : AddCircle (1 : ℝ)))
      = ∑ n ∈ Icc 1 ⌊x⌋₊,
          (if Odd n then (Real.log n : ℂ) * TernaryGoldbach.e (θ * m * n) *
            (TernaryGoldbach.Helfgott.eta2 (m * n / x) : ℂ) else 0) := by
  unfold Helfgott.expSum
  set f : ℕ → ℂ := fun n =>
    (if Odd n then ((Real.log (n : ℝ) : ℂ) * (((Helfgott.etaTwo (((m * n : ℕ) : ℝ) / x) : ℝ) : ℝ) : ℂ)) else 0) *
      fourier (n : ℤ) ((m : ℕ) • (θ : AddCircle (1 : ℝ))) with hf
  have hf0 : f 0 = 0 := by simp [hf]
  have hsupp' : ∀ n ∉ Icc 1 ⌊x⌋₊, f n = 0 := by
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
  rw [tsum_eq_sum (s := Icc 1 ⌊x⌋₊) hsupp']
  refine sum_congr rfl fun n hn => ?_
  by_cases hodd : Odd n
  · simp only [hf, hodd, if_true]
    rw [fourier_nsmul_coe, etaTwo_eq_eta2]
    push_cast
    ring
  · simp only [hf, hodd, if_false]
    ring

theorem typeILog_coe (θ x D : ℝ) (hx : 0 < x) :
    Helfgott.typeILog (θ : AddCircle (1 : ℝ)) x D = TernaryGoldbach.MinorArcs.typeILog θ x D := by
  unfold Helfgott.typeILog TernaryGoldbach.MinorArcs.typeILog
  refine sum_congr rfl fun m hm => ?_
  by_cases hodd : Odd m
  · simp only [hodd, if_true]
    have hm1 : 1 ≤ m := (mem_Icc.1 hm).1
    rw [expSum_eq_sum hx hm1]
    push_cast
    ring
  · simp only [hodd, if_false]

theorem expSum_inner {θ x : ℝ} (hx : 0 < x) {m : ℕ} (hm : 1 ≤ m) :
    Helfgott.expSum (fun k => if Odd k then
        ((Helfgott.etaTwo (((m * k : ℕ) : ℝ) / x) : ℝ) : ℂ) else 0)
        ((m : ℕ) • (θ : AddCircle (1 : ℝ)))
      = ∑ k ∈ Icc 1 ⌊x⌋₊,
          (if Odd k then TernaryGoldbach.e (θ * m * k) *
            (TernaryGoldbach.Helfgott.eta2 (((m * k : ℕ) : ℝ) / x) : ℂ) else 0) := by
  unfold Helfgott.expSum
  set f : ℕ → ℂ := fun k =>
    (if Odd k then ((Helfgott.etaTwo (((m * k : ℕ) : ℝ) / x) : ℝ) : ℂ) else 0) *
      fourier (k : ℤ) ((m : ℕ) • (θ : AddCircle (1 : ℝ))) with hf
  have hf0 : f 0 = 0 := by simp [hf]
  have hsupp' : ∀ k ∉ Icc 1 ⌊x⌋₊, f k = 0 := by
    intro k hk
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · exact hf0
    · have hk' : ¬ (k ≤ ⌊x⌋₊) := fun h => hk (Finset.mem_Icc.2 ⟨by omega, h⟩)
      have hklt : ⌊x⌋₊ < k := Nat.lt_of_not_le hk'
      have hxk : x < (k : ℝ) := by
        have h1 : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
        have h2 : (⌊x⌋₊ : ℝ) + 1 ≤ (k : ℝ) := by
          have : ⌊x⌋₊ + 1 ≤ k := by omega
          exact_mod_cast this
        linarith
      have hmk : x < ((m * k : ℕ) : ℝ) := by
        have h1 : (k : ℝ) ≤ ((m * k : ℕ) : ℝ) := by
          exact_mod_cast Nat.le_mul_of_pos_left k (by omega : 0 < m)
        linarith
      have hkx : 1 ≤ ((m * k : ℕ) : ℝ) / x := by
        rw [le_div_iff₀ hx]; linarith
      have heta := etaTwo_eq_zero_of_one_le hkx
      simp only [hf, heta, Complex.ofReal_zero, mul_zero, zero_mul, ite_self]
  rw [tsum_eq_sum (s := Icc 1 ⌊x⌋₊) hsupp']
  refine sum_congr rfl fun k hk => ?_
  by_cases hodd : Odd k
  · simp only [hf, hodd, if_true]
    rw [fourier_nsmul_coe, etaTwo_eq_eta2]
    push_cast
    ring
  · simp only [hf, hodd, if_false]
    ring

theorem typeI2_coe (θ x U V : ℝ) (hx : 0 < x) :
    Helfgott.typeI2 (θ : AddCircle (1 : ℝ)) x U V = TernaryGoldbach.MinorArcs.typeI2 θ x U V := by
  unfold Helfgott.typeI2 TernaryGoldbach.MinorArcs.typeI2
  refine sum_congr rfl fun v hv => ?_
  by_cases hoddv : Odd v
  · simp only [hoddv, if_true]
    refine congrArg (fun c => ((ArithmeticFunction.vonMangoldt v : ℝ) : ℂ) * c) ?_
    refine sum_congr rfl fun u hu => ?_
    by_cases hoddu : Odd u
    · simp only [hoddu, if_true]
      have hvu1 : 1 ≤ v * u := by exact Nat.mul_pos (mem_Icc.1 hv).1 (mem_Icc.1 hu).1
      rw [expSum_inner hx hvu1]
      congr 1
      refine sum_congr rfl fun x_1 hx1 => ?_
      by_cases hodd : Odd x_1
      · simp only [hodd, if_true]
        congr 1
        · congr 1
          rw [Nat.cast_mul]
          ring
        · congr 1
          rw [Nat.cast_mul]
          rw [Nat.cast_mul]
      · simp only [hodd, if_false]
    · simp only [hoddu, if_false]
  · simp only [hoddv, if_false]

end Bridge


