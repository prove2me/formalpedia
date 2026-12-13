-- Prove2me | Definitions.hex_63.hex_05.Def_BookBridgeII
-- name    : BookBridgeII
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-13T01:54:06.905153+00:00
-- url     : https://prove2.me/theorems/63056323-2956-5c3c-b469-2a01a1fda7e0
-- title:
--   Type I port chunk BookBridgeII
-- statement:
--   Ported chunk of the calr3/ternary-goldbach formalization: BookBridgeII
-- source:
--   https://github.com/calr3/ternary-goldbach

import Mathlib
import Definitions.hex_4a.hex_c7.Def_BookBridge
import Definitions.hex_be.hex_fb.Def_TG22
set_option maxHeartbeats 4000000
open MeasureTheory
open Finset
open scoped BigOperators Classical

namespace Bridge

theorem expSum_II {θ x : ℝ} (hx : 0 < x) {m : ℕ} (hm : 1 ≤ m) (V : ℕ) :
    Helfgott.expSum (fun n => if Odd n ∧ V < n then
        (((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
          ((Helfgott.etaTwo (((m * n : ℕ) : ℝ) / x) : ℝ) : ℂ)) else 0)
        ((m : ℕ) • (θ : AddCircle (1 : ℝ)))
      = ∑ n ∈ Icc 1 ⌊x⌋₊,
          (if Odd n ∧ V < n then ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
            TernaryGoldbach.e (θ * m * n) *
            (TernaryGoldbach.Helfgott.eta2 (((m * n : ℕ) : ℝ) / x) : ℂ) else 0) := by
  unfold Helfgott.expSum
  set f : ℕ → ℂ := fun n =>
    (if Odd n ∧ V < n then ((ArithmeticFunction.vonMangoldt n : ℝ) : ℂ) *
      ((Helfgott.etaTwo (((m * n : ℕ) : ℝ) / x) : ℝ) : ℂ) else 0) *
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
  refine sum_congr rfl fun m hm => ?_
  by_cases hoddm : Odd m
  · simp only [hoddm, if_true]
    rw [expSum_II hx (mem_Icc.1 hm).1 V]
    congr 1
    refine sum_congr rfl fun d hd => ?_
    push_cast
    ring
  · simp only [hoddm, if_false]

end Bridge


