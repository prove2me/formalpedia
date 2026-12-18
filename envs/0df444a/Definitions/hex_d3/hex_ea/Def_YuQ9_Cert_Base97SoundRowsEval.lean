-- Prove2me | Definitions.hex_d3.hex_ea.Def_YuQ9_Cert_Base97SoundRowsEval
-- name    : YuQ9_Cert_Base97SoundRowsEval
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-18T11:35:20.563275+00:00
-- url     : https://prove2.me/theorems/d3ea38ba-0fb5-524c-b359-9858d80d8f95
-- title:
--   YuQ9.Cert.Base97SoundRowsEval: verbatim lift of upstream YuQ9/Cert/Base97SoundRowsEval.lean
-- statement:
--   Verbatim lift of upstream browse/YuQ9/Cert/Base97SoundRowsEval.lean (0 bytes) into its own platform card. The upstream import list is mapped one-for-one onto platform cards (Definitions.Def_*) and Mathlib module imports are kept as they are; the body is otherwise byte-identical to upstream: 12 public constants, 16 private. Absolute-value bars are left exactly as upstream wrote them, because no module in this card's import closure defines its own abs - the notation resolves to Mathlib's abs on a linear ordered additive commutative group, as it does upstream. Verified against the 1943-card live universe: zero constant-vs-constant collisions. Part of the YuQ9/Headline downstream lane.

import Definitions.hex_01.hex_72.Def_YuQ9_Cert_Base97SoundRows
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# `YuQ9.Cert.Base97SoundRowsEval`: Ball96 Enclosure Soundness for `evalEqPoly`, `evalRowPoly` & `evalRowRhsAt`

Proves real-number Ball96 enclosure soundness (`Bmem`) for all 5 equalities `h₀..h₄` and all 102
active Base97 / HC / RHC rows (`0..37, 40..66, 76..96, 99..114`):
- `evalEqRhs_Bmem`, `evalEqPoly_sound`
- `evalRowRhsAt_Bmem`, `evalRowRhs_Bmem`, `evalRowRhsAnchor_Bmem`, `evalRowRhsAt_dom76`
- `E_rowPolyReal_le_evalRowRhs`
- `evalRowPoly_sound`
-/

set_option autoImplicit false

namespace YuQ9.Cert.Base97Sound

open YuHalf.Cert YuQ9.Cert.Base97Eval QStab YuQ9.Base97 YuQ9.Base97.Rows YuQ9.Base97.Stein

private lemma nat_beq_false {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  cases hb : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true hb) h

private lemma nat_ble_false {a b : ℕ} (h : ¬(a ≤ b)) : Nat.ble a b = false := by
  cases hb : Nat.ble a b
  · rfl
  · exact absurd (Nat.ble_eq.mp hb) h

private lemma Bmem_rat_const (n : ℤ) (d : ℕ) (x : ℝ) (hx : (n : ℝ) / (d : ℝ) = x) :
    Bmem (B.ofRat n d) x := by
  have h := Bmem_ofRat n d; rwa [hx] at h

private lemma Bmem_int_const (n : ℤ) (x : ℝ) (hx : (n : ℝ) = x) :
    Bmem (B.ofInt n) x := by
  have h := Bmem_ofInt n; rwa [hx] at h

private lemma f2Bi_cons (i j : ℕ) {cB : B} {cR : ℝ} {tB : List (ℕ × ℕ × B)} {tR : List (ℕ × ℕ × ℝ)}
    (hc : Bmem cB cR)
    (ht : List.Forall₂ (fun x y => x.1 = y.1 ∧ x.2.1 = y.2.1 ∧ Bmem x.2.2 y.2.2) tB tR) :
    List.Forall₂ (fun x y => x.1 = y.1 ∧ x.2.1 = y.2.1 ∧ Bmem x.2.2 y.2.2)
      ((i, j, cB) :: tB) ((i, j, cR) :: tR) :=
  .cons ⟨rfl, rfl, hc⟩ ht

private lemma Bmem_rw {b : B} {x y : ℝ} (h : Bmem b x) (heq : x = y) : Bmem b y :=
  heq ▸ h

/-! ## 1. Equalities (`h₀..h₄`) & Row Parameter Tables -/

lemma evalEqRhs_Bmem {j : ℕ} (hj : j ≤ 4) : Bmem (evalEqRhs j) (eqRhsReal j) := by
  interval_cases j <;> simp only [evalEqRhs, eqRhsReal]
  · exact Bmem_one
  · exact Bmem_zero
  · exact Bmem_zero
  · exact Bmem_zero
  · exact Bmem_zero

theorem evalEqPoly_sound {bp : BoxParams} {r β v a b y : ℝ} {j : ℕ} (st : SrcState)
    {aB bB yB : B} (hbp : bp.Sound r β v) (hj : j ≤ 4)
    (ha : Bmem aB a) (hb : Bmem bB b) (hy : Bmem yB y) :
    Bmem ((evalEqPoly bp j st).evalB aB bB yB)
      (eqPolyReal (ratReal bp.r0) st.cReal st.dReal a b y j) := by
  have hc := st.Bmem_cB; have hd := st.Bmem_dB; have hr0 := hbp.r0B_ok
  interval_cases j <;> unfold evalEqPoly eqPolyReal
  · have h := Bmem_evalB_mk ha hb Bmem_evalBiB_nil Bmem_evalUniB_nil Bmem_evalUniB_nil
      (Bmem_evalUniB (.cons Bmem_one .nil) hy)
    exact Bmem_rw h (by simp [evalUniReal])
  · have h := Bmem_evalB_mk ha hb
      (Bmem_evalBiB (f2Bi_cons 0 1 Bmem_one .nil) ha hb) Bmem_evalUniB_nil Bmem_evalUniB_nil
      (Bmem_evalUniB (.cons (Bmem_neg hd) .nil) hy)
    exact Bmem_rw h (by simp [evalBiReal, evalUniReal]; ring)
  · have h := Bmem_evalB_mk ha hb Bmem_evalBiB_nil Bmem_evalUniB_nil Bmem_evalUniB_nil
      (Bmem_evalUniB (.cons Bmem_zero (.cons hc (.cons Bmem_negOne .nil))) hy)
    exact Bmem_rw h (by simp [evalUniReal]; ring)
  · have h := Bmem_evalB_mk ha hb Bmem_evalBiB_nil
      (Bmem_evalUniB (.cons Bmem_zero (.cons Bmem_one .nil)) hy) Bmem_evalUniB_nil
      (Bmem_evalUniB (.cons Bmem_zero (.cons Bmem_zero (.cons (Bmem_neg hr0) .nil))) hy)
    exact Bmem_rw h (by simp [evalUniReal]; ring)
  · have hinv3 := Bmem_rat_const 1 3 (1 / 3) (by norm_num)
    have hr02 := Bmem_sq hr0
    have hr03 := Bmem_mul hr02 hr0
    have h := Bmem_evalB_mk ha hb Bmem_evalBiB_nil
      (Bmem_evalUniB (.cons Bmem_zero (.cons Bmem_zero (.cons Bmem_zero (.cons hinv3 .nil)))) hy) Bmem_evalUniB_nil
      (Bmem_evalUniB (.cons Bmem_zero (.cons Bmem_zero (.cons Bmem_zero
        (.cons (Bmem_mul (Bmem_neg (Bmem_mul hr03 hc)) hinv3)
        (.cons (Bmem_mul (Bmem_neg (Bmem_mul hr0 (Bmem_sub Bmem_one hr02))) hinv3) .nil))))) hy)
    exact Bmem_rw h (by simp [evalUniReal]; ring)

lemma Bmem_mcCormickSpec {bp : BoxParams} {r β v : ℝ} (hbp : bp.Sound r β v) (idx : ℕ) :
    Bmem (mcCormickSpec bp idx).1 (mcCormickReal bp idx).1 ∧
    Bmem (mcCormickSpec bp idx).2.1 (mcCormickReal bp idx).2.1 ∧
    Bmem (mcCormickSpec bp idx).2.2 (mcCormickReal bp idx).2.2 := by
  unfold mcCormickSpec mcCormickReal
  rcases idx with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _
  all_goals first
    | exact ⟨hbp.bLoB_ok, hbp.vLoB_ok, Bmem_one⟩
    | exact ⟨hbp.bHiB_ok, hbp.vHiB_ok, Bmem_one⟩
    | exact ⟨hbp.bLoB_ok, hbp.vHiB_ok, Bmem_negOne⟩
    | exact ⟨hbp.bHiB_ok, hbp.vLoB_ok, Bmem_negOne⟩

lemma Bmem_coupledDY2Spec {bp : BoxParams} {r β v : ℝ} (hbp : bp.Sound r β v) (idx : ℕ) :
    Bmem (coupledDY2Spec bp idx).1 (coupledDY2Real bp idx).1 ∧
    Bmem (coupledDY2Spec bp idx).2.1 (coupledDY2Real bp idx).2.1 ∧
    Bmem (coupledDY2Spec bp idx).2.2 (coupledDY2Real bp idx).2.2 := by
  by_cases h33 : idx ≤ 33
  · interval_cases idx <;> unfold coupledDY2Spec coupledDY2Real
    all_goals first
      | exact ⟨Bmem_half, hbp.bLoB_ok, hbp.vLoB_ok⟩
      | exact ⟨Bmem_half, hbp.bHiB_ok, hbp.vHiB_ok⟩
      | exact ⟨Bmem_one, hbp.bLoB_ok, hbp.vLoB_ok⟩
      | exact ⟨Bmem_one, hbp.bHiB_ok, hbp.vHiB_ok⟩
      | exact ⟨Bmem_two, hbp.bLoB_ok, hbp.vLoB_ok⟩
      | exact ⟨Bmem_two, hbp.bHiB_ok, hbp.vHiB_ok⟩
      | exact ⟨Bmem_negOne, hbp.bLoB_ok, hbp.vHiB_ok⟩
      | exact ⟨Bmem_negOne, hbp.bHiB_ok, hbp.vLoB_ok⟩
  · obtain ⟨k, rfl⟩ : ∃ k, idx = k + 34 := ⟨idx - 34, by omega⟩
    unfold coupledDY2Spec coupledDY2Real
    exact ⟨Bmem_negOne, hbp.bHiB_ok, hbp.vLoB_ok⟩

lemma Bmem_coupledCY3Z (idx : ℕ) : Bmem (coupledCY3Z idx) (coupledCY3Real idx) := by
  by_cases h37 : idx ≤ 37
  · interval_cases idx <;> unfold coupledCY3Z coupledCY3Real
    all_goals first
      | exact Bmem_rat_const 1 8 (1 / 8) (by norm_num)
      | exact Bmem_rat_const 1 4 (1 / 4) (by norm_num)
      | exact Bmem_half
      | exact Bmem_one
  · obtain ⟨k, rfl⟩ : ∃ k, idx = k + 38 := ⟨idx - 38, by omega⟩
    unfold coupledCY3Z coupledCY3Real; exact Bmem_one

lemma Bmem_chaosZ3Z5 (idx : ℕ) :
    Bmem (chaosZ3Z5 idx).1 (chaosZ3Z5Real idx).1 ∧ Bmem (chaosZ3Z5 idx).2 (chaosZ3Z5Real idx).2 := by
  unfold chaosZ3Z5 chaosZ3Z5Real
  have hd : Nat.div (Nat.sub idx 58) 3 = (idx - 58) / 3 := rfl
  have hm : Nat.mod (Nat.sub idx 58) 3 = (idx - 58) % 3 := rfl
  constructor
  · dsimp only; rw [hd]
    rcases (idx - 58) / 3 with _ | _ | _
    · exact Bmem_rat_const 1 8 (1 / 8) (by norm_num)
    · exact Bmem_rat_const 1 4 (1 / 4) (by norm_num)
    · exact Bmem_half
  · dsimp only; rw [hm]
    rcases (idx - 58) % 3 with _ | _ | _
    · exact Bmem_rat_const (-1) 32 (-1 / 32) (by norm_num)
    · exact Bmem_rat_const (-1) 16 (-1 / 16) (by norm_num)
    · exact Bmem_rat_const (-1) 8 (-1 / 8) (by norm_num)

/-! ## 2. Ball96 Soundness of `evalRowRhsAt` (Split by Index Block) -/

private lemma evalRowRhsAt_Bmem_0_16 {bp : BoxParams} {r β v r' : ℝ} {idx : ℕ} {rB : B}
    (hbp : bp.Sound r β v) (hallow : isRowAllowed bp idx = true) (hrB : Bmem rB r') (h16 : idx ≤ 16) :
    Bmem (evalRowRhsAt bp idx rB) (rowRhsReal bp idx r') := by
  have hbSum := Bmem_add hbp.bLoB_ok hbp.bHiB_ok
  have hbm := Bmem_scalePow2_half hbSum
  interval_cases idx <;> unfold evalRowRhsAt rowRhsReal <;>
    rw [hallow, bnot, bsel_true, if_neg (by decide)]
  · simp only [Nat.beq_refl, ↓reduceIte]; exact hbp.bHiB_ok
  · simp only [Nat.beq_refl, Nat.one_ne_zero, ↓reduceIte, Bool.false_eq_true, show Nat.beq 1 0 = false by rfl]
    exact Bmem_neg hbp.bLoB_ok
  · simp only [Nat.beq_refl, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte, Bool.false_eq_true,
      show Nat.beq 2 0 = false by rfl, show Nat.beq 2 1 = false by rfl]
    exact hbp.vHiB_ok
  · simp only [Nat.beq_refl, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte, Bool.false_eq_true,
      show Nat.beq 3 0 = false by rfl, show Nat.beq 3 1 = false by rfl, show Nat.beq 3 2 = false by rfl]
    exact Bmem_neg hbp.vLoB_ok
  · simp only [Nat.beq_refl, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte, Bool.false_eq_true,
      show Nat.beq 4 0 = false by rfl, show Nat.beq 4 1 = false by rfl, show Nat.beq 4 2 = false by rfl,
      show Nat.beq 4 3 = false by rfl]
    exact Bmem_one
  · simp only [Nat.beq_refl, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte, Bool.false_eq_true,
      show Nat.beq 5 0 = false by rfl, show Nat.beq 5 1 = false by rfl, show Nat.beq 5 2 = false by rfl,
      show Nat.beq 5 3 = false by rfl, show Nat.beq 5 4 = false by rfl]
    exact Bmem_add (Bmem_rat_const 29 32 (29 / 32) (by norm_num)) (Bmem_sq hbm)
  · simp only [Nat.beq_refl, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte, Bool.false_eq_true,
      show Nat.beq 6 0 = false by rfl, show Nat.beq 6 1 = false by rfl, show Nat.beq 6 2 = false by rfl,
      show Nat.beq 6 3 = false by rfl, show Nat.beq 6 4 = false by rfl, show Nat.beq 6 5 = false by rfl]
    exact Bmem_sub (Bmem_rat_const (-2) 5 (-(2 / 5 : ℝ)) (by norm_num)) (Bmem_mul hbp.bLoB_ok hbp.bHiB_ok)
  · simp only [OfNat.ofNat_ne_zero, Nat.reduceEqDiff, Nat.reduceLeDiff, ↓reduceIte, Bool.false_eq_true,
      show Nat.beq 7 0 = false by rfl, show Nat.beq 7 1 = false by rfl, show Nat.beq 7 2 = false by rfl,
      show Nat.beq 7 3 = false by rfl, show Nat.beq 7 4 = false by rfl, show Nat.beq 7 5 = false by rfl,
      show Nat.beq 7 6 = false by rfl, show Nat.ble 7 10 = true by rfl]
    have hm := Bmem_mcCormickSpec hbp 7
    exact Bmem_mul hm.2.2 (Bmem_mul (Bmem_sub Bmem_one (Bmem_sq hrB)) (Bmem_mul hm.1 hm.2.1))
  · simp only [OfNat.ofNat_ne_zero, Nat.reduceEqDiff, Nat.reduceLeDiff, ↓reduceIte, Bool.false_eq_true,
      show Nat.beq 8 0 = false by rfl, show Nat.beq 8 1 = false by rfl, show Nat.beq 8 2 = false by rfl,
      show Nat.beq 8 3 = false by rfl, show Nat.beq 8 4 = false by rfl, show Nat.beq 8 5 = false by rfl,
      show Nat.beq 8 6 = false by rfl, show Nat.ble 8 10 = true by rfl]
    have hm := Bmem_mcCormickSpec hbp 8
    exact Bmem_mul hm.2.2 (Bmem_mul (Bmem_sub Bmem_one (Bmem_sq hrB)) (Bmem_mul hm.1 hm.2.1))
  · simp only [OfNat.ofNat_ne_zero, Nat.reduceEqDiff, Nat.reduceLeDiff, ↓reduceIte, Bool.false_eq_true,
      show Nat.beq 9 0 = false by rfl, show Nat.beq 9 1 = false by rfl, show Nat.beq 9 2 = false by rfl,
      show Nat.beq 9 3 = false by rfl, show Nat.beq 9 4 = false by rfl, show Nat.beq 9 5 = false by rfl,
      show Nat.beq 9 6 = false by rfl, show Nat.ble 9 10 = true by rfl]
    have hm := Bmem_mcCormickSpec hbp 9
    exact Bmem_mul hm.2.2 (Bmem_mul (Bmem_sub Bmem_one (Bmem_sq hrB)) (Bmem_mul hm.1 hm.2.1))
  · simp only [OfNat.ofNat_ne_zero, Nat.reduceEqDiff, Nat.reduceLeDiff, ↓reduceIte, Bool.false_eq_true,
      show Nat.beq 10 0 = false by rfl, show Nat.beq 10 1 = false by rfl, show Nat.beq 10 2 = false by rfl,
      show Nat.beq 10 3 = false by rfl, show Nat.beq 10 4 = false by rfl, show Nat.beq 10 5 = false by rfl,
      show Nat.beq 10 6 = false by rfl, show Nat.ble 10 10 = true by rfl]
    have hm := Bmem_mcCormickSpec hbp 10
    exact Bmem_mul hm.2.2 (Bmem_mul (Bmem_sub Bmem_one (Bmem_sq hrB)) (Bmem_mul hm.1 hm.2.1))
  · simp only [OfNat.ofNat_ne_zero, Nat.reduceEqDiff, Nat.reduceLeDiff, Nat.beq_refl, ↓reduceIte, Bool.false_eq_true,
      show Nat.beq 11 0 = false by rfl, show Nat.beq 11 1 = false by rfl, show Nat.beq 11 2 = false by rfl,
      show Nat.beq 11 3 = false by rfl, show Nat.beq 11 4 = false by rfl, show Nat.beq 11 5 = false by rfl,
      show Nat.beq 11 6 = false by rfl, show Nat.ble 11 10 = false by rfl]
    exact Bmem_powNat hrB 4
  · simp only [OfNat.ofNat_ne_zero, Nat.reduceEqDiff, Nat.reduceLeDiff, ↓reduceIte, Bool.false_eq_true,
      show Nat.beq 12 0 = false by rfl, show Nat.beq 12 1 = false by rfl, show Nat.beq 12 2 = false by rfl,
      show Nat.beq 12 3 = false by rfl, show Nat.beq 12 4 = false by rfl, show Nat.beq 12 5 = false by rfl,
      show Nat.beq 12 6 = false by rfl, show Nat.ble 12 10 = false by rfl, show Nat.beq 12 11 = false by rfl,
      show Nat.ble 12 15 = true by rfl]
    exact Bmem_zero
  · simp only [OfNat.ofNat_ne_zero, Nat.reduceEqDiff, Nat.reduceLeDiff, ↓reduceIte, Bool.false_eq_true,
      show Nat.beq 13 0 = false by rfl, show Nat.beq 13 1 = false by rfl, show Nat.beq 13 2 = false by rfl,
      show Nat.beq 13 3 = false by rfl, show Nat.beq 13 4 = false by rfl, show Nat.beq 13 5 = false by rfl,
      show Nat.beq 13 6 = false by rfl, show Nat.ble 13 10 = false by rfl, show Nat.beq 13 11 = false by rfl,
      show Nat.ble 13 15 = true by rfl]
    exact Bmem_zero
  · simp only [OfNat.ofNat_ne_zero, Nat.reduceEqDiff, Nat.reduceLeDiff, ↓reduceIte, Bool.false_eq_true,
      show Nat.beq 14 0 = false by rfl, show Nat.beq 14 1 = false by rfl, show Nat.beq 14 2 = false by rfl,
      show Nat.beq 14 3 = false by rfl, show Nat.beq 14 4 = false by rfl, show Nat.beq 14 5 = false by rfl,
      show Nat.beq 14 6 = false by rfl, show Nat.ble 14 10 = false by rfl, show Nat.beq 14 11 = false by rfl,
      show Nat.ble 14 15 = true by rfl]
    exact Bmem_zero
  · simp only [OfNat.ofNat_ne_zero, Nat.reduceEqDiff, Nat.reduceLeDiff, ↓reduceIte, Bool.false_eq_true,
      show Nat.beq 15 0 = false by rfl, show Nat.beq 15 1 = false by rfl, show Nat.beq 15 2 = false by rfl,
      show Nat.beq 15 3 = false by rfl, show Nat.beq 15 4 = false by rfl, show Nat.beq 15 5 = false by rfl,
      show Nat.beq 15 6 = false by rfl, show Nat.ble 15 10 = false by rfl, show Nat.beq 15 11 = false by rfl,
      show Nat.ble 15 15 = true by rfl]
    exact Bmem_zero
  · simp only [OfNat.ofNat_ne_zero, Nat.reduceEqDiff, Nat.reduceLeDiff, Nat.beq_refl, ↓reduceIte, Bool.false_eq_true,
      show Nat.beq 16 0 = false by rfl, show Nat.beq 16 1 = false by rfl, show Nat.beq 16 2 = false by rfl,
      show Nat.beq 16 3 = false by rfl, show Nat.beq 16 4 = false by rfl, show Nat.beq 16 5 = false by rfl,
      show Nat.beq 16 6 = false by rfl, show Nat.ble 16 10 = false by rfl, show Nat.beq 16 11 = false by rfl,
      show Nat.ble 16 15 = false by rfl]
    exact Bmem_powNat hrB 4

private lemma evalRowRhsAt_Bmem_17_37 {bp : BoxParams} {r β v r' : ℝ} {idx : ℕ} {rB : B}
    (hbp : bp.Sound r β v) (hallow : isRowAllowed bp idx = true)
    (h17 : 17 ≤ idx) (h37 : idx ≤ 37) :
    Bmem (evalRowRhsAt bp idx rB) (rowRhsReal bp idx r') := by
  have hvm := Bmem_scalePow2_half (Bmem_add hbp.vLoB_ok hbp.vHiB_ok)
  have hne : ∀ m, m ≤ 16 → ¬(idx = m) := fun m hm => by omega
  have hle : ∀ m, m ≤ 16 → ¬(idx ≤ m) := fun m hm => by omega
  have hneq : ∀ m, m ≤ 16 → Nat.beq idx m = false := fun m hm => nat_beq_false (by omega)
  have hble : ∀ m, m ≤ 16 → Nat.ble idx m = false := fun m hm => nat_ble_false (by omega)
  unfold evalRowRhsAt rowRhsReal
  rw [hallow, bnot, bsel_true, if_neg (by decide)]
  simp only [hne 0 (by omega), hneq 0 (by omega), hne 1 (by omega), hneq 1 (by omega),
    hne 2 (by omega), hneq 2 (by omega), hne 3 (by omega), hneq 3 (by omega),
    hne 4 (by omega), hneq 4 (by omega), hne 5 (by omega), hneq 5 (by omega),
    hne 6 (by omega), hneq 6 (by omega), hle 10 (by omega), hble 10 (by omega),
    hne 11 (by omega), hneq 11 (by omega), hle 15 (by omega), hble 15 (by omega),
    hne 16 (by omega), hneq 16 (by omega), ↓reduceIte, Bool.false_eq_true]
  by_cases h21 : idx ≤ 21
  · simp only [h21, Nat.ble_eq.mpr h21, ↓reduceIte]; exact (secPowB_sound hbp (idx - 15)).2
  have h21b := nat_ble_false h21
  by_cases h22 : idx = 22
  · subst h22; simp only [h21, h21b, Nat.beq_refl, ↓reduceIte, Bool.false_eq_true]
    exact Bmem_mul Bmem_three (Bmem_sq hvm)
  have h22b := nat_beq_false h22
  by_cases h23 : idx = 23
  · subst h23; simp only [h21, h21b, h22, h22b, Nat.beq_refl, ↓reduceIte, Bool.false_eq_true]
    exact Bmem_sq hvm
  have h23b := nat_beq_false h23
  by_cases h24 : idx = 24
  · subst h24; simp only [h21, h21b, h22, h22b, h23, h23b, Nat.beq_refl, ↓reduceIte, Bool.false_eq_true]
    exact Bmem_scalePow2_two (secPowB_sound hbp 3).2
  have h24b := nat_beq_false h24
  by_cases h25 : idx = 25
  · subst h25; simp only [h21, h21b, h22, h22b, h23, h23b, h24, h24b, Nat.beq_refl, ↓reduceIte, Bool.false_eq_true]
    have hm1 := Bmem_mul Bmem_four (Bmem_powNat hvm 3)
    have hm2 := Bmem_mul (Bmem_mul (Bmem_rat_const 8 5 (8 / 5) (by norm_num)) (Bmem_sq hbp.bHiB_ok)) (secPowB_sound hbp 2).2
    exact Bmem_add hm1 hm2
  have h25b := nat_beq_false h25
  simp only [h21, h21b, h22, h22b, h23, h23b, h24, h24b, h25, h25b, h37, Nat.ble_eq.mpr h37, ↓reduceIte, Bool.false_eq_true]
  exact Bmem_zero

private lemma evalRowRhsAt_Bmem_40_66 {bp : BoxParams} {r β v r' : ℝ} {idx : ℕ} {rB : B}
    (hbp : bp.Sound r β v) (hallow : isRowAllowed bp idx = true) (hrB : Bmem rB r')
    (h40 : 40 ≤ idx) (h66 : idx ≤ 66) :
    Bmem (evalRowRhsAt bp idx rB) (rowRhsReal bp idx r') := by
  have hvm := Bmem_scalePow2_half (Bmem_add hbp.vLoB_ok hbp.vHiB_ok)
  have hne : ∀ m, m < 40 → ¬(idx = m) := fun m hm => by omega
  have hle : ∀ m, m < 40 → ¬(idx ≤ m) := fun m hm => by omega
  have hneq : ∀ m, m < 40 → Nat.beq idx m = false := fun m hm => nat_beq_false (by omega)
  have hble : ∀ m, m < 40 → Nat.ble idx m = false := fun m hm => nat_ble_false (by omega)
  have hlt40 : ¬(idx < 40) := by omega
  unfold evalRowRhsAt rowRhsReal
  rw [hallow, bnot, bsel_true, if_neg (by decide)]
  simp only [hne 0 (by omega), hneq 0 (by omega), hne 1 (by omega), hneq 1 (by omega),
    hne 2 (by omega), hneq 2 (by omega), hne 3 (by omega), hneq 3 (by omega),
    hne 4 (by omega), hneq 4 (by omega), hne 5 (by omega), hneq 5 (by omega),
    hne 6 (by omega), hneq 6 (by omega), hle 10 (by omega), hble 10 (by omega),
    hne 11 (by omega), hneq 11 (by omega), hle 15 (by omega), hble 15 (by omega),
    hne 16 (by omega), hneq 16 (by omega), hle 21 (by omega), hble 21 (by omega),
    hne 22 (by omega), hneq 22 (by omega), hne 23 (by omega), hneq 23 (by omega),
    hne 24 (by omega), hneq 24 (by omega), hne 25 (by omega), hneq 25 (by omega),
    hle 37 (by omega), hble 37 (by omega), hlt40, ↓reduceIte, Bool.false_eq_true]
  by_cases h49 : idx ≤ 49
  · simp only [h49, Nat.ble_eq.mpr h49, ↓reduceIte]
    have hk1 : 1 ≤ hc40K ((idx - 40) / 2) := by
      have : (idx - 40) / 2 ≤ 4 := by omega
      interval_cases ((idx - 40) / 2) <;> simp [hc40K]
    have he := Bmem_hcExpB hbp hk1
    by_cases hev : (idx - 40) % 2 = 0
    · have hevb : Nat.beq (Nat.mod (Nat.sub idx 40) 2) 0 = true := Nat.beq_eq.mpr hev
      rw [if_pos hevb, if_pos hev]
      exact (secLinB_sound hbp (Bmem_rpow01Ball (Bmem_scalePow2_half (Bmem_sub Bmem_one hbp.bLoB_ok)) he)
        (Bmem_rpow01Ball (Bmem_scalePow2_half (Bmem_sub Bmem_one hbp.bHiB_ok)) he)).2
    · have hevb : Nat.beq (Nat.mod (Nat.sub idx 40) 2) 0 = false := nat_beq_false hev
      rw [if_neg (by rw [hevb]; decide), if_neg hev]
      exact (secLinB_sound hbp (Bmem_rpow01Ball hbp.bLoB_ok he) (Bmem_rpow01Ball hbp.bHiB_ok he)).2
  have h49b := nat_ble_false h49
  by_cases h50 : idx = 50
  · subst h50; simp only [h49, h49b, Nat.beq_refl, ↓reduceIte, Bool.false_eq_true]
    have h := Bmem_mul (Bmem_mul (Bmem_powNat hrB 3) (Bmem_sub Bmem_one (Bmem_sq hrB)))
      (Bmem_add (secPowB_sound hbp 3).2 (Bmem_div (Bmem_eaB hbp) (Bmem_int_const 15 15 (by norm_num))))
    rw [show r' ^ 3 * (1 - r' ^ 2) * (secInt (ratReal bp.vLo) (ratReal bp.vHi) 3 + eaReal bp / 15) =
        r' ^ 3 * (1 - r' ^ 2) * (secInt (ratReal bp.vLo) (ratReal bp.vHi) 3 + 1 / 15 * eaReal bp) by ring] at h
    exact h
  have h50b := nat_beq_false h50
  by_cases h51 : idx = 51
  · subst h51; simp only [h49, h49b, h50, h50b, Nat.beq_refl, ↓reduceIte, Bool.false_eq_true]
    have h := Bmem_mul (Bmem_mul (Bmem_powNat hrB 3) (Bmem_sub Bmem_one (Bmem_sq hrB)))
      (Bmem_add (Bmem_scalePow2_two (Bmem_powNat hvm 3)) (Bmem_div (Bmem_eaB hbp) (Bmem_int_const 15 15 (by norm_num))))
    rw [show r' ^ 3 * (1 - r' ^ 2) * (2 * ((ratReal bp.vLo + ratReal bp.vHi) / 2) ^ 3 + eaReal bp / 15) =
        r' ^ 3 * (1 - r' ^ 2) * (2 * ((ratReal bp.vLo + ratReal bp.vHi) / 2) ^ 3 + 1 / 15 * eaReal bp) by ring] at h
    exact h
  have h51b := nat_beq_false h51
  by_cases h52 : idx = 52
  · subst h52; simp only [h49, h49b, h50, h50b, h51, h51b, Nat.beq_refl, ↓reduceIte, Bool.false_eq_true]
    have hr2 := Bmem_sq hrB
    have hk2 := Bmem_mul hr2 (Bmem_sub Bmem_one hr2)
    have hha := Bmem_mul (Bmem_sub Bmem_one hr2) (Bmem_add Bmem_one (Bmem_mul Bmem_three hr2))
    have h := Bmem_div (Bmem_add (Bmem_add (Bmem_mul (Bmem_mul Bmem_six hk2) (Bmem_mul hbp.bHiB_ok (secPowB_sound hbp 2).2))
      (Bmem_mul hk2 (Bmem_ebB hbp))) (Bmem_mul hha (Bmem_ebetaB hbp))) Bmem_three
    rw [show (6 * (r' ^ 2 * (1 - r' ^ 2)) * (ratReal bp.bHi * secInt (ratReal bp.vLo) (ratReal bp.vHi) 2) +
        r' ^ 2 * (1 - r' ^ 2) * ebReal bp + (1 - r' ^ 2) * (1 + 3 * r' ^ 2) * ebetaReal bp) / 3 =
        1 / 3 * (6 * (r' ^ 2 * (1 - r' ^ 2)) * ratReal bp.bHi * secInt (ratReal bp.vLo) (ratReal bp.vHi) 2 +
        r' ^ 2 * (1 - r' ^ 2) * ebReal bp + (1 - r' ^ 2) * (1 + 3 * r' ^ 2) * ebetaReal bp) by ring] at h
    exact h
  have h52b := nat_beq_false h52
  by_cases h53 : idx = 53
  · subst h53; simp only [h49, h49b, h50, h50b, h51, h51b, h52, h52b, Nat.beq_refl, ↓reduceIte, Bool.false_eq_true]
    have hr2 := Bmem_sq hrB
    have hk2 := Bmem_mul hr2 (Bmem_sub Bmem_one hr2)
    have hha := Bmem_mul (Bmem_sub Bmem_one hr2) (Bmem_add Bmem_one (Bmem_mul Bmem_three hr2))
    have h := Bmem_div (Bmem_add (Bmem_add (Bmem_mul (Bmem_mul Bmem_six hk2) (Bmem_mul hbp.bLoB_ok (Bmem_sq hvm)))
      (Bmem_mul hk2 (Bmem_ebB hbp))) (Bmem_mul hha (Bmem_ebetaB hbp))) Bmem_three
    rw [show (6 * (r' ^ 2 * (1 - r' ^ 2)) * (ratReal bp.bLo * ((ratReal bp.vLo + ratReal bp.vHi) / 2) ^ 2) +
        r' ^ 2 * (1 - r' ^ 2) * ebReal bp + (1 - r' ^ 2) * (1 + 3 * r' ^ 2) * ebetaReal bp) / 3 =
        1 / 3 * (6 * (r' ^ 2 * (1 - r' ^ 2)) * ratReal bp.bLo * ((ratReal bp.vLo + ratReal bp.vHi) / 2) ^ 2 +
        r' ^ 2 * (1 - r' ^ 2) * ebReal bp + (1 - r' ^ 2) * (1 + 3 * r' ^ 2) * ebetaReal bp) by ring] at h
    exact h
  have h53b := nat_beq_false h53
  by_cases h54 : idx = 54
  · subst h54; simp only [h49, h49b, h50, h50b, h51, h51b, h52, h52b, h53, h53b, Nat.beq_refl, ↓reduceIte, Bool.false_eq_true]
    have h := Bmem_add (Bmem_scalePow2_two (Bmem_powNat hvm 3))
      (Bmem_scalePow2_two (Bmem_mul (Bmem_sq hbp.bHiB_ok) (secPowB_sound hbp 2).2))
    rw [show 2 * ((ratReal bp.vLo + ratReal bp.vHi) / 2) ^ 3 +
        2 * (ratReal bp.bHi ^ 2 * secInt (ratReal bp.vLo) (ratReal bp.vHi) 2) =
        2 * ((ratReal bp.vLo + ratReal bp.vHi) / 2) ^ 3 +
        2 * ratReal bp.bHi ^ 2 * secInt (ratReal bp.vLo) (ratReal bp.vHi) 2 by ring] at h
    exact h
  have h54b := nat_beq_false h54
  by_cases h57 : idx ≤ 57
  · have h55 : idx = 55 ∨ idx = 56 ∨ idx = 57 := by omega
    rcases h55 with rfl | rfl | rfl
    · simp only [h49, h49b, h50, h50b, h51, h51b, h52, h52b, h53, h53b, h54, h54b, h57,
        Nat.ble_eq.mpr h57, ↓reduceIte, Bool.false_eq_true]
      have hjm1 : Bmem (B.ofInt (Int.ofNat (Nat.sub (Nat.sub 55 51) 1))) (((55 - 51 : ℕ) : ℝ) - 1) :=
        Bmem_int_const 3 _ (by norm_num)
      have hcj : Bmem (B.ofInt (Int.ofNat (chooseNat (Nat.sub 55 51) 2))) (((55 - 51).choose 2 : ℕ) : ℝ) :=
        Bmem_int_const 6 _ (by norm_num [Nat.choose])
      have hm1 := Bmem_mul hjm1 (Bmem_powNat hvm 4)
      have hm2 := Bmem_mul (Bmem_mul hcj (Bmem_sq hbp.bHiB_ok)) (secPowB_sound hbp 3).2
      exact Bmem_add hm1 hm2
    · simp only [h49, h49b, h50, h50b, h51, h51b, h52, h52b, h53, h53b, h54, h54b, h57,
        Nat.ble_eq.mpr h57, ↓reduceIte, Bool.false_eq_true]
      have hjm1 : Bmem (B.ofInt (Int.ofNat (Nat.sub (Nat.sub 56 51) 1))) (((56 - 51 : ℕ) : ℝ) - 1) :=
        Bmem_int_const 4 _ (by norm_num)
      have hcj : Bmem (B.ofInt (Int.ofNat (chooseNat (Nat.sub 56 51) 2))) (((56 - 51).choose 2 : ℕ) : ℝ) :=
        Bmem_int_const 10 _ (by norm_num [Nat.choose])
      have hm1 := Bmem_mul hjm1 (Bmem_powNat hvm 5)
      have hm2 := Bmem_mul (Bmem_mul hcj (Bmem_sq hbp.bHiB_ok)) (secPowB_sound hbp 4).2
      exact Bmem_add hm1 hm2
    · simp only [h49, h49b, h50, h50b, h51, h51b, h52, h52b, h53, h53b, h54, h54b, h57,
        Nat.ble_eq.mpr h57, ↓reduceIte, Bool.false_eq_true]
      have hjm1 : Bmem (B.ofInt (Int.ofNat (Nat.sub (Nat.sub 57 51) 1))) (((57 - 51 : ℕ) : ℝ) - 1) :=
        Bmem_int_const 5 _ (by norm_num)
      have hcj : Bmem (B.ofInt (Int.ofNat (chooseNat (Nat.sub 57 51) 2))) (((57 - 51).choose 2 : ℕ) : ℝ) :=
        Bmem_int_const 15 _ (by norm_num [Nat.choose])
      have hm1 := Bmem_mul hjm1 (Bmem_powNat hvm 6)
      have hm2 := Bmem_mul (Bmem_mul hcj (Bmem_sq hbp.bHiB_ok)) (secPowB_sound hbp 5).2
      exact Bmem_add hm1 hm2
  have h57b := nat_ble_false h57
  simp only [h49, h49b, h50, h50b, h51, h51b, h52, h52b, h53, h53b, h54, h54b, h57, h57b,
    h66, Nat.ble_eq.mpr h66, ↓reduceIte, Bool.false_eq_true]
  exact Bmem_zero

private lemma evalRowRhsAt_Bmem_76_96 {bp : BoxParams} {r β v r' : ℝ} {idx : ℕ} {rB : B}
    (hbp : bp.Sound r β v) (hallow : isRowAllowed bp idx = true)
    (h76 : 76 ≤ idx) (h96 : idx ≤ 96) :
    Bmem (evalRowRhsAt bp idx rB) (rowRhsReal bp idx r') := by
  have hbSum := Bmem_add hbp.bLoB_ok hbp.bHiB_ok
  have hbm := Bmem_scalePow2_half hbSum
  have hne : ∀ m, m < 76 → ¬(idx = m) := fun m hm => by omega
  have hle : ∀ m, m < 76 → ¬(idx ≤ m) := fun m hm => by omega
  have hlt : ∀ m, m ≤ 76 → ¬(idx < m) := fun m hm => by omega
  have hneq : ∀ m, m < 76 → Nat.beq idx m = false := fun m hm => nat_beq_false (by omega)
  have hble : ∀ m, m < 76 → Nat.ble idx m = false := fun m hm => nat_ble_false (by omega)
  unfold evalRowRhsAt rowRhsReal
  rw [hallow, bnot, bsel_true, if_neg (by decide)]
  simp only [hne 0 (by omega), hneq 0 (by omega), hne 1 (by omega), hneq 1 (by omega),
    hne 2 (by omega), hneq 2 (by omega), hne 3 (by omega), hneq 3 (by omega),
    hne 4 (by omega), hneq 4 (by omega), hne 5 (by omega), hneq 5 (by omega),
    hne 6 (by omega), hneq 6 (by omega), hle 10 (by omega), hble 10 (by omega),
    hne 11 (by omega), hneq 11 (by omega), hle 15 (by omega), hble 15 (by omega),
    hne 16 (by omega), hneq 16 (by omega), hle 21 (by omega), hble 21 (by omega),
    hne 22 (by omega), hneq 22 (by omega), hne 23 (by omega), hneq 23 (by omega),
    hne 24 (by omega), hneq 24 (by omega), hne 25 (by omega), hneq 25 (by omega),
    hle 37 (by omega), hble 37 (by omega), hlt 40 (by omega), hle 49 (by omega), hble 49 (by omega),
    hne 50 (by omega), hneq 50 (by omega), hne 51 (by omega), hneq 51 (by omega),
    hne 52 (by omega), hneq 52 (by omega), hne 53 (by omega), hneq 53 (by omega),
    hne 54 (by omega), hneq 54 (by omega), hle 57 (by omega), hble 57 (by omega),
    hle 66 (by omega), hble 66 (by omega), hlt 76 (by omega), h96, Nat.ble_eq.mpr h96, ↓reduceIte, Bool.false_eq_true]
  have hwMin := Bmem_rowWMinB hbp
  have hbHi2 := Bmem_sq hbp.bHiB_ok
  have hc0 := Bmem_khintchineC0B hbHi2 hwMin
  have h32 := Bmem_rat_const 3 2 (3 / 2) (by norm_num)
  have hPair : ∀ (sB capB : B) (s cap : ℝ), Bmem sB s → Bmem capB cap →
      Bmem (B.add (B.scalePow2 (B.powNat sB 3) (-1))
        (B.max (B.mul (B.sub (B.sub (B.mul (B.ofRat 3 2) sB) kappaB) capB) (B.mul bp.bLoB bp.bHiB))
               (B.mul (B.sub (B.sub (B.mul (B.ofRat 3 2) sB) kappaB) capB) (B.sq (B.scalePow2 (B.add bp.bLoB bp.bHiB) (-1))))))
        (s ^ 3 / 2 + max (((3 / 2 : ℝ) * s - kappa - cap) * (ratReal bp.bLo * ratReal bp.bHi))
          (((3 / 2 : ℝ) * s - kappa - cap) * ((ratReal bp.bLo + ratReal bp.bHi) / 2) ^ 2)) :=
    fun sB capB s cap hs hcap =>
      let hd := Bmem_sub (Bmem_sub (Bmem_mul h32 hs) Bmem_kappaB) hcap
      Bmem_add (Bmem_scalePow2_half (Bmem_powNat hs 3))
        (Bmem_max (Bmem_mul hd (Bmem_mul hbp.bLoB_ok hbp.bHiB_ok)) (Bmem_mul hd (Bmem_sq hbm)))
  by_cases h82 : idx ≤ 82
  · simp only [h82, Nat.ble_eq.mpr h82, ↓reduceIte]
    exact hPair _ _ _ _ (Bmem_tsB (idx - 76)) hc0
  have h82b := nat_ble_false h82
  by_cases h89 : idx ≤ 89
  · simp only [h82, h82b, h89, Nat.ble_eq.mpr h89, ↓reduceIte, Bool.false_eq_true]
    exact hPair _ _ _ _ (Bmem_tsB (idx - 83)) (Bmem_khintchineRefCapB hc0)
  have h89b := nat_ble_false h89
  simp only [h82, h82b, h89, h89b, ↓reduceIte, Bool.false_eq_true]
  exact hPair _ _ _ _ (Bmem_tsB (idx - 90)) (Bmem_khintchineSteinCapB hbHi2 hwMin hc0)

private lemma evalRowRhsAt_Bmem_99_114 {bp : BoxParams} {r β v r' : ℝ} {idx : ℕ} {rB : B}
    (hbp : bp.Sound r β v) (hallow : isRowAllowed bp idx = true)
    (h99 : 99 ≤ idx) (h114 : idx ≤ 114) :
    Bmem (evalRowRhsAt bp idx rB) (rowRhsReal bp idx r') := by
  have hne : ∀ m, m < 99 → ¬(idx = m) := fun m hm => by omega
  have hle : ∀ m, m < 99 → ¬(idx ≤ m) := fun m hm => by omega
  have hlt : ∀ m, m ≤ 99 → ¬(idx < m) := fun m hm => by omega
  have hneq : ∀ m, m < 99 → Nat.beq idx m = false := fun m hm => nat_beq_false (by omega)
  have hble : ∀ m, m < 99 → Nat.ble idx m = false := fun m hm => nat_ble_false (by omega)
  unfold evalRowRhsAt rowRhsReal
  rw [hallow, bnot, bsel_true, if_neg (by decide)]
  simp only [hne 0 (by omega), hneq 0 (by omega), hne 1 (by omega), hneq 1 (by omega),
    hne 2 (by omega), hneq 2 (by omega), hne 3 (by omega), hneq 3 (by omega),
    hne 4 (by omega), hneq 4 (by omega), hne 5 (by omega), hneq 5 (by omega),
    hne 6 (by omega), hneq 6 (by omega), hle 10 (by omega), hble 10 (by omega),
    hne 11 (by omega), hneq 11 (by omega), hle 15 (by omega), hble 15 (by omega),
    hne 16 (by omega), hneq 16 (by omega), hle 21 (by omega), hble 21 (by omega),
    hne 22 (by omega), hneq 22 (by omega), hne 23 (by omega), hneq 23 (by omega),
    hne 24 (by omega), hneq 24 (by omega), hne 25 (by omega), hneq 25 (by omega),
    hle 37 (by omega), hble 37 (by omega), hlt 40 (by omega), hle 49 (by omega), hble 49 (by omega),
    hne 50 (by omega), hneq 50 (by omega), hne 51 (by omega), hneq 51 (by omega),
    hne 52 (by omega), hneq 52 (by omega), hne 53 (by omega), hneq 53 (by omega),
    hne 54 (by omega), hneq 54 (by omega), hle 57 (by omega), hble 57 (by omega),
    hle 66 (by omega), hble 66 (by omega), hlt 76 (by omega), hle 96 (by omega), hble 96 (by omega),
    hlt 99 (by omega), ↓reduceIte, Bool.false_eq_true]
  by_cases h102 : idx ≤ 102
  · simp only [h102, Nat.ble_eq.mpr h102, ↓reduceIte]
    have he := Bmem_rhcExpB hbp
    interval_cases idx
    · simp only [Nat.beq_refl, ↓reduceIte]
      exact (secLinB_sound hbp (Bmem_neg (Bmem_rpow01Ball (Bmem_scalePow2_half (Bmem_sub Bmem_one hbp.bLoB_ok)) he))
        (Bmem_neg (Bmem_rpow01Ball (Bmem_scalePow2_half (Bmem_sub Bmem_one hbp.bHiB_ok)) he))).2
    · simp only [Nat.reduceEqDiff, Nat.beq_refl, ↓reduceIte, Bool.false_eq_true, show Nat.beq 100 99 = false by rfl]
      exact (secLinB_sound hbp (Bmem_neg (Bmem_rpow01Ball hbp.bLoB_ok he))
        (Bmem_neg (Bmem_rpow01Ball hbp.bHiB_ok he))).2
    · simp only [Nat.reduceEqDiff, Nat.beq_refl, ↓reduceIte, Bool.false_eq_true,
        show Nat.beq 101 99 = false by rfl, show Nat.beq 101 100 = false by rfl]
      exact (secLinB_sound hbp (Bmem_neg (Bmem_rpow01Ball (Bmem_sub Bmem_one hbp.bLoB_ok) he))
        (Bmem_neg (Bmem_rpow01Ball (Bmem_sub Bmem_one hbp.bHiB_ok) he))).2
    · simp only [Nat.reduceEqDiff, ↓reduceIte, Bool.false_eq_true,
        show Nat.beq 102 99 = false by rfl, show Nat.beq 102 100 = false by rfl, show Nat.beq 102 101 = false by rfl]
      exact (secLinB_sound hbp (Bmem_neg (Bmem_rpow01Ball (Bmem_scalePow2_half (Bmem_add Bmem_one hbp.bLoB_ok)) he))
        (Bmem_neg (Bmem_rpow01Ball (Bmem_scalePow2_half (Bmem_add Bmem_one hbp.bHiB_ok)) he))).2
  have h102b := nat_ble_false h102
  by_cases h106 : idx ≤ 106
  · simp only [h102, h102b, h106, Nat.ble_eq.mpr h106, ↓reduceIte, Bool.false_eq_true]
    have hk1 : 1 ≤ hcCompK (idx - 103) := by
      have : idx - 103 ≤ 3 := by omega
      interval_cases (idx - 103) <;> simp [hcCompK]
    have he := Bmem_hcExpB hbp hk1
    exact (secLinB_sound hbp (Bmem_rpow01Ball (Bmem_sub Bmem_one hbp.bLoB_ok) he)
      (Bmem_rpow01Ball (Bmem_sub Bmem_one hbp.bHiB_ok) he)).2
  have h106b := nat_ble_false h106
  by_cases h110 : idx ≤ 110
  · simp only [h102, h102b, h106, h106b, h110, Nat.ble_eq.mpr h110, ↓reduceIte, Bool.false_eq_true]
    have hk1 : 1 ≤ hcCompK (idx - 107) := by
      have : idx - 107 ≤ 3 := by omega
      interval_cases (idx - 107) <;> simp [hcCompK]
    have he := Bmem_hcExpB hbp hk1
    exact (secLinB_sound hbp (Bmem_rpow01Ball (Bmem_scalePow2_half (Bmem_add Bmem_one hbp.bLoB_ok)) he)
      (Bmem_rpow01Ball (Bmem_scalePow2_half (Bmem_add Bmem_one hbp.bHiB_ok)) he)).2
  have h110b := nat_ble_false h110
  simp only [h102, h102b, h106, h106b, h110, h110b, h114, ↓reduceIte, Bool.false_eq_true]
  have hk1 : 1 ≤ hcFullK (idx - 111) := by
    have : idx - 111 ≤ 3 := by omega
    interval_cases (idx - 111) <;> simp [hcFullK]
  exact Bmem_rpow01Ball Bmem_half (Bmem_hcExpB hbp hk1)

/-- **Ball96 Soundness of `evalRowRhsAt`** for every active allowed row `idx ∈ 0..114`! -/
theorem evalRowRhsAt_Bmem {bp : BoxParams} {r β v r' : ℝ} {idx : ℕ} {rB : B}
    (hbp : bp.Sound r β v) (hallow : isRowAllowed bp idx = true) (hrB : Bmem rB r') :
    Bmem (evalRowRhsAt bp idx rB) (rowRhsReal bp idx r') := by
  obtain ⟨hle114, ⟨hn38, hn39, hn6775, hn97, hn98⟩, _, _⟩ := isRowAllowed_spec hallow
  by_cases h16 : idx ≤ 16
  · exact evalRowRhsAt_Bmem_0_16 hbp hallow hrB h16
  by_cases h37 : idx ≤ 37
  · exact evalRowRhsAt_Bmem_17_37 hbp hallow (by omega) h37
  by_cases h66 : idx ≤ 66
  · exact evalRowRhsAt_Bmem_40_66 hbp hallow hrB (by omega) h66
  by_cases h96 : idx ≤ 96
  · exact evalRowRhsAt_Bmem_76_96 hbp hallow (by omega) h96
  · exact evalRowRhsAt_Bmem_99_114 hbp hallow (by omega) hle114

lemma evalRowRhs_Bmem {bp : BoxParams} {r β v : ℝ} {idx : ℕ}
    (hbp : bp.Sound r β v) (hallow : isRowAllowed bp idx = true) :
    Bmem (evalRowRhs bp idx) (rowRhsReal bp idx r) :=
  evalRowRhsAt_Bmem hbp hallow hbp.rIvB_mem

lemma evalRowRhsAnchor_Bmem {bp : BoxParams} {r β v : ℝ} {idx : ℕ}
    (hbp : bp.Sound r β v) (hallow : isRowAllowed bp idx = true) :
    Bmem (evalRowRhsAnchor bp idx) (rowRhsReal bp idx (ratReal bp.r0)) :=
  evalRowRhsAt_Bmem hbp hallow hbp.r0B_ok

/-- If `evalRowRhsAt bp idx rB` is `.ok = true` for `idx ∈ [76, 96]`, then `B_hi² < rowWMinReal bp`. -/
lemma evalRowRhsAt_dom76 {bp : BoxParams} {r β v : ℝ} {idx : ℕ} {rB : B}
    (hbp : bp.Sound r β v) (h76 : 76 ≤ idx) (h96 : idx ≤ 96)
    (hok : (evalRowRhsAt bp idx rB).ok = true) :
    ratReal bp.bHi ^ 2 < rowWMinReal bp := by
  have hallow : isRowAllowed bp idx = true := by
    cases ha : isRowAllowed bp idx
    · have hbad : evalRowRhsAt bp idx rB = ⟨0, 0, false⟩ := by
        unfold evalRowRhsAt; rw [ha, bnot, bsel_false, if_pos rfl]
      rw [hbad] at hok; cases hok
    · rfl
  have hbranch : ∀ (wMin bHi2 c0 : B),
      wMin = rowWMinB bp → bHi2 = B.sq bp.bHiB → c0 = khintchineC0B bHi2 wMin →
      evalRowRhsAt bp idx rB =
        (let (s, cap) :=
           if Nat.ble idx 82 then (tsB (Nat.sub idx 76), c0)
           else if Nat.ble idx 89 then (tsB (Nat.sub idx 83), khintchineRefCapB c0)
           else (tsB (Nat.sub idx 90), khintchineSteinCapB bHi2 wMin c0)
         let aB := B.sub (B.mul (B.ofRat 3 2) s) kappaB
         let dB := B.sub aB cap
         let bProd := B.mul bp.bLoB bp.bHiB
         let bm2 := B.sq (B.scalePow2 (B.add bp.bLoB bp.bHiB) (-1))
         B.add (B.scalePow2 (B.powNat s 3) (-1)) (B.max (B.mul dB bProd) (B.mul dB bm2))) := by
    intro wMin bHi2 c0 hw hb hc
    subst hw hb hc
    unfold evalRowRhsAt
    rw [hallow, bnot, bsel_true, if_neg (by decide)]
    have h96b : Nat.ble idx 96 = true := Nat.ble_eq.mpr h96
    have hn : ∀ m, m < 76 → Nat.beq idx m = false := fun m hm => nat_beq_false (by omega)
    have hnb : ∀ m, m < 76 → Nat.ble idx m = false := fun m hm => nat_ble_false (by omega)
    simp only [hn 0 (by omega), hn 1 (by omega), hn 2 (by omega), hn 3 (by omega),
      hn 4 (by omega), hn 5 (by omega), hn 6 (by omega), hnb 10 (by omega),
      hn 11 (by omega), hnb 15 (by omega), hn 16 (by omega), hnb 21 (by omega),
      hn 22 (by omega), hn 23 (by omega), hn 24 (by omega), hn 25 (by omega),
      hnb 37 (by omega), hnb 49 (by omega), hn 50 (by omega), hn 51 (by omega),
      hn 52 (by omega), hn 53 (by omega), hn 54 (by omega), hnb 57 (by omega),
      hnb 66 (by omega), h96b, Bool.false_eq_true, ↓reduceIte]
  have hd_ok : ∀ (s cap : B),
      (B.add (B.scalePow2 (B.powNat s 3) (-1))
        (B.max (B.mul (B.sub (B.sub (B.mul (B.ofRat 3 2) s) kappaB) cap) (B.mul bp.bLoB bp.bHiB))
               (B.mul (B.sub (B.sub (B.mul (B.ofRat 3 2) s) kappaB) cap)
                      (B.sq (B.scalePow2 (B.add bp.bLoB bp.bHiB) (-1)))))).ok = true →
      cap.ok = true := fun s cap hk =>
    ((sub_ok_iff _ _).mp ((mul_ok_iff _ _).mp ((max_ok_iff _ _).mp ((add_ok_iff _ _).mp hk).2).1).1).2
  have hstep : ∀ (wMin bHi2 c0 : B),
      wMin = rowWMinB bp → bHi2 = B.sq bp.bHiB → c0 = khintchineC0B bHi2 wMin → c0.ok = true := by
    intro wMin bHi2 c0 hw hb hc
    rw [hbranch wMin bHi2 c0 hw hb hc] at hok
    by_cases h82 : Nat.ble idx 82 = true
    · rw [if_pos h82] at hok; exact hd_ok _ _ hok
    · rw [if_neg h82] at hok
      by_cases h89 : Nat.ble idx 89 = true
      · rw [if_pos h89] at hok; exact khintchineRefCapB_c0_ok (hd_ok _ _ hok)
      · rw [if_neg h89] at hok; exact khintchineSteinCapB_c0_ok (hd_ok _ _ hok)
  exact khintchineC0B_dom_of_ok (Bmem_sq hbp.bHiB_ok) (Bmem_rowWMinB hbp) (hstep _ _ _ rfl rfl rfl)

/-- Direct expectation-vs-Ball96 RHS soundness for any allowed active row `0..114`! -/
theorem E_rowPolyReal_le_evalRowRhs {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : SectionLaw ι) {bp : BoxParams} {r : ℝ} {idx : ℕ}
    (hbp : bp.Sound r S.β S.v) (hallow : isRowAllowed bp idx = true)
    (hok : (evalRowRhs bp idx).ok = true) :
    E (fun z => rowPolyReal bp idx r (S.c z) (S.d z) (S.a r z) (S.b r z) (S.Y z)) ≤
      (evalRowRhs bp idx).ubOf :=
  (E_rowPolyReal_le S hbp hallow (fun h76 h96 => evalRowRhsAt_dom76 hbp h76 h96 hok)).trans
    (Bmem_le_ubOf (evalRowRhs_Bmem hbp hallow) hok)

/-! ## 3. Ball96 Soundness of `evalRowPoly` (Split by Index Block) -/

private lemma evalRowPoly_sound_0_16 {bp : BoxParams} {r β v a b y : ℝ} {idx : ℕ} (st : SrcState)
    {aB bB yB : B} (hbp : bp.Sound r β v) (hallow : isRowAllowed bp idx = true) (h16 : idx ≤ 16)
    (ha : Bmem aB a) (hb : Bmem bB b) (hy : Bmem yB y) :
    Bmem ((evalRowPoly bp idx st).evalB aB bB yB)
      (rowPolyReal bp idx (ratReal bp.r0) st.cReal st.dReal a b y) := by
  have hc := st.Bmem_cB; have hd := st.Bmem_dB; have hr0 := hbp.r0B_ok
  have hbSum := Bmem_add hbp.bLoB_ok hbp.bHiB_ok
  have hbm := Bmem_scalePow2_half hbSum
  have hcb : Bmem (B.sub (B.mul (B.add bp.bLoB bp.bHiB) st.dB) (B.mul bp.bLoB bp.bHiB))
      (CB (ratReal bp.bLo) (ratReal bp.bHi) st.dReal) :=
    Bmem_sub (Bmem_mul hbSum hd) (Bmem_mul hbp.bLoB_ok hbp.bHiB_ok)
  have hMcC : ∀ k, 7 ≤ k → k ≤ 10 →
      Bmem (SepRowPoly.evalB
        ⟨[], [], [B.zero, B.zero, B.neg (mcCormickSpec bp k).2.2],
         [B.mul (mcCormickSpec bp k).2.2 (B.mul (B.sub B.one (B.sq bp.r0B)) (B.mul (mcCormickSpec bp k).2.1 st.dB)),
          B.zero,
          B.mul (mcCormickSpec bp k).2.2 (B.add (B.mul (B.sq bp.r0B) st.dB) (B.mul (B.sub B.one (B.sq bp.r0B)) (mcCormickSpec bp k).1))],
         B.zero, B.zero, B.zero, B.zero⟩ aB bB yB)
        (let (B0, V0, sig) := mcCormickReal bp k
         sig * (-(b - ratReal bp.r0 ^ 2 * st.dReal) * y ^ 2 + (1 - ratReal bp.r0 ^ 2) * (B0 * y ^ 2 + V0 * st.dReal))) := by
    intro k _ _
    have hm := Bmem_mcCormickSpec hbp k
    have hr02 := Bmem_sq hr0; have hom := Bmem_sub Bmem_one hr02
    have h := Bmem_evalB_mk ha hb Bmem_evalBiB_nil Bmem_evalUniB_nil
      (Bmem_evalUniB (.cons Bmem_zero (.cons Bmem_zero (.cons (Bmem_neg hm.2.2) .nil))) hy)
      (Bmem_evalUniB (.cons (Bmem_mul hm.2.2 (Bmem_mul hom (Bmem_mul hm.2.1 hd)))
        (.cons Bmem_zero (.cons (Bmem_mul hm.2.2 (Bmem_add (Bmem_mul hr02 hd) (Bmem_mul hom hm.1))) .nil))) hy)
    exact Bmem_rw h (by dsimp only; simp [evalUniReal]; ring)
  interval_cases idx <;> unfold evalRowPoly rowPolyReal <;>
    rw [hallow, bnot, bsel_true, if_neg (by decide)]
  · simp only [Nat.beq_refl, ↓reduceIte]
    have h := Bmem_evalB_mk ha hb Bmem_evalBiB_nil Bmem_evalUniB_nil Bmem_evalUniB_nil (Bmem_evalUniB (.cons hd .nil) hy)
    convert h using 1; simp [evalUniReal]
  · simp only [Nat.beq_refl, Nat.one_ne_zero, ↓reduceIte, Bool.false_eq_true, show Nat.beq 1 0 = false by rfl]
    have h := Bmem_evalB_mk ha hb Bmem_evalBiB_nil Bmem_evalUniB_nil Bmem_evalUniB_nil (Bmem_evalUniB (.cons (Bmem_neg hd) .nil) hy)
    convert h using 1; simp [evalUniReal]
  · simp only [Nat.beq_refl, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte, Bool.false_eq_true,
      show Nat.beq 2 0 = false by rfl, show Nat.beq 2 1 = false by rfl]
    have h := Bmem_evalB_mk ha hb Bmem_evalBiB_nil Bmem_evalUniB_nil Bmem_evalUniB_nil
      (Bmem_evalUniB (.cons Bmem_zero (.cons Bmem_zero (.cons Bmem_one .nil))) hy)
    convert h using 1; simp [evalUniReal]; ring
  · simp only [Nat.beq_refl, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte, Bool.false_eq_true,
      show Nat.beq 3 0 = false by rfl, show Nat.beq 3 1 = false by rfl, show Nat.beq 3 2 = false by rfl]
    have h := Bmem_evalB_mk ha hb Bmem_evalBiB_nil Bmem_evalUniB_nil Bmem_evalUniB_nil
      (Bmem_evalUniB (.cons Bmem_zero (.cons Bmem_zero (.cons Bmem_negOne .nil))) hy)
    convert h using 1; simp [evalUniReal]; ring
  · simp only [Nat.beq_refl, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte, Bool.false_eq_true,
      show Nat.beq 4 0 = false by rfl, show Nat.beq 4 1 = false by rfl, show Nat.beq 4 2 = false by rfl,
      show Nat.beq 4 3 = false by rfl]
    have h := Bmem_evalB_mk ha hb Bmem_evalBiB_nil Bmem_evalUniB_nil Bmem_evalUniB_nil
      (Bmem_evalUniB (.cons hd (.cons Bmem_zero (.cons Bmem_one .nil))) hy)
    convert h using 1; simp [evalUniReal]; ring
  · simp only [Nat.beq_refl, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte, Bool.false_eq_true,
      show Nat.beq 5 0 = false by rfl, show Nat.beq 5 1 = false by rfl, show Nat.beq 5 2 = false by rfl,
      show Nat.beq 5 3 = false by rfl, show Nat.beq 5 4 = false by rfl]
    have h := Bmem_evalB_mk ha hb Bmem_evalBiB_nil Bmem_evalUniB_nil Bmem_evalUniB_nil
      (Bmem_evalUniB (.cons (Bmem_mul (Bmem_scalePow2_two hbm) hd) (.cons Bmem_zero (.cons Bmem_one .nil))) hy)
    convert h using 1; simp [evalUniReal]; ring
  · simp only [Nat.beq_refl, OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte, Bool.false_eq_true,
      show Nat.beq 6 0 = false by rfl, show Nat.beq 6 1 = false by rfl, show Nat.beq 6 2 = false by rfl,
      show Nat.beq 6 3 = false by rfl, show Nat.beq 6 4 = false by rfl, show Nat.beq 6 5 = false by rfl]
    have h := Bmem_evalB_mk ha hb Bmem_evalBiB_nil Bmem_evalUniB_nil Bmem_evalUniB_nil
      (Bmem_evalUniB (.cons (Bmem_neg (Bmem_mul hbSum hd)) (.cons Bmem_zero (.cons Bmem_negOne .nil))) hy)
    convert h using 1; simp [evalUniReal]; ring
  · simp only [OfNat.ofNat_ne_zero, Nat.reduceEqDiff, Nat.reduceLeDiff, ↓reduceIte, Bool.false_eq_true,
      show Nat.beq 7 0 = false by rfl, show Nat.beq 7 1 = false by rfl, show Nat.beq 7 2 = false by rfl,
      show Nat.beq 7 3 = false by rfl, show Nat.beq 7 4 = false by rfl, show Nat.beq 7 5 = false by rfl,
      show Nat.beq 7 6 = false by rfl, show Nat.ble 7 10 = true by rfl]
    exact hMcC 7 (by omega) (by omega)
  · simp only [OfNat.ofNat_ne_zero, Nat.reduceEqDiff, Nat.reduceLeDiff, ↓reduceIte, Bool.false_eq_true,
      show Nat.beq 8 0 = false by rfl, show Nat.beq 8 1 = false by rfl, show Nat.beq 8 2 = false by rfl,
      show Nat.beq 8 3 = false by rfl, show Nat.beq 8 4 = false by rfl, show Nat.beq 8 5 = false by rfl,
      show Nat.beq 8 6 = false by rfl, show Nat.ble 8 10 = true by rfl]
    exact hMcC 8 (by omega) (by omega)
  · simp only [OfNat.ofNat_ne_zero, Nat.reduceEqDiff, Nat.reduceLeDiff, ↓reduceIte, Bool.false_eq_true,
      show Nat.beq 9 0 = false by rfl, show Nat.beq 9 1 = false by rfl, show Nat.beq 9 2 = false by rfl,
      show Nat.beq 9 3 = false by rfl, show Nat.beq 9 4 = false by rfl, show Nat.beq 9 5 = false by rfl,
      show Nat.beq 9 6 = false by rfl, show Nat.ble 9 10 = true by rfl]
    exact hMcC 9 (by omega) (by omega)
  · simp only [OfNat.ofNat_ne_zero, Nat.reduceEqDiff, Nat.reduceLeDiff, ↓reduceIte, Bool.false_eq_true,
      show Nat.beq 10 0 = false by rfl, show Nat.beq 10 1 = false by rfl, show Nat.beq 10 2 = false by rfl,
      show Nat.beq 10 3 = false by rfl, show Nat.beq 10 4 = false by rfl, show Nat.beq 10 5 = false by rfl,
      show Nat.beq 10 6 = false by rfl, show Nat.ble 10 10 = true by rfl]
    exact hMcC 10 (by omega) (by omega)
  · simp only [OfNat.ofNat_ne_zero, Nat.reduceEqDiff, Nat.reduceLeDiff, Nat.beq_refl, ↓reduceIte, Bool.false_eq_true,
      show Nat.beq 11 0 = false by rfl, show Nat.beq 11 1 = false by rfl, show Nat.beq 11 2 = false by rfl,
      show Nat.beq 11 3 = false by rfl, show Nat.beq 11 4 = false by rfl, show Nat.beq 11 5 = false by rfl,
      show Nat.beq 11 6 = false by rfl, show Nat.ble 11 10 = false by rfl]
    have hr02 := Bmem_sq hr0; have hr04 := Bmem_sq hr02
    have h := Bmem_evalB_mk ha hb (Bmem_evalBiB (f2Bi_cons 2 0 Bmem_one .nil) ha hb)
      Bmem_evalUniB_nil Bmem_evalUniB_nil
      (Bmem_evalUniB (.cons (Bmem_mul hr04 hd) (.cons Bmem_zero (.cons (Bmem_neg (Bmem_mul hr02 (Bmem_sub Bmem_one hr02))) .nil))) hy)
    convert h using 1; simp [evalBiReal, evalUniReal]; ring
  · simp only [OfNat.ofNat_ne_zero, Nat.reduceEqDiff, Nat.reduceLeDiff, Nat.beq_refl, ↓reduceIte, Bool.false_eq_true,
      show Nat.beq 12 0 = false by rfl, show Nat.beq 12 1 = false by rfl, show Nat.beq 12 2 = false by rfl,
      show Nat.beq 12 3 = false by rfl, show Nat.beq 12 4 = false by rfl, show Nat.beq 12 5 = false by rfl,
      show Nat.beq 12 6 = false by rfl, show Nat.ble 12 10 = false by rfl, show Nat.beq 12 11 = false by rfl]
    have hr02 := Bmem_sq hr0
    have h := Bmem_evalB_mk ha hb
      (Bmem_evalBiB (f2Bi_cons 2 0 Bmem_one (f2Bi_cons 1 0 (Bmem_neg (Bmem_mul hr02 hc)) .nil)) ha hb)
      Bmem_evalUniB_nil Bmem_evalUniB_nil
      (Bmem_evalUniB (.cons Bmem_zero (.cons Bmem_zero (.cons (Bmem_neg (Bmem_mul hr02 (Bmem_sub Bmem_one hr0))) .nil))) hy)
    convert h using 1; simp [evalBiReal, evalUniReal]; ring
  · simp only [OfNat.ofNat_ne_zero, Nat.reduceEqDiff, Nat.reduceLeDiff, Nat.beq_refl, ↓reduceIte, Bool.false_eq_true,
      show Nat.beq 13 0 = false by rfl, show Nat.beq 13 1 = false by rfl, show Nat.beq 13 2 = false by rfl,
      show Nat.beq 13 3 = false by rfl, show Nat.beq 13 4 = false by rfl, show Nat.beq 13 5 = false by rfl,
      show Nat.beq 13 6 = false by rfl, show Nat.ble 13 10 = false by rfl, show Nat.beq 13 11 = false by rfl,
      show Nat.beq 13 12 = false by rfl]
    have h := Bmem_evalB_mk ha hb
      (Bmem_evalBiB (f2Bi_cons 0 2 Bmem_one (f2Bi_cons 0 1 (Bmem_neg (Bmem_mul hr0 hd)) .nil)) ha hb)
      Bmem_evalUniB_nil Bmem_evalUniB_nil
      (Bmem_evalUniB (.cons (Bmem_neg (Bmem_mul (Bmem_sub Bmem_one hr0) hcb)) .nil) hy)
    convert h using 1; simp [evalBiReal, evalUniReal]; ring
  · simp only [OfNat.ofNat_ne_zero, Nat.reduceEqDiff, Nat.reduceLeDiff, Nat.beq_refl, ↓reduceIte, Bool.false_eq_true,
      show Nat.beq 14 0 = false by rfl, show Nat.beq 14 1 = false by rfl, show Nat.beq 14 2 = false by rfl,
      show Nat.beq 14 3 = false by rfl, show Nat.beq 14 4 = false by rfl, show Nat.beq 14 5 = false by rfl,
      show Nat.beq 14 6 = false by rfl, show Nat.ble 14 10 = false by rfl, show Nat.beq 14 11 = false by rfl,
      show Nat.beq 14 12 = false by rfl, show Nat.beq 14 13 = false by rfl]
    have hqtr := Bmem_rat_const 1 4 (1 / 4) (by norm_num)
    have hom := Bmem_sub Bmem_one hr0; have hod := Bmem_sub Bmem_one hd
    have hc0 := Bmem_scalePow2_qtr (Bmem_sub (Bmem_sub Bmem_one (Bmem_mul hr0 hod))
      (Bmem_mul hom (Bmem_add (Bmem_sub Bmem_one (Bmem_scalePow2_two hd)) hcb)))
    have h := Bmem_evalB_mk ha hb
      (Bmem_evalBiB (f2Bi_cons 2 0 hqtr (f2Bi_cons 1 0 (Bmem_scalePow2_qtr (Bmem_neg (Bmem_mul hr0 hc)))
        (f2Bi_cons 0 2 hqtr (f2Bi_cons 0 1 (Bmem_scalePow2_qtr (Bmem_add Bmem_negTwo (Bmem_mul hr0 hod))) .nil)))) ha hb)
      Bmem_evalUniB_nil Bmem_evalUniB_nil (Bmem_evalUniB (.cons hc0 .nil) hy)
    convert h using 1; simp [evalBiReal, evalUniReal]; ring
  · simp only [OfNat.ofNat_ne_zero, Nat.reduceEqDiff, Nat.reduceLeDiff, Nat.beq_refl, ↓reduceIte, Bool.false_eq_true,
      show Nat.beq 15 0 = false by rfl, show Nat.beq 15 1 = false by rfl, show Nat.beq 15 2 = false by rfl,
      show Nat.beq 15 3 = false by rfl, show Nat.beq 15 4 = false by rfl, show Nat.beq 15 5 = false by rfl,
      show Nat.beq 15 6 = false by rfl, show Nat.ble 15 10 = false by rfl, show Nat.beq 15 11 = false by rfl,
      show Nat.beq 15 12 = false by rfl, show Nat.beq 15 13 = false by rfl, show Nat.beq 15 14 = false by rfl]
    have hr02 := Bmem_sq hr0; have hr03 := Bmem_mul hr02 hr0; have hk := Bmem_mul hr02 (Bmem_sub Bmem_one hr0)
    have h := Bmem_evalB_mk ha hb
      (Bmem_evalBiB (f2Bi_cons 2 0 Bmem_one (f2Bi_cons 0 2 hr02
        (f2Bi_cons 1 0 (Bmem_neg (Bmem_mul hr02 hc)) (f2Bi_cons 0 1 (Bmem_neg (Bmem_mul hr03 hd)) .nil)))) ha hb)
      Bmem_evalUniB_nil Bmem_evalUniB_nil
      (Bmem_evalUniB (.cons (Bmem_neg (Bmem_mul hk hcb)) (.cons Bmem_zero (.cons (Bmem_neg hk) .nil))) hy)
    convert h using 1; simp [evalBiReal, evalUniReal]; ring
  · simp only [OfNat.ofNat_ne_zero, Nat.reduceEqDiff, Nat.reduceLeDiff, Nat.beq_refl, ↓reduceIte, Bool.false_eq_true,
      show Nat.beq 16 0 = false by rfl, show Nat.beq 16 1 = false by rfl, show Nat.beq 16 2 = false by rfl,
      show Nat.beq 16 3 = false by rfl, show Nat.beq 16 4 = false by rfl, show Nat.beq 16 5 = false by rfl,
      show Nat.beq 16 6 = false by rfl, show Nat.ble 16 10 = false by rfl, show Nat.beq 16 11 = false by rfl,
      show Nat.beq 16 12 = false by rfl, show Nat.beq 16 13 = false by rfl, show Nat.beq 16 14 = false by rfl,
      show Nat.beq 16 15 = false by rfl]
    have hr02 := Bmem_sq hr0; have hk := Bmem_mul hr02 (Bmem_sub Bmem_one hr02)
    have h := Bmem_evalB_mk ha hb
      (Bmem_evalBiB (f2Bi_cons 2 0 Bmem_one (f2Bi_cons 0 2 hr02 .nil)) ha hb)
      Bmem_evalUniB_nil Bmem_evalUniB_nil
      (Bmem_evalUniB (.cons (Bmem_neg (Bmem_mul hk hcb)) (.cons Bmem_zero (.cons (Bmem_neg hk) .nil))) hy)
    convert h using 1; simp [evalBiReal, evalUniReal]; ring

private lemma evalRowPoly_sound_17_37 {bp : BoxParams} {r β v a b y : ℝ} {idx : ℕ} (st : SrcState)
    {aB bB yB : B} (hbp : bp.Sound r β v) (hallow : isRowAllowed bp idx = true)
    (h17 : 17 ≤ idx) (h37 : idx ≤ 37) (ha : Bmem aB a) (hb : Bmem bB b) (hy : Bmem yB y) :
    Bmem ((evalRowPoly bp idx st).evalB aB bB yB)
      (rowPolyReal bp idx (ratReal bp.r0) st.cReal st.dReal a b y) := by
  have hc := st.Bmem_cB; have hd := st.Bmem_dB; have hr0 := hbp.r0B_ok
  have hbSum := Bmem_add hbp.bLoB_ok hbp.bHiB_ok
  have hvm := Bmem_scalePow2_half (Bmem_add hbp.vLoB_ok hbp.vHiB_ok)
  have hcb : Bmem (B.sub (B.mul (B.add bp.bLoB bp.bHiB) st.dB) (B.mul bp.bLoB bp.bHiB))
      (CB (ratReal bp.bLo) (ratReal bp.bHi) st.dReal) :=
    Bmem_sub (Bmem_mul hbSum hd) (Bmem_mul hbp.bLoB_ok hbp.bHiB_ok)
  have hne : ∀ m, m ≤ 16 → ¬(idx = m) := fun m hm => by omega
  have hle : ∀ m, m ≤ 16 → ¬(idx ≤ m) := fun m hm => by omega
  have hneq : ∀ m, m ≤ 16 → Nat.beq idx m = false := fun m hm => nat_beq_false (by omega)
  have hble : ∀ m, m ≤ 16 → Nat.ble idx m = false := fun m hm => nat_ble_false (by omega)
  unfold evalRowPoly rowPolyReal
  rw [hallow, bnot, bsel_true, if_neg (by decide)]
  simp only [hne 0 (by omega), hneq 0 (by omega), hne 1 (by omega), hneq 1 (by omega),
    hne 2 (by omega), hneq 2 (by omega), hne 3 (by omega), hneq 3 (by omega),
    hne 4 (by omega), hneq 4 (by omega), hne 5 (by omega), hneq 5 (by omega),
    hne 6 (by omega), hneq 6 (by omega), hle 10 (by omega), hble 10 (by omega),
    hne 11 (by omega), hneq 11 (by omega), hne 12 (by omega), hneq 12 (by omega),
    hne 13 (by omega), hneq 13 (by omega), hne 14 (by omega), hneq 14 (by omega),
    hne 15 (by omega), hneq 15 (by omega), hne 16 (by omega), hneq 16 (by omega), ↓reduceIte, Bool.false_eq_true]
  by_cases h21 : idx ≤ 21
  · simp only [h21, Nat.ble_eq.mpr h21, ↓reduceIte]
    have h17_21 : idx = 17 ∨ idx = 18 ∨ idx = 19 ∨ idx = 20 ∨ idx = 21 := by omega
    rcases h17_21 with rfl | rfl | rfl | rfl | rfl
    · have hs := (secPowB_sound hbp 2).1
      have hinv : Bmem (B.ofRat 1 (dfactOddNat 2)) (1 / Rows.dfactOdd 2) := by
        have h := Bmem_ofRat 1 (dfactOddNat 2); rw [dfactOddNat_eq_dfactOdd 2 (by omega)] at h
        rw [show ((1 : ℤ) : ℝ) / Rows.dfactOdd 2 = 1 / Rows.dfactOdd 2 by norm_num] at h; exact h
      have h := Bmem_evalB_mk ha hb Bmem_evalBiB_nil Bmem_evalUniB_nil Bmem_evalUniB_nil
        (Bmem_evalUniB (.cons Bmem_zero (.cons Bmem_zero (.cons (Bmem_neg hs) (.cons Bmem_zero (.cons hinv .nil))))) hy)
      exact Bmem_rw h (by simp [evalUniReal]; ring)
    · have hs := (secPowB_sound hbp 3).1
      have hinv : Bmem (B.ofRat 1 (dfactOddNat 3)) (1 / Rows.dfactOdd 3) := by
        have h := Bmem_ofRat 1 (dfactOddNat 3); rw [dfactOddNat_eq_dfactOdd 3 (by omega)] at h
        rw [show ((1 : ℤ) : ℝ) / Rows.dfactOdd 3 = 1 / Rows.dfactOdd 3 by norm_num] at h; exact h
      have h := Bmem_evalB_mk ha hb Bmem_evalBiB_nil Bmem_evalUniB_nil Bmem_evalUniB_nil
        (Bmem_evalUniB (.cons Bmem_zero (.cons Bmem_zero (.cons (Bmem_neg hs) (.cons Bmem_zero (.cons Bmem_zero (.cons Bmem_zero (.cons hinv .nil))))))) hy)
      exact Bmem_rw h (by simp [evalUniReal]; ring)
    · have hs := (secPowB_sound hbp 4).1
      have hinv : Bmem (B.ofRat 1 (dfactOddNat 4)) (1 / Rows.dfactOdd 4) := by
        have h := Bmem_ofRat 1 (dfactOddNat 4); rw [dfactOddNat_eq_dfactOdd 4 (by omega)] at h
        rw [show ((1 : ℤ) : ℝ) / Rows.dfactOdd 4 = 1 / Rows.dfactOdd 4 by norm_num] at h; exact h
      have h := Bmem_evalB_mk ha hb Bmem_evalBiB_nil Bmem_evalUniB_nil Bmem_evalUniB_nil
        (Bmem_evalUniB (.cons Bmem_zero (.cons Bmem_zero (.cons (Bmem_neg hs) (.cons Bmem_zero (.cons Bmem_zero (.cons Bmem_zero (.cons Bmem_zero (.cons Bmem_zero (.cons hinv .nil))))))))) hy)
      exact Bmem_rw h (by simp [evalUniReal]; ring)
    · have hs := (secPowB_sound hbp 5).1
      have hinv : Bmem (B.ofRat 1 (dfactOddNat 5)) (1 / Rows.dfactOdd 5) := by
        have h := Bmem_ofRat 1 (dfactOddNat 5); rw [dfactOddNat_eq_dfactOdd 5 (by omega)] at h
        rw [show ((1 : ℤ) : ℝ) / Rows.dfactOdd 5 = 1 / Rows.dfactOdd 5 by norm_num] at h; exact h
      have h := Bmem_evalB_mk ha hb Bmem_evalBiB_nil Bmem_evalUniB_nil Bmem_evalUniB_nil
        (Bmem_evalUniB (.cons Bmem_zero (.cons Bmem_zero (.cons (Bmem_neg hs) (.cons Bmem_zero (.cons Bmem_zero (.cons Bmem_zero (.cons Bmem_zero (.cons Bmem_zero (.cons Bmem_zero (.cons Bmem_zero (.cons hinv .nil))))))))))) hy)
      exact Bmem_rw h (by simp [evalUniReal]; ring)
    · have hs := (secPowB_sound hbp 6).1
      have hinv : Bmem (B.ofRat 1 (dfactOddNat 6)) (1 / Rows.dfactOdd 6) := by
        have h := Bmem_ofRat 1 (dfactOddNat 6); rw [dfactOddNat_eq_dfactOdd 6 (by omega)] at h
        rw [show ((1 : ℤ) : ℝ) / Rows.dfactOdd 6 = 1 / Rows.dfactOdd 6 by norm_num] at h; exact h
      have h := Bmem_evalB_mk ha hb Bmem_evalBiB_nil Bmem_evalUniB_nil Bmem_evalUniB_nil
        (Bmem_evalUniB (.cons Bmem_zero (.cons Bmem_zero (.cons (Bmem_neg hs) (.cons Bmem_zero (.cons Bmem_zero (.cons Bmem_zero (.cons Bmem_zero (.cons Bmem_zero (.cons Bmem_zero (.cons Bmem_zero (.cons Bmem_zero (.cons Bmem_zero (.cons hinv .nil))))))))))))) hy)
      exact Bmem_rw h (by simp [evalUniReal]; ring)
  have h21b := nat_ble_false h21
  by_cases h22 : idx = 22
  · subst h22; simp only [h21, h21b, Nat.beq_refl, ↓reduceIte, Bool.false_eq_true]
    have h := Bmem_evalB_mk ha hb Bmem_evalBiB_nil Bmem_evalUniB_nil Bmem_evalUniB_nil
      (Bmem_evalUniB (.cons Bmem_zero (.cons Bmem_zero (.cons (Bmem_sub (Bmem_mul Bmem_six hvm) (Bmem_scalePow2_two (Bmem_sq hbp.bHiB_ok)))
        (.cons Bmem_zero (.cons Bmem_negOne .nil))))) hy)
    convert h using 1; simp [evalUniReal]; ring
  have h22b := nat_beq_false h22
  by_cases h23 : idx = 23
  · subst h23; simp only [h21, h21b, h22, h22b, Nat.beq_refl, ↓reduceIte, Bool.false_eq_true]
    have h := Bmem_evalB_mk ha hb Bmem_evalBiB_nil Bmem_evalUniB_nil Bmem_evalUniB_nil
      (Bmem_evalUniB (.cons Bmem_zero (.cons Bmem_zero (.cons (Bmem_scalePow2_two hvm)
        (.cons Bmem_zero (.cons Bmem_negOne .nil))))) hy)
    convert h using 1; simp [evalUniReal]; ring
  have h23b := nat_beq_false h23
  by_cases h24 : idx = 24
  · subst h24; simp only [h21, h21b, h22, h22b, h23, h23b, Nat.beq_refl, ↓reduceIte, Bool.false_eq_true]
    have h := Bmem_evalB_mk ha hb Bmem_evalBiB_nil Bmem_evalUniB_nil Bmem_evalUniB_nil
      (Bmem_evalUniB (.cons Bmem_zero (.cons Bmem_zero (.cons (Bmem_neg (Bmem_scalePow2_two (secPowB_sound hbp 3).1))
        (.cons Bmem_zero (.cons hbp.vLoB_ok (.cons Bmem_zero (.cons (Bmem_rat_const (-1) 15 (-1 / 15) (by norm_num)) .nil))))))) hy)
    convert h using 1; simp [evalUniReal]; ring
  have h24b := nat_beq_false h24
  by_cases h25 : idx = 25
  · subst h25; simp only [h21, h21b, h22, h22b, h23, h23b, h24, h24b, Nat.beq_refl, ↓reduceIte, Bool.false_eq_true]
    have h15c := Bmem_int_const 15 15 (by norm_num)
    have hc2 := Bmem_sub (Bmem_mul Bmem_six (Bmem_sq hvm))
      (Bmem_mul (Bmem_mul (Bmem_rat_const 8 5 (8 / 5) (by norm_num)) (Bmem_sq hbp.bHiB_ok)) (secPowB_sound hbp 2).1)
    have hc4 := Bmem_div (Bmem_sub (Bmem_mul Bmem_eight (Bmem_sq hbp.bLoB_ok)) (Bmem_mul h15c hbp.vHiB_ok)) h15c
    have h := Bmem_evalB_mk ha hb Bmem_evalBiB_nil Bmem_evalUniB_nil Bmem_evalUniB_nil
      (Bmem_evalUniB (.cons Bmem_zero (.cons Bmem_zero (.cons hc2 (.cons Bmem_zero (.cons hc4 (.cons Bmem_zero (.cons (Bmem_rat_const 1 15 (1 / 15) (by norm_num)) .nil))))))) hy)
    convert h using 1; simp [evalUniReal]; ring
  have h25b := nat_beq_false h25
  by_cases h33 : idx ≤ 33
  · simp only [h21, h21b, h22, h22b, h23, h23b, h24, h24b, h25, h25b, h33, Nat.ble_eq.mpr h33, ↓reduceIte, Bool.false_eq_true]
    have hsp := Bmem_coupledDY2Spec hbp idx
    have hk := Bmem_mul (Bmem_powNat hr0 3) (Bmem_sub Bmem_one hr0)
    have hz2 := Bmem_sq hsp.1
    have hc0 := Bmem_sub (Bmem_neg (Bmem_mul (Bmem_sub Bmem_one hr0) hcb))
      (Bmem_mul hk (Bmem_add (Bmem_mul (Bmem_scalePow2_two hsp.1) (Bmem_sub (Bmem_mul hsp.2.1 hsp.2.2) (Bmem_mul hsp.2.2 hd)))
        (Bmem_mul hz2 (Bmem_sq hvm))))
    have hc2 := Bmem_neg (Bmem_mul hk (Bmem_sub (Bmem_mul (Bmem_scalePow2_two hsp.1) (Bmem_sub hd hsp.2.1))
      (Bmem_mul (Bmem_scalePow2_two hz2) hvm)))
    have hc4 := Bmem_neg (Bmem_mul hk hz2)
    have h := Bmem_evalB_mk ha hb
      (Bmem_evalBiB (f2Bi_cons 0 2 Bmem_one (f2Bi_cons 0 1 (Bmem_neg (Bmem_mul hr0 hd)) .nil)) ha hb)
      Bmem_evalUniB_nil Bmem_evalUniB_nil
      (Bmem_evalUniB (.cons hc0 (.cons Bmem_zero (.cons hc2 (.cons Bmem_zero (.cons hc4 .nil))))) hy)
    exact Bmem_rw h (by simp [evalBiReal, evalUniReal]; ring)
  have h33b := nat_ble_false h33
  simp only [h21, h21b, h22, h22b, h23, h23b, h24, h24b, h25, h25b, h33, h33b, h37, Nat.ble_eq.mpr h37, ↓reduceIte, Bool.false_eq_true]
  have hz := Bmem_coupledCY3Z idx; have hr02 := Bmem_sq hr0
  have hk := Bmem_mul (Bmem_powNat hr0 5) (Bmem_sub Bmem_one hr0); have hz2 := Bmem_sq hz
  have hsp3 := secPowB_sound hbp 3
  have h32 := Bmem_rat_const 3 2 (3 / 2) (by norm_num)
  have h94 := Bmem_rat_const 9 4 (9 / 4) (by norm_num)
  have h34 := Bmem_rat_const 3 4 (3 / 4) (by norm_num)
  have hc0 := Bmem_neg (Bmem_mul (Bmem_mul hk hz2) (Bmem_mul h32 hsp3.2))
  have hc2 := Bmem_sub (Bmem_neg (Bmem_mul hr02 (Bmem_sub Bmem_one hr0))) (Bmem_mul (Bmem_mul hk hz2) (Bmem_mul h32 hsp3.1))
  have hc3 := Bmem_neg (Bmem_mul (Bmem_mul hk (Bmem_scalePow2_two hz)) hc)
  have hc4 := Bmem_mul hk (Bmem_add (Bmem_scalePow2_two hz) (Bmem_mul (Bmem_mul h94 hz2) hbp.vLoB_ok))
  have hc6 := Bmem_neg (Bmem_mul (Bmem_mul hk h34) hz2)
  have h := Bmem_evalB_mk ha hb
    (Bmem_evalBiB (f2Bi_cons 2 0 Bmem_one (f2Bi_cons 1 0 (Bmem_neg (Bmem_mul hr02 hc)) .nil)) ha hb)
    Bmem_evalUniB_nil Bmem_evalUniB_nil
    (Bmem_evalUniB (.cons hc0 (.cons Bmem_zero (.cons hc2 (.cons hc3 (.cons hc4 (.cons Bmem_zero (.cons hc6 .nil))))))) hy)
  convert h using 1; simp [evalBiReal, evalUniReal]; ring

private lemma evalRowPoly_sound_40_66 {bp : BoxParams} {r β v a b y : ℝ} {idx : ℕ} (st : SrcState)
    {aB bB yB : B} (hbp : bp.Sound r β v) (hallow : isRowAllowed bp idx = true)
    (h40 : 40 ≤ idx) (h66 : idx ≤ 66) (ha : Bmem aB a) (hb : Bmem bB b) (hy : Bmem yB y) :
    Bmem ((evalRowPoly bp idx st).evalB aB bB yB)
      (rowPolyReal bp idx (ratReal bp.r0) st.cReal st.dReal a b y) := by
  have hc := st.Bmem_cB; have hd := st.Bmem_dB; have hr0 := hbp.r0B_ok
  have hbm := Bmem_scalePow2_half (Bmem_add hbp.bLoB_ok hbp.bHiB_ok)
  have hvm := Bmem_scalePow2_half (Bmem_add hbp.vLoB_ok hbp.vHiB_ok)
  have hne : ∀ m, m < 40 → ¬(idx = m) := fun m hm => by omega
  have hle : ∀ m, m < 40 → ¬(idx ≤ m) := fun m hm => by omega
  have hneq : ∀ m, m < 40 → Nat.beq idx m = false := fun m hm => nat_beq_false (by omega)
  have hble : ∀ m, m < 40 → Nat.ble idx m = false := fun m hm => nat_ble_false (by omega)
  have hlt40 : ¬(idx < 40) := by omega
  unfold evalRowPoly rowPolyReal
  rw [hallow, bnot, bsel_true, if_neg (by decide)]
  simp only [hne 0 (by omega), hneq 0 (by omega), hne 1 (by omega), hneq 1 (by omega),
    hne 2 (by omega), hneq 2 (by omega), hne 3 (by omega), hneq 3 (by omega),
    hne 4 (by omega), hneq 4 (by omega), hne 5 (by omega), hneq 5 (by omega),
    hne 6 (by omega), hneq 6 (by omega), hle 10 (by omega), hble 10 (by omega),
    hne 11 (by omega), hneq 11 (by omega), hne 12 (by omega), hneq 12 (by omega),
    hne 13 (by omega), hneq 13 (by omega), hne 14 (by omega), hneq 14 (by omega),
    hne 15 (by omega), hneq 15 (by omega), hne 16 (by omega), hneq 16 (by omega),
    hle 21 (by omega), hble 21 (by omega), hne 22 (by omega), hneq 22 (by omega),
    hne 23 (by omega), hneq 23 (by omega), hne 24 (by omega), hneq 24 (by omega),
    hne 25 (by omega), hneq 25 (by omega), hle 33 (by omega), hble 33 (by omega),
    hle 37 (by omega), hble 37 (by omega), hlt40, ↓reduceIte, Bool.false_eq_true]
  by_cases h49 : idx ≤ 49
  · simp only [h49, Nat.ble_eq.mpr h49, ↓reduceIte]
    have hk_cases : hc40K ((idx - 40) / 2) = 2 ∨ hc40K ((idx - 40) / 2) = 3 ∨
        hc40K ((idx - 40) / 2) = 4 ∨ hc40K ((idx - 40) / 2) = 6 ∨ hc40K ((idx - 40) / 2) = 8 := by
      have : (idx - 40) / 2 ≤ 4 := by omega
      interval_cases ((idx - 40) / 2) <;> simp [hc40K]
    have hk1 : 1 ≤ hc40K ((idx - 40) / 2) := by rcases hk_cases with h | h | h | h | h <;> omega
    have he := Bmem_hcExpB hbp hk1
    by_cases hev : (idx - 40) % 2 = 0
    · have hevb : Nat.beq (Nat.mod (Nat.sub idx 40) 2) 0 = true := Nat.beq_eq.mpr hev
      rw [if_pos hevb, if_pos hev]
      have hm := (secLinB_sound hbp (Bmem_rpow01Ball (Bmem_scalePow2_half (Bmem_sub Bmem_one hbp.bLoB_ok)) he)
        (Bmem_rpow01Ball (Bmem_scalePow2_half (Bmem_sub Bmem_one hbp.bHiB_ok)) he)).1
      have hF := Bmem_hcUVPolyF (hc40K ((idx - 40) / 2)) true ha hb
      rw [evalBiReal_hcUVPolyFR_u _ hk_cases] at hF
      have h := Bmem_evalB_mk ha hb hF Bmem_evalUniB_nil Bmem_evalUniB_nil
        (Bmem_evalUniB (.cons (Bmem_neg (Bmem_mul hm hd)) .nil) hy)
      exact Bmem_rw h (by simp [evalUniReal]; ring)
    · have hevb : Nat.beq (Nat.mod (Nat.sub idx 40) 2) 0 = false := nat_beq_false hev
      rw [if_neg (by rw [hevb]; decide), if_neg hev]
      have hm := (secLinB_sound hbp (Bmem_rpow01Ball hbp.bLoB_ok he) (Bmem_rpow01Ball hbp.bHiB_ok he)).1
      have h := Bmem_evalB_mk ha hb
        (Bmem_evalBiB (f2Bi_cons 0 (hc40K ((idx - 40) / 2)) Bmem_one .nil) ha hb)
        Bmem_evalUniB_nil Bmem_evalUniB_nil (Bmem_evalUniB (.cons (Bmem_neg (Bmem_mul hm hd)) .nil) hy)
      exact Bmem_rw h (by simp [evalBiReal, evalUniReal]; ring)
  have h49b := nat_ble_false h49
  by_cases h50 : idx = 50
  · subst h50; simp only [h49, h49b, Nat.beq_refl, ↓reduceIte, Bool.false_eq_true]
    have hr02 := Bmem_sq hr0; have hr05 := Bmem_powNat hr0 5
    have hk := Bmem_mul (Bmem_powNat hr0 3) (Bmem_sub Bmem_one hr02)
    have hq6 := Bmem_mul (Bmem_mul hr0 (Bmem_sub Bmem_one hr02)) (Bmem_sub Bmem_two (Bmem_mul Bmem_three hr02))
    have h := Bmem_evalB_mk ha hb Bmem_evalBiB_nil
      (Bmem_evalUniB (.cons Bmem_zero (.cons Bmem_zero (.cons Bmem_zero (.cons Bmem_zero (.cons Bmem_zero (.cons (Bmem_rat_const 1 15 (1 / 15) (by norm_num)) .nil)))))) hy)
      Bmem_evalUniB_nil
      (Bmem_evalUniB (.cons Bmem_zero (.cons Bmem_zero (.cons (Bmem_neg (Bmem_mul hk (secPowB_sound hbp 3).1))
        (.cons (Bmem_neg (Bmem_mul (Bmem_mul (Bmem_rat_const 2 3 (2 / 3) (by norm_num)) (Bmem_mul hk hvm)) hc))
        (.cons (Bmem_mul (Bmem_rat_const 1 6 (1 / 6) (by norm_num)) (Bmem_mul hk hvm))
        (.cons (Bmem_neg (Bmem_div (Bmem_mul hr05 hc) (Bmem_int_const 15 15 (by norm_num))))
        (.cons (Bmem_neg (Bmem_div hq6 (Bmem_int_const 30 30 (by norm_num)))) .nil))))))) hy)
    convert h using 1; simp [evalUniReal]; ring
  have h50b := nat_beq_false h50
  by_cases h51 : idx = 51
  · subst h51; simp only [h49, h49b, h50, h50b, Nat.beq_refl, ↓reduceIte, Bool.false_eq_true]
    have hr02 := Bmem_sq hr0; have hr05 := Bmem_powNat hr0 5
    have hk := Bmem_mul (Bmem_powNat hr0 3) (Bmem_sub Bmem_one hr02)
    have hq6 := Bmem_mul (Bmem_mul hr0 (Bmem_sub Bmem_one hr02)) (Bmem_sub Bmem_two (Bmem_mul Bmem_three hr02))
    have h := Bmem_evalB_mk ha hb Bmem_evalBiB_nil
      (Bmem_evalUniB (.cons Bmem_zero (.cons Bmem_zero (.cons Bmem_zero (.cons Bmem_zero (.cons Bmem_zero (.cons (Bmem_rat_const (-1) 15 (-1 / 15) (by norm_num)) .nil)))))) hy)
      Bmem_evalUniB_nil
      (Bmem_evalUniB (.cons Bmem_zero (.cons Bmem_zero (.cons (Bmem_mul (Bmem_mul Bmem_three hk) (Bmem_sq hvm))
        (.cons (Bmem_mul (Bmem_mul (Bmem_rat_const 2 3 (2 / 3) (by norm_num)) (Bmem_mul hk hvm)) hc)
        (.cons (Bmem_neg (Bmem_mul (Bmem_rat_const 1 6 (1 / 6) (by norm_num)) (Bmem_mul hk hvm)))
        (.cons (Bmem_div (Bmem_mul hr05 hc) (Bmem_int_const 15 15 (by norm_num)))
        (.cons (Bmem_div hq6 (Bmem_int_const 30 30 (by norm_num))) .nil))))))) hy)
    convert h using 1; simp [evalUniReal]; ring
  have h51b := nat_beq_false h51
  by_cases h52 : idx = 52
  · subst h52; simp only [h49, h49b, h50, h50b, h51, h51b, Nat.beq_refl, ↓reduceIte, Bool.false_eq_true]
    have hr02 := Bmem_sq hr0; have hr04 := Bmem_sq hr02
    have hk2 := Bmem_mul hr02 (Bmem_sub Bmem_one hr02)
    have hhs := Bmem_mul (Bmem_sub Bmem_one hr02) (Bmem_sub Bmem_one (Bmem_mul Bmem_three hr02))
    have h := Bmem_evalB_mk ha hb Bmem_evalBiB_nil Bmem_evalUniB_nil
      (Bmem_evalUniB (.cons Bmem_zero (.cons Bmem_zero (.cons Bmem_zero (.cons Bmem_zero (.cons (Bmem_rat_const 1 3 (1 / 3) (by norm_num)) .nil))))) hy)
      (Bmem_evalUniB (.cons Bmem_zero (.cons Bmem_zero
        (.cons (Bmem_neg (Bmem_mul (Bmem_scalePow2_two hk2) (Bmem_add (Bmem_mul hvm hd) (Bmem_mul hbp.bHiB_ok (secPowB_sound hbp 2).1))))
        (.cons Bmem_zero (.cons (Bmem_neg (Bmem_div (Bmem_add (Bmem_mul hr04 hd) (Bmem_mul hbm hhs)) Bmem_three)) .nil))))) hy)
    convert h using 1; simp [evalUniReal]; ring
  have h52b := nat_beq_false h52
  by_cases h53 : idx = 53
  · subst h53; simp only [h49, h49b, h50, h50b, h51, h51b, h52, h52b, Nat.beq_refl, ↓reduceIte, Bool.false_eq_true]
    have hr02 := Bmem_sq hr0; have hr04 := Bmem_sq hr02
    have hk2 := Bmem_mul hr02 (Bmem_sub Bmem_one hr02)
    have hhs := Bmem_mul (Bmem_sub Bmem_one hr02) (Bmem_sub Bmem_one (Bmem_mul Bmem_three hr02))
    have h := Bmem_evalB_mk ha hb Bmem_evalBiB_nil Bmem_evalUniB_nil
      (Bmem_evalUniB (.cons Bmem_zero (.cons Bmem_zero (.cons Bmem_zero (.cons Bmem_zero (.cons (Bmem_rat_const (-1) 3 (-1 / 3) (by norm_num)) .nil))))) hy)
      (Bmem_evalUniB (.cons Bmem_zero (.cons Bmem_zero
        (.cons (Bmem_mul (Bmem_scalePow2_two hk2) (Bmem_add (Bmem_mul hvm hd) (Bmem_scalePow2_two (Bmem_mul hbp.bLoB_ok hvm))))
        (.cons Bmem_zero (.cons (Bmem_div (Bmem_add (Bmem_mul hr04 hd) (Bmem_mul hbm hhs)) Bmem_three) .nil))))) hy)
    convert h using 1; simp [evalUniReal]; ring
  have h53b := nat_beq_false h53
  by_cases h54 : idx = 54
  · subst h54; simp only [h49, h49b, h50, h50b, h51, h51b, h52, h52b, h53, h53b, Nat.beq_refl, ↓reduceIte, Bool.false_eq_true]
    have hc2 := Bmem_sub (Bmem_mul Bmem_three (Bmem_sq hvm)) (Bmem_scalePow2_two (Bmem_mul (Bmem_sq hbp.bHiB_ok) (secPowB_sound hbp 2).1))
    have h := Bmem_evalB_mk ha hb Bmem_evalBiB_nil Bmem_evalUniB_nil Bmem_evalUniB_nil
      (Bmem_evalUniB (.cons Bmem_zero (.cons Bmem_zero (.cons hc2 (.cons Bmem_zero (.cons Bmem_zero (.cons Bmem_zero (.cons (Bmem_rat_const (-1) 15 (-1 / 15) (by norm_num)) .nil))))))) hy)
    have hdf3 : Rows.dfactOdd 3 = 15 := by unfold Rows.dfactOdd; norm_num [Nat.doubleFactorial]
    convert h using 1; rw [hdf3]; simp [evalUniReal]; ring
  have h54b := nat_beq_false h54
  by_cases h57 : idx ≤ 57
  · simp only [h49, h49b, h50, h50b, h51, h51b, h52, h52b, h53, h53b, h54, h54b, h57,
      Nat.ble_eq.mpr h57, ↓reduceIte, Bool.false_eq_true]
    have h55 : idx = 55 ∨ idx = 56 ∨ idx = 57 := by omega
    rcases h55 with rfl | rfl | rfl
    · have hcj : Bmem (B.ofInt (Int.ofNat (chooseNat 4 2))) ((Nat.choose 4 2 : ℕ) : ℝ) :=
        Bmem_int_const 6 _ (by norm_num [Nat.choose])
      have hm1 := Bmem_mul (Bmem_int_const 4 4 (by norm_num)) (Bmem_powNat hvm 3)
      have hc2 := Bmem_sub hm1 (Bmem_mul (Bmem_mul hcj (Bmem_sq hbp.bHiB_ok)) (secPowB_sound hbp 3).1)
      have hni : Bmem (B.ofRat (-1) (dfactOddNat 4)) (-1 / Rows.dfactOdd 4) := by
        have h := Bmem_ofRat (-1) (dfactOddNat 4); rw [dfactOddNat_eq_dfactOdd 4 (by omega)] at h
        rw [show ((-1 : ℤ) : ℝ) / Rows.dfactOdd 4 = -1 / Rows.dfactOdd 4 by norm_num] at h; exact h
      have h := Bmem_evalB_mk ha hb Bmem_evalBiB_nil Bmem_evalUniB_nil Bmem_evalUniB_nil
        (Bmem_evalUniB (.cons Bmem_zero (.cons Bmem_zero (.cons hc2 (.cons Bmem_zero (.cons Bmem_zero (.cons Bmem_zero (.cons Bmem_zero (.cons Bmem_zero (.cons hni .nil))))))))) hy)
      exact Bmem_rw h (by simp [evalUniReal]; ring)
    · have hcj : Bmem (B.ofInt (Int.ofNat (chooseNat 5 2))) ((Nat.choose 5 2 : ℕ) : ℝ) :=
        Bmem_int_const 10 _ (by norm_num [Nat.choose])
      have hm1 := Bmem_mul (Bmem_int_const 5 5 (by norm_num)) (Bmem_powNat hvm 4)
      have hc2 := Bmem_sub hm1 (Bmem_mul (Bmem_mul hcj (Bmem_sq hbp.bHiB_ok)) (secPowB_sound hbp 4).1)
      have hni : Bmem (B.ofRat (-1) (dfactOddNat 5)) (-1 / Rows.dfactOdd 5) := by
        have h := Bmem_ofRat (-1) (dfactOddNat 5); rw [dfactOddNat_eq_dfactOdd 5 (by omega)] at h
        rw [show ((-1 : ℤ) : ℝ) / Rows.dfactOdd 5 = -1 / Rows.dfactOdd 5 by norm_num] at h; exact h
      have h := Bmem_evalB_mk ha hb Bmem_evalBiB_nil Bmem_evalUniB_nil Bmem_evalUniB_nil
        (Bmem_evalUniB (.cons Bmem_zero (.cons Bmem_zero (.cons hc2 (.cons Bmem_zero (.cons Bmem_zero (.cons Bmem_zero (.cons Bmem_zero (.cons Bmem_zero (.cons Bmem_zero (.cons Bmem_zero (.cons hni .nil))))))))))) hy)
      exact Bmem_rw h (by simp [evalUniReal]; ring)
    · have hcj : Bmem (B.ofInt (Int.ofNat (chooseNat 6 2))) ((Nat.choose 6 2 : ℕ) : ℝ) :=
        Bmem_int_const 15 _ (by norm_num [Nat.choose])
      have hm1 := Bmem_mul (Bmem_int_const 6 6 (by norm_num)) (Bmem_powNat hvm 5)
      have hc2 := Bmem_sub hm1 (Bmem_mul (Bmem_mul hcj (Bmem_sq hbp.bHiB_ok)) (secPowB_sound hbp 5).1)
      have hni : Bmem (B.ofRat (-1) (dfactOddNat 6)) (-1 / Rows.dfactOdd 6) := by
        have h := Bmem_ofRat (-1) (dfactOddNat 6); rw [dfactOddNat_eq_dfactOdd 6 (by omega)] at h
        rw [show ((-1 : ℤ) : ℝ) / Rows.dfactOdd 6 = -1 / Rows.dfactOdd 6 by norm_num] at h; exact h
      have h := Bmem_evalB_mk ha hb Bmem_evalBiB_nil Bmem_evalUniB_nil Bmem_evalUniB_nil
        (Bmem_evalUniB (.cons Bmem_zero (.cons Bmem_zero (.cons hc2 (.cons Bmem_zero (.cons Bmem_zero (.cons Bmem_zero (.cons Bmem_zero (.cons Bmem_zero (.cons Bmem_zero (.cons Bmem_zero (.cons Bmem_zero (.cons Bmem_zero (.cons hni .nil))))))))))))) hy)
      exact Bmem_rw h (by simp [evalUniReal]; ring)
  have h57b := nat_ble_false h57
  simp only [h49, h49b, h50, h50b, h51, h51b, h52, h52b, h53, h53b, h54, h54b, h57, h57b,
    h66, Nat.ble_eq.mpr h66, ↓reduceIte, Bool.false_eq_true]
  have hzz := Bmem_chaosZ3Z5 idx; have hr02 := Bmem_sq hr0; have hr03 := Bmem_mul hr02 hr0
  have hk3 := Bmem_mul (Bmem_powNat hr0 5) (Bmem_sub Bmem_one hr0)
  have hk5 := Bmem_mul (Bmem_powNat hr0 7) (Bmem_sub Bmem_one hr03)
  have hz32 := Bmem_sq hzz.1; have hz52 := Bmem_sq hzz.2
  have hsp3 := secPowB_sound hbp 3; have hsp5 := secPowB_sound hbp 5; have hea := Bmem_eaB hbp
  have h32 := Bmem_rat_const 3 2 (3 / 2) (by norm_num)
  have h94 := Bmem_rat_const 9 4 (9 / 4) (by norm_num)
  have h34 := Bmem_rat_const 3 4 (3 / 4) (by norm_num)
  have h15c := Bmem_int_const 15 15 (by norm_num)
  have h120c := Bmem_int_const 120 120 (by norm_num)
  have hm30c := Bmem_int_const (-30) (-30) (by norm_num)
  have h20c := Bmem_int_const 20 20 (by norm_num)
  have hc0 := Bmem_sub (Bmem_neg (Bmem_mul (Bmem_mul hk3 hz32) (Bmem_mul h32 hsp3.2)))
    (Bmem_mul hk5 (Bmem_add (Bmem_mul (Bmem_scalePow2_two hzz.2) (Bmem_sub (Bmem_neg (Bmem_mul h15c hsp3.2)) hea))
      (Bmem_mul hz52 (Bmem_mul h120c hsp5.2))))
  have hc2 := Bmem_sub (Bmem_sub (Bmem_neg (Bmem_mul hr02 (Bmem_sub Bmem_one hr0)))
      (Bmem_mul (Bmem_mul hk3 hz32) (Bmem_mul h32 hsp3.1)))
    (Bmem_mul hk5 (Bmem_add (Bmem_mul hm30c (Bmem_mul hzz.2 hsp3.1)) (Bmem_mul h120c (Bmem_mul hz52 hsp5.1))))
  have hc3 := Bmem_add (Bmem_neg (Bmem_mul (Bmem_mul hk3 (Bmem_scalePow2_two hzz.1)) hc))
    (Bmem_mul (Bmem_mul hk5 (Bmem_mul h20c (Bmem_mul hzz.2 hvm))) hc)
  have hc4 := Bmem_sub (Bmem_mul hk3 (Bmem_add (Bmem_scalePow2_two hzz.1) (Bmem_mul (Bmem_mul h94 hz32) hbp.vLoB_ok)))
    (Bmem_mul hk5 (Bmem_mul Bmem_five (Bmem_mul hzz.2 hvm)))
  have hc5 := Bmem_neg (Bmem_mul (Bmem_mul hk5 (Bmem_scalePow2_two hzz.2)) hc)
  have hc6 := Bmem_sub (Bmem_neg (Bmem_mul (Bmem_mul hk3 h34) hz32)) (Bmem_mul hk5 (Bmem_mul Bmem_three hzz.2))
  have h := Bmem_evalB_mk ha hb
    (Bmem_evalBiB (f2Bi_cons 2 0 Bmem_one (f2Bi_cons 1 0 (Bmem_neg (Bmem_mul hr02 hc)) .nil)) ha hb)
    Bmem_evalUniB_nil Bmem_evalUniB_nil
    (Bmem_evalUniB (.cons hc0 (.cons Bmem_zero (.cons hc2 (.cons hc3 (.cons hc4 (.cons hc5 (.cons hc6 .nil))))))) hy)
  exact Bmem_rw h (by simp [evalBiReal, evalUniReal]; ring)

private lemma evalRowPoly_sound_76_96 {bp : BoxParams} {r β v a b y : ℝ} {idx : ℕ} (st : SrcState)
    {aB bB yB : B} (hbp : bp.Sound r β v) (hallow : isRowAllowed bp idx = true)
    (h76 : 76 ≤ idx) (h96 : idx ≤ 96) (ha : Bmem aB a) (hb : Bmem bB b) (hy : Bmem yB y) :
    Bmem ((evalRowPoly bp idx st).evalB aB bB yB)
      (rowPolyReal bp idx (ratReal bp.r0) st.cReal st.dReal a b y) := by
  have hd := st.Bmem_dB
  have hbSum := Bmem_add hbp.bLoB_ok hbp.bHiB_ok
  have hne : ∀ m, m < 76 → ¬(idx = m) := fun m hm => by omega
  have hle : ∀ m, m < 76 → ¬(idx ≤ m) := fun m hm => by omega
  have hlt : ∀ m, m ≤ 76 → ¬(idx < m) := fun m hm => by omega
  have hneq : ∀ m, m < 76 → Nat.beq idx m = false := fun m hm => nat_beq_false (by omega)
  have hble : ∀ m, m < 76 → Nat.ble idx m = false := fun m hm => nat_ble_false (by omega)
  unfold evalRowPoly rowPolyReal
  rw [hallow, bnot, bsel_true, if_neg (by decide)]
  simp only [hne 0 (by omega), hneq 0 (by omega), hne 1 (by omega), hneq 1 (by omega),
    hne 2 (by omega), hneq 2 (by omega), hne 3 (by omega), hneq 3 (by omega),
    hne 4 (by omega), hneq 4 (by omega), hne 5 (by omega), hneq 5 (by omega),
    hne 6 (by omega), hneq 6 (by omega), hle 10 (by omega), hble 10 (by omega),
    hne 11 (by omega), hneq 11 (by omega), hne 12 (by omega), hneq 12 (by omega),
    hne 13 (by omega), hneq 13 (by omega), hne 14 (by omega), hneq 14 (by omega),
    hne 15 (by omega), hneq 15 (by omega), hne 16 (by omega), hneq 16 (by omega),
    hle 21 (by omega), hble 21 (by omega), hne 22 (by omega), hneq 22 (by omega),
    hne 23 (by omega), hneq 23 (by omega), hne 24 (by omega), hneq 24 (by omega),
    hne 25 (by omega), hneq 25 (by omega), hle 33 (by omega), hble 33 (by omega),
    hle 37 (by omega), hble 37 (by omega), hlt 40 (by omega), hle 49 (by omega), hble 49 (by omega),
    hne 50 (by omega), hneq 50 (by omega), hne 51 (by omega), hneq 51 (by omega),
    hne 52 (by omega), hneq 52 (by omega), hne 53 (by omega), hneq 53 (by omega),
    hne 54 (by omega), hneq 54 (by omega), hle 57 (by omega), hble 57 (by omega),
    hle 66 (by omega), hble 66 (by omega), hlt 76 (by omega), h96, Nat.ble_eq.mpr h96, ↓reduceIte, Bool.false_eq_true]
  have hwMin := Bmem_rowWMinB hbp; have hbHi2 := Bmem_sq hbp.bHiB_ok
  have hc0 := Bmem_khintchineC0B hbHi2 hwMin
  have h32 := Bmem_rat_const 3 2 (3 / 2) (by norm_num)
  have hPair : ∀ (sB capB : B) (s cap : ℝ), Bmem sB s → Bmem capB cap →
      Bmem (SepRowPoly.evalB ⟨[], [], [],
        [B.mul (B.mul (B.sub (B.sub (B.mul (B.ofRat 3 2) sB) kappaB) capB) (B.add bp.bLoB bp.bHiB)) st.dB,
         B.zero, B.sub (B.mul (B.ofRat 3 2) sB) kappaB], B.zero, B.zero, B.zero, B.zero⟩ aB bB yB)
        (((3 / 2 : ℝ) * s - kappa) * y ^ 2 +
          ((3 / 2 : ℝ) * s - kappa - cap) * (ratReal bp.bLo + ratReal bp.bHi) * st.dReal) :=
    fun sB capB s cap hs hcap => by
      have haB := Bmem_sub (Bmem_mul h32 hs) Bmem_kappaB
      have hdB := Bmem_sub haB hcap
      have h := Bmem_evalB_mk ha hb Bmem_evalBiB_nil Bmem_evalUniB_nil Bmem_evalUniB_nil
        (Bmem_evalUniB (.cons (Bmem_mul (Bmem_mul hdB hbSum) hd) (.cons Bmem_zero (.cons haB .nil))) hy)
      convert h using 1; simp [evalUniReal]; ring
  by_cases h82 : idx ≤ 82
  · simp only [h82, Nat.ble_eq.mpr h82, ↓reduceIte]
    exact hPair _ _ _ _ (Bmem_tsB (idx - 76)) hc0
  have h82b := nat_ble_false h82
  by_cases h89 : idx ≤ 89
  · simp only [h82, h82b, h89, Nat.ble_eq.mpr h89, ↓reduceIte, Bool.false_eq_true]
    exact hPair _ _ _ _ (Bmem_tsB (idx - 83)) (Bmem_khintchineRefCapB hc0)
  have h89b := nat_ble_false h89
  simp only [h82, h82b, h89, h89b, ↓reduceIte, Bool.false_eq_true]
  exact hPair _ _ _ _ (Bmem_tsB (idx - 90)) (Bmem_khintchineSteinCapB hbHi2 hwMin hc0)

private lemma evalRowPoly_sound_99_114 {bp : BoxParams} {r β v a b y : ℝ} {idx : ℕ} (st : SrcState)
    {aB bB yB : B} (hbp : bp.Sound r β v) (hallow : isRowAllowed bp idx = true)
    (h99 : 99 ≤ idx) (h114 : idx ≤ 114) (ha : Bmem aB a) (hb : Bmem bB b) (hy : Bmem yB y) :
    Bmem ((evalRowPoly bp idx st).evalB aB bB yB)
      (rowPolyReal bp idx (ratReal bp.r0) st.cReal st.dReal a b y) := by
  have hd := st.Bmem_dB; have hr0 := hbp.r0B_ok
  have hne : ∀ m, m < 99 → ¬(idx = m) := fun m hm => by omega
  have hle : ∀ m, m < 99 → ¬(idx ≤ m) := fun m hm => by omega
  have hlt : ∀ m, m ≤ 99 → ¬(idx < m) := fun m hm => by omega
  have hneq : ∀ m, m < 99 → Nat.beq idx m = false := fun m hm => nat_beq_false (by omega)
  have hble : ∀ m, m < 99 → Nat.ble idx m = false := fun m hm => nat_ble_false (by omega)
  unfold evalRowPoly rowPolyReal
  rw [hallow, bnot, bsel_true, if_neg (by decide)]
  simp only [hne 0 (by omega), hneq 0 (by omega), hne 1 (by omega), hneq 1 (by omega),
    hne 2 (by omega), hneq 2 (by omega), hne 3 (by omega), hneq 3 (by omega),
    hne 4 (by omega), hneq 4 (by omega), hne 5 (by omega), hneq 5 (by omega),
    hne 6 (by omega), hneq 6 (by omega), hle 10 (by omega), hble 10 (by omega),
    hne 11 (by omega), hneq 11 (by omega), hne 12 (by omega), hneq 12 (by omega),
    hne 13 (by omega), hneq 13 (by omega), hne 14 (by omega), hneq 14 (by omega),
    hne 15 (by omega), hneq 15 (by omega), hne 16 (by omega), hneq 16 (by omega),
    hle 21 (by omega), hble 21 (by omega), hne 22 (by omega), hneq 22 (by omega),
    hne 23 (by omega), hneq 23 (by omega), hne 24 (by omega), hneq 24 (by omega),
    hne 25 (by omega), hneq 25 (by omega), hle 33 (by omega), hble 33 (by omega),
    hle 37 (by omega), hble 37 (by omega), hlt 40 (by omega), hle 49 (by omega), hble 49 (by omega),
    hne 50 (by omega), hneq 50 (by omega), hne 51 (by omega), hneq 51 (by omega),
    hne 52 (by omega), hneq 52 (by omega), hne 53 (by omega), hneq 53 (by omega),
    hne 54 (by omega), hneq 54 (by omega), hle 57 (by omega), hble 57 (by omega),
    hle 66 (by omega), hble 66 (by omega), hlt 76 (by omega), hle 96 (by omega), hble 96 (by omega),
    hlt 99 (by omega), ↓reduceIte, Bool.false_eq_true]
  by_cases h102 : idx ≤ 102
  · simp only [h102, Nat.ble_eq.mpr h102, ↓reduceIte]
    have he := Bmem_rhcExpB hbp
    interval_cases idx
    · simp only [Nat.beq_refl, ↓reduceIte]
      have hm := (secLinB_sound hbp (Bmem_neg (Bmem_rpow01Ball (Bmem_scalePow2_half (Bmem_sub Bmem_one hbp.bLoB_ok)) he))
        (Bmem_neg (Bmem_rpow01Ball (Bmem_scalePow2_half (Bmem_sub Bmem_one hbp.bHiB_ok)) he))).1
      have h := Bmem_evalB_mk_full ha hb Bmem_evalBiB_nil Bmem_evalUniB_nil Bmem_evalUniB_nil
        (Bmem_evalUniB (.cons (Bmem_neg (Bmem_mul hm hd)) .nil) hy) Bmem_one Bmem_zero Bmem_zero Bmem_zero
      convert h using 1; simp [evalUniReal]; ring
    · simp only [Nat.reduceEqDiff, Nat.beq_refl, ↓reduceIte, Bool.false_eq_true, show Nat.beq 100 99 = false by rfl]
      have hm := (secLinB_sound hbp (Bmem_neg (Bmem_rpow01Ball hbp.bLoB_ok he))
        (Bmem_neg (Bmem_rpow01Ball hbp.bHiB_ok he))).1
      have h := Bmem_evalB_mk_full ha hb Bmem_evalBiB_nil Bmem_evalUniB_nil Bmem_evalUniB_nil
        (Bmem_evalUniB (.cons (Bmem_neg (Bmem_mul hm hd)) .nil) hy) Bmem_zero Bmem_one Bmem_zero Bmem_zero
      convert h using 1; simp [evalUniReal]; ring
    · simp only [Nat.reduceEqDiff, Nat.beq_refl, ↓reduceIte, Bool.false_eq_true,
        show Nat.beq 101 99 = false by rfl, show Nat.beq 101 100 = false by rfl]
      have hm := (secLinB_sound hbp (Bmem_neg (Bmem_rpow01Ball (Bmem_sub Bmem_one hbp.bLoB_ok) he))
        (Bmem_neg (Bmem_rpow01Ball (Bmem_sub Bmem_one hbp.bHiB_ok) he))).1
      have h := Bmem_evalB_mk_full ha hb Bmem_evalBiB_nil Bmem_evalUniB_nil Bmem_evalUniB_nil
        (Bmem_evalUniB (.cons (Bmem_neg (Bmem_mul hm hd)) .nil) hy) Bmem_zero Bmem_zero Bmem_one Bmem_zero
      convert h using 1; simp [evalUniReal]; ring
    · simp only [Nat.reduceEqDiff, ↓reduceIte, Bool.false_eq_true,
        show Nat.beq 102 99 = false by rfl, show Nat.beq 102 100 = false by rfl, show Nat.beq 102 101 = false by rfl]
      have hm := (secLinB_sound hbp (Bmem_neg (Bmem_rpow01Ball (Bmem_scalePow2_half (Bmem_add Bmem_one hbp.bLoB_ok)) he))
        (Bmem_neg (Bmem_rpow01Ball (Bmem_scalePow2_half (Bmem_add Bmem_one hbp.bHiB_ok)) he))).1
      have h := Bmem_evalB_mk_full ha hb Bmem_evalBiB_nil Bmem_evalUniB_nil Bmem_evalUniB_nil
        (Bmem_evalUniB (.cons (Bmem_neg (Bmem_mul hm hd)) .nil) hy) Bmem_zero Bmem_zero Bmem_zero Bmem_one
      convert h using 1; simp [evalUniReal]; ring
  have h102b := nat_ble_false h102
  by_cases h106 : idx ≤ 106
  · simp only [h102, h102b, h106, Nat.ble_eq.mpr h106, ↓reduceIte, Bool.false_eq_true]
    have hk_cases : hcCompK (idx - 103) = 2 ∨ hcCompK (idx - 103) = 3 ∨ hcCompK (idx - 103) = 4 ∨ hcCompK (idx - 103) = 6 := by
      have : idx - 103 ≤ 3 := by omega
      interval_cases (idx - 103) <;> simp [hcCompK]
    have hk1 : 1 ≤ hcCompK (idx - 103) := by rcases hk_cases with h | h | h | h <;> omega
    have he := Bmem_hcExpB hbp hk1
    have hm := (secLinB_sound hbp (Bmem_rpow01Ball (Bmem_sub Bmem_one hbp.bLoB_ok) he)
      (Bmem_rpow01Ball (Bmem_sub Bmem_one hbp.bHiB_ok) he)).1
    have hF := Bmem_binomOnePlusB (hcCompK (idx - 103)) true ha hb
    rw [evalBiReal_binomOnePlusR_sub _ hk_cases] at hF
    have h := Bmem_evalB_mk ha hb hF Bmem_evalUniB_nil Bmem_evalUniB_nil
      (Bmem_evalUniB (.cons (Bmem_neg (Bmem_mul hm hd)) .nil) hy)
    exact Bmem_rw h (by simp [evalUniReal]; ring)
  have h106b := nat_ble_false h106
  by_cases h110 : idx ≤ 110
  · simp only [h102, h102b, h106, h106b, h110, Nat.ble_eq.mpr h110, ↓reduceIte, Bool.false_eq_true]
    have hk_cases : hcCompK (idx - 107) = 2 ∨ hcCompK (idx - 107) = 3 ∨ hcCompK (idx - 107) = 4 ∨ hcCompK (idx - 107) = 6 := by
      have : idx - 107 ≤ 3 := by omega
      interval_cases (idx - 107) <;> simp [hcCompK]
    have hk1 : 1 ≤ hcCompK (idx - 107) := by rcases hk_cases with h | h | h | h <;> omega
    have he := Bmem_hcExpB hbp hk1
    have hm := (secLinB_sound hbp (Bmem_rpow01Ball (Bmem_scalePow2_half (Bmem_add Bmem_one hbp.bLoB_ok)) he)
      (Bmem_rpow01Ball (Bmem_scalePow2_half (Bmem_add Bmem_one hbp.bHiB_ok)) he)).1
    have hF := Bmem_hcUVPolyF (hcCompK (idx - 107)) false ha hb
    rw [evalBiReal_hcUVPolyFR_v _ hk_cases] at hF
    have h := Bmem_evalB_mk ha hb hF Bmem_evalUniB_nil Bmem_evalUniB_nil
      (Bmem_evalUniB (.cons (Bmem_neg (Bmem_mul hm hd)) .nil) hy)
    exact Bmem_rw h (by simp [evalUniReal]; ring)
  have h110b := nat_ble_false h110
  simp only [h102, h102b, h106, h106b, h110, h110b, h114, ↓reduceIte, Bool.false_eq_true]
  have hk_cases : hcFullK (idx - 111) = 3 ∨ hcFullK (idx - 111) = 4 ∨ hcFullK (idx - 111) = 6 ∨ hcFullK (idx - 111) = 8 := by
    have : idx - 111 ≤ 3 := by omega
    interval_cases (idx - 111) <;> simp [hcFullK]
  have hF := Bmem_hcFPolyF (hcFullK (idx - 111)) hr0 ha hb
  rw [evalBiReal_hcFPolyFR _ hk_cases] at hF
  have h := Bmem_evalB_mk (yB := yB) ha hb hF Bmem_evalUniB_nil Bmem_evalUniB_nil Bmem_evalUniB_nil
  exact Bmem_rw h (by dsimp only; ring)

/-- **Ball96 Soundness of `evalRowPoly`** at `(a, b, y)` for every active allowed row `idx ∈ 0..114`! -/
theorem evalRowPoly_sound {bp : BoxParams} {r β v a b y : ℝ} {idx : ℕ} (st : SrcState)
    {aB bB yB : B} (hbp : bp.Sound r β v) (hallow : isRowAllowed bp idx = true)
    (ha : Bmem aB a) (hb : Bmem bB b) (hy : Bmem yB y) :
    Bmem ((evalRowPoly bp idx st).evalB aB bB yB)
      (rowPolyReal bp idx (ratReal bp.r0) st.cReal st.dReal a b y) := by
  obtain ⟨hle114, ⟨hn38, hn39, hn6775, hn97, hn98⟩, _, _⟩ := isRowAllowed_spec hallow
  by_cases h16 : idx ≤ 16
  · exact evalRowPoly_sound_0_16 st hbp hallow h16 ha hb hy
  by_cases h37 : idx ≤ 37
  · exact evalRowPoly_sound_17_37 st hbp hallow (by omega) h37 ha hb hy
  by_cases h66 : idx ≤ 66
  · exact evalRowPoly_sound_40_66 st hbp hallow (by omega) h66 ha hb hy
  by_cases h96 : idx ≤ 96
  · exact evalRowPoly_sound_76_96 st hbp hallow (by omega) h96 ha hb hy
  · exact evalRowPoly_sound_99_114 st hbp hallow (by omega) hle114 ha hb hy

end YuQ9.Cert.Base97Sound


