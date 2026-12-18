-- Prove2me | Definitions.hex_c2.hex_09.Def_YuQ9_Cert_FourierSoundCore
-- name    : YuQ9_Cert_FourierSoundCore
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-18T11:26:34.546785+00:00
-- url     : https://prove2.me/theorems/c209f63a-a2a6-54ab-809d-9a2d75e2bdb7
-- title:
--   YuQ9.Cert.FourierSoundCore: verbatim lift of upstream YuQ9/Cert/FourierSoundCore.lean
-- statement:
--   Verbatim lift of upstream browse/YuQ9/Cert/FourierSoundCore.lean (0 bytes) into its own platform card. The upstream import list is mapped one-for-one onto platform cards (Definitions.Def_*) and Mathlib module imports are kept as they are; the body is otherwise byte-identical to upstream: 115 public constants, 4 private. Absolute-value bars are left exactly as upstream wrote them, because no module in this card's import closure defines its own abs - the notation resolves to Mathlib's abs on a linear ordered additive commutative group, as it does upstream. Verified against the 1943-card live universe: zero constant-vs-constant collisions. Part of the YuQ9/Headline downstream lane.

import Mathlib
import Definitions.hex_a6.hex_7e.Def_YuQ9_Cert_Ball96ExtSound
import Definitions.hex_e8.hex_b2.Def_YuQ9_Cert_FourierEvalCore
import Definitions.hex_92.hex_57.Def_YuQ9_Fourier_BodyAux
import Definitions.hex_fa.hex_28.Def_YuQ9_Fourier_Cos2Pi
import Definitions.hex_07.hex_86.Def_YuQ9_Fourier_GaussianAux
import Definitions.hex_98.hex_2e.Def_YuQ9_Fourier_Khintchine
import Definitions.hex_b4.hex_01.Def_YuQ9_Fourier_S4Lagrange
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# `YuQ9.Cert.FourierSoundCore`: Core Soundness Lemmas for `FourierEvalCore`

Establishes real-number soundness (`Bmem`, `BUb`, `BLb`) of:
1. Exact rational `QPair` operations and predicates.
2. One-sided ball bounds `BUb`/`BLb`, `bestUb`/`maxUb`/`posPartB`, and constant enclosures.
3. Gaussian tail `iExpExactB`, `iExpAsymUb`, `iExpUb`, `iExpDiffUb` (`GaussianAux.I_exp_eq`).
4. Body integral `mBodyClosedB`, `iBodyPanelUb`, `iBodyUb5` (`BodyAux.body_poly_bound` + `M₁..M₃, R₁`).
5. `NEW_c` `gTildeB`, `gAbB`, `iExpTotAbUb`, `iBodyAbUb` (`NewCAux`).
6. `cos2pi` `cos2piPminB`, `cos2piGkPtB`, `cos2piGkPanelUb` (`Cos2Pi`).
7. `S_4`-Lagrange primitives `g2ptB`, `m1AntiderivB`, `r1TailB`, `psiKValB`, `psiKDerivB`,
   `psiKLobeMinLb`, `supLagrangePanelUb` (`S4Lagrange`).
-/

set_option autoImplicit false

namespace YuQ9.Cert.FourierSound

open Real MeasureTheory Set Finset
open YuHalf.Cert YuQ9.Cert.FourierEval YuQ9.Fourier

/-! ## 1. `QPair` Real Denotation & Exact Rational Comparison Soundness -/

/-- Exact real value of a `QPair = (n, d)`. -/
noncomputable def ratReal (q : QPair) : ℝ := (q.1 : ℝ) / (q.2 : ℝ)

lemma qOk_iff (q : QPair) : qOk q = true ↔ 0 < q.2 := by
  unfold qOk
  exact ⟨fun h => Nat.blt_eq.mp h, fun h => Nat.blt_eq.mpr h⟩

lemma qOk_pos_cast {q : QPair} (hq : qOk q = true) : (0 : ℝ) < (q.2 : ℝ) :=
  Nat.cast_pos.mpr ((qOk_iff q).mp hq)

lemma ratReal_zero : ratReal qZero = 0 := by unfold ratReal qZero; norm_num
lemma ratReal_one : ratReal qOne = 1 := by unfold ratReal qOne; norm_num
lemma qOk_zero : qOk qZero = true := by decide
lemma qOk_one : qOk qOne = true := by decide

lemma qLe_sound {a b : QPair} (h : qLe a b = true) :
    qOk a = true ∧ qOk b = true ∧ ratReal a ≤ ratReal b := by
  unfold qLe at h
  obtain ⟨hab, hle⟩ := band_eq_true_iff.mp h
  obtain ⟨ha, hb⟩ := band_eq_true_iff.mp hab
  refine ⟨ha, hb, ?_⟩
  have hda : (0 : ℝ) < (a.2 : ℝ) := qOk_pos_cast ha
  have hdb : (0 : ℝ) < (b.2 : ℝ) := qOk_pos_cast hb
  have hint : a.1 * Int.ofNat b.2 ≤ b.1 * Int.ofNat a.2 := by
    unfold intLe at hle; exact of_decide_eq_true hle
  have hcast : (a.1 : ℝ) * (b.2 : ℝ) ≤ (b.1 : ℝ) * (a.2 : ℝ) := by exact_mod_cast hint
  unfold ratReal
  rwa [div_le_div_iff₀ hda hdb]

lemma qLt_sound {a b : QPair} (h : qLt a b = true) :
    qOk a = true ∧ qOk b = true ∧ ratReal a < ratReal b := by
  unfold qLt at h
  obtain ⟨hab, hlt⟩ := band_eq_true_iff.mp h
  obtain ⟨ha, hb⟩ := band_eq_true_iff.mp hab
  refine ⟨ha, hb, ?_⟩
  have hda : (0 : ℝ) < (a.2 : ℝ) := qOk_pos_cast ha
  have hdb : (0 : ℝ) < (b.2 : ℝ) := qOk_pos_cast hb
  have hint : a.1 * Int.ofNat b.2 < b.1 * Int.ofNat a.2 := by
    unfold intLt at hlt; exact of_decide_eq_true hlt
  have hcast : (a.1 : ℝ) * (b.2 : ℝ) < (b.1 : ℝ) * (a.2 : ℝ) := by exact_mod_cast hint
  unfold ratReal
  rwa [div_lt_div_iff₀ hda hdb]

lemma qEq_sound {a b : QPair} (h : qEq a b = true) :
    qOk a = true ∧ qOk b = true ∧ ratReal a = ratReal b := by
  unfold qEq at h
  obtain ⟨hab, heq⟩ := band_eq_true_iff.mp h
  obtain ⟨ha, hb⟩ := band_eq_true_iff.mp hab
  refine ⟨ha, hb, ?_⟩
  have hda : (0 : ℝ) < (a.2 : ℝ) := qOk_pos_cast ha
  have hdb : (0 : ℝ) < (b.2 : ℝ) := qOk_pos_cast hb
  have hint : a.1 * Int.ofNat b.2 = b.1 * Int.ofNat a.2 := by
    unfold intEq at heq; exact of_decide_eq_true heq
  have hcast : (a.1 : ℝ) * (b.2 : ℝ) = (b.1 : ℝ) * (a.2 : ℝ) := by exact_mod_cast hint
  unfold ratReal
  rwa [div_eq_div_iff hda.ne' hdb.ne']

lemma qLe_complete {a b : QPair} (ha : qOk a = true) (hb : qOk b = true)
    (hle : ratReal a ≤ ratReal b) : qLe a b = true := by
  have hda : (0 : ℝ) < (a.2 : ℝ) := qOk_pos_cast ha
  have hdb : (0 : ℝ) < (b.2 : ℝ) := qOk_pos_cast hb
  unfold ratReal at hle
  rw [div_le_div_iff₀ hda hdb] at hle
  have hint : a.1 * Int.ofNat b.2 ≤ b.1 * Int.ofNat a.2 := by exact_mod_cast hle
  unfold qLe intLe
  rw [band_eq_true_iff, band_eq_true_iff]
  exact ⟨⟨ha, hb⟩, decide_eq_true hint⟩

lemma qLe_false_gt {a b : QPair} (ha : qOk a = true) (hb : qOk b = true)
    (h : qLe a b = false) : ratReal b < ratReal a := by
  by_contra hle; push Not at hle
  have := qLe_complete ha hb hle; rw [this] at h; cases h

lemma qLt_false_ge {a b : QPair} (ha : qOk a = true) (hb : qOk b = true)
    (h : qLt a b = false) : ratReal b ≤ ratReal a := by
  by_contra hlt; push Not at hlt
  have hda := qOk_pos_cast ha; have hdb := qOk_pos_cast hb
  unfold ratReal at hlt; rw [div_lt_div_iff₀ hda hdb] at hlt
  have hint : a.1 * Int.ofNat b.2 < b.1 * Int.ofNat a.2 := by exact_mod_cast hlt
  have htrue : qLt a b = true := by
    unfold qLt intLt
    rw [band_eq_true_iff, band_eq_true_iff]
    exact ⟨⟨ha, hb⟩, decide_eq_true hint⟩
  rw [htrue] at h; cases h

lemma qPos_sound {q : QPair} (h : qPos q = true) : qOk q = true ∧ 0 < ratReal q := by
  unfold qPos at h
  obtain ⟨hq, hlt⟩ := band_eq_true_iff.mp h
  refine ⟨hq, div_pos ?_ (qOk_pos_cast hq)⟩
  unfold intLt at hlt; exact_mod_cast of_decide_eq_true hlt

lemma qNonneg_sound {q : QPair} (h : qNonneg q = true) : qOk q = true ∧ 0 ≤ ratReal q := by
  unfold qNonneg at h
  obtain ⟨hq, hle⟩ := band_eq_true_iff.mp h
  refine ⟨hq, div_nonneg ?_ (qOk_pos_cast hq).le⟩
  unfold intLe at hle; exact_mod_cast of_decide_eq_true hle

lemma qOk_add {a b : QPair} (ha : qOk a = true) (hb : qOk b = true) :
    qOk (qAdd a b) = true := by
  rw [qOk_iff] at ha hb ⊢; exact Nat.mul_pos ha hb

lemma qOk_sub {a b : QPair} (ha : qOk a = true) (hb : qOk b = true) :
    qOk (qSub a b) = true := by
  rw [qOk_iff] at ha hb ⊢; exact Nat.mul_pos ha hb

lemma qOk_mul {a b : QPair} (ha : qOk a = true) (hb : qOk b = true) :
    qOk (qMul a b) = true := by
  rw [qOk_iff] at ha hb ⊢; exact Nat.mul_pos ha hb

lemma qOk_sq {a : QPair} (ha : qOk a = true) : qOk (qSq a) = true := qOk_mul ha ha

lemma qOk_min {a b : QPair} (ha : qOk a = true) (hb : qOk b = true) :
    qOk (qMin a b) = true := by
  unfold qMin; cases qLe a b <;> simp [bsel, ha, hb]

lemma qOk_max {a b : QPair} (ha : qOk a = true) (hb : qOk b = true) :
    qOk (qMax a b) = true := by
  unfold qMax; cases qLe a b <;> simp [bsel, ha, hb]

lemma ratReal_add {a b : QPair} (ha : qOk a = true) (hb : qOk b = true) :
    ratReal (qAdd a b) = ratReal a + ratReal b := by
  have hda := (qOk_pos_cast ha).ne'; have hdb := (qOk_pos_cast hb).ne'
  unfold ratReal qAdd; simp only [Int.ofNat_eq_natCast, Nat.mul_eq]; push_cast; field_simp [hda, hdb]

lemma ratReal_sub {a b : QPair} (ha : qOk a = true) (hb : qOk b = true) :
    ratReal (qSub a b) = ratReal a - ratReal b := by
  have hda := (qOk_pos_cast ha).ne'; have hdb := (qOk_pos_cast hb).ne'
  unfold ratReal qSub; simp only [Int.ofNat_eq_natCast, Nat.mul_eq]; push_cast; field_simp [hda, hdb]

lemma ratReal_mul (a b : QPair) : ratReal (qMul a b) = ratReal a * ratReal b := by
  unfold ratReal qMul; simp only [Nat.mul_eq]; push_cast; ring

lemma ratReal_sq (a : QPair) : ratReal (qSq a) = ratReal a ^ 2 := by
  unfold qSq; rw [ratReal_mul]; ring

lemma ratReal_neg (a : QPair) : ratReal (qNeg a) = -ratReal a := by
  unfold ratReal qNeg; push_cast; ring

lemma ratReal_min {a b : QPair} (ha : qOk a = true) (hb : qOk b = true) :
    ratReal (qMin a b) = min (ratReal a) (ratReal b) := by
  unfold qMin
  cases h : qLe a b
  · rw [bsel_false]; exact (min_eq_right (qLe_false_gt ha hb h).le).symm
  · rw [bsel_true]; exact (min_eq_left (qLe_sound h).2.2).symm

lemma ratReal_max {a b : QPair} (ha : qOk a = true) (hb : qOk b = true) :
    ratReal (qMax a b) = max (ratReal a) (ratReal b) := by
  unfold qMax
  cases h : qLe a b
  · rw [bsel_false]; exact (max_eq_left (qLe_false_gt ha hb h).le).symm
  · rw [bsel_true]; exact (max_eq_right (qLe_sound h).2.2).symm

lemma ratReal_div_pos {a b : QPair} (ha : qOk a = true) (hb : qPos b = true) :
    qOk (qDiv a b) = true ∧ ratReal (qDiv a b) = ratReal a / ratReal b := by
  obtain ⟨hbok, hbp⟩ := qPos_sound hb
  have hda : (0 : ℝ) < (a.2 : ℝ) := qOk_pos_cast ha
  have hdb : (0 : ℝ) < (b.2 : ℝ) := qOk_pos_cast hbok
  have hb1 : 0 < b.1 := by
    have : (0 : ℝ) < (b.1 : ℝ) := (div_pos_iff_of_pos_right hdb).mp hbp
    exact_mod_cast this
  have hnat : 0 < b.1.natAbs := Int.natAbs_pos.mpr (by omega)
  have habsZ : (b.1.natAbs : ℤ) = b.1 := Int.natAbs_of_nonneg (by omega)
  have habs : ((b.1.natAbs : ℕ) : ℝ) = (b.1 : ℝ) := by
    have : ((b.1.natAbs : ℤ) : ℝ) = (b.1 : ℝ) := by rw [habsZ]
    simpa using this
  unfold qDiv
  rw [if_pos hb1]
  refine ⟨by rw [qOk_iff]; exact Nat.mul_pos ((qOk_iff a).mp ha) hnat, ?_⟩
  unfold ratReal; simp only [Int.ofNat_eq_natCast, Nat.mul_eq]; push_cast; rw [habs]
  have hb1r : (b.1 : ℝ) ≠ 0 := by exact_mod_cast (by omega : b.1 ≠ 0)
  field_simp [hda.ne', hdb.ne', hb1r]

lemma Bmem_qToB (q : QPair) : Bmem (qToB q) (ratReal q) := by
  unfold qToB
  cases h : qOk q
  · simp only [bsel]; exact Bmem_false _
  · simp only [bsel]; exact Bmem_ofRat q.1 q.2

lemma qToB_ok_iff (q : QPair) : (qToB q).ok = true ↔ qOk q = true := by
  unfold qToB
  cases h : qOk q <;> simp [bsel, B.ofRat_ok]

/-! ## 2. One-Sided Ball Predicates (`BUb` / `BLb`) & Constant Enclosures -/

/-- Upper-bound ball predicate: whenever `a.ok = true`, `y ≤ a.ubOf`. -/
def BUb (a : B) (y : ℝ) : Prop := a.ok = true → y ≤ a.ubOf

/-- Lower-bound ball predicate: whenever `a.ok = true`, `a.lbOf ≤ y`. -/
def BLb (a : B) (y : ℝ) : Prop := a.ok = true → a.lbOf ≤ y

lemma B_lbOf_le_ubOf (a : B) : a.lbOf ≤ a.ubOf := by
  unfold B.lbOf B.ubOf B.rad
  have : (0 : ℝ) ≤ (a.R : ℝ) / 2 ^ 96 := by positivity
  linarith

lemma Bin_lbOf (a : B) : Bin a a.lbOf := (Bin_iff_Icc a a.lbOf).mpr ⟨le_rfl, B_lbOf_le_ubOf a⟩
lemma Bin_ubOf (a : B) : Bin a a.ubOf := (Bin_iff_Icc a a.ubOf).mpr ⟨B_lbOf_le_ubOf a, le_rfl⟩
lemma Bmem_lbOf (a : B) : Bmem a a.lbOf := Bmem_of_Bin (Bin_lbOf a)
lemma Bmem_ubOf (a : B) : Bmem a a.ubOf := Bmem_of_Bin (Bin_ubOf a)

lemma Bmem_half {a : B} {x : ℝ} (h : Bmem a x) : Bmem (B.scalePow2 a (-1)) (x / 2) := by
  have h1 := Bmem_scalePow2 h (-1)
  have heq : x * (2 : ℝ) ^ (-1 : ℤ) = x / 2 := by norm_num; ring
  rwa [heq] at h1

lemma Bmem_double {a : B} {x : ℝ} (h : Bmem a x) : Bmem (B.scalePow2 a 1) (2 * x) := by
  have h1 := Bmem_scalePow2 h 1
  have heq : x * (2 : ℝ) ^ (1 : ℤ) = 2 * x := by norm_num; ring
  rwa [heq] at h1

lemma Bmem_natCast (n : ℕ) : Bmem (B.ofInt (Int.ofNat n)) (n : ℝ) := by
  simpa using Bmem_ofInt (Int.ofNat n)

lemma BUb_of_Bmem {a : B} {y : ℝ} (h : Bmem a y) : BUb a y :=
  fun hok => ((Bin_iff_Icc a y).mp (h hok)).2

lemma BLb_of_Bmem {a : B} {y : ℝ} (h : Bmem a y) : BLb a y :=
  fun hok => ((Bin_iff_Icc a y).mp (h hok)).1

lemma BUb_mono {a : B} {x y : ℝ} (hxy : x ≤ y) (h : BUb a y) : BUb a x :=
  fun hok => hxy.trans (h hok)

lemma BLb_mono {a : B} {x y : ℝ} (hxy : x ≤ y) (h : BLb a x) : BLb a y :=
  fun hok => (h hok).trans hxy

lemma BUb_badB (y : ℝ) : BUb badB y := fun h => by cases h
lemma BLb_badB (y : ℝ) : BLb badB y := fun h => by cases h

lemma BUb_upperBall {a : B} {y : ℝ} (h : BUb a y) : BUb a.upperBall y := by
  intro hok
  rw [(B.upperBall_spec a).2.2]
  exact h hok

lemma BLb_lowerBall {a : B} {y : ℝ} (h : BLb a y) : BLb a.lowerBall y := by
  intro hok
  rw [(B.lowerBall_spec a).2.1]
  exact h hok

lemma BUb_bsel {c : Bool} {a b : B} {y : ℝ}
    (ht : c = true → BUb a y) (hf : c = false → BUb b y) : BUb (bsel c a b) y := by
  cases c <;> simp only [bsel]
  · exact hf rfl
  · exact ht rfl

lemma BLb_bsel {c : Bool} {a b : B} {y : ℝ}
    (ht : c = true → BLb a y) (hf : c = false → BLb b y) : BLb (bsel c a b) y := by
  cases c <;> simp only [bsel]
  · exact hf rfl
  · exact ht rfl

lemma B_le_ok {a b : B} (h : B.le a b = true) : a.ok = true ∧ b.ok = true :=
  band_eq_true_iff.mp (band_eq_true_iff.mp h).1

lemma B_lt_ok {a b : B} (h : B.lt a b = true) : a.ok = true ∧ b.ok = true :=
  band_eq_true_iff.mp (band_eq_true_iff.mp h).1

lemma B_pos_ok {a : B} (h : B.pos a = true) : a.ok = true ∧ 0 < a.lbOf :=
  ⟨(band_eq_true_iff.mp h).1, B.pos_sound h (Bmem_lbOf a)⟩

lemma B_nonneg_ok {a : B} (h : B.nonneg a = true) : a.ok = true ∧ 0 ≤ a.lbOf :=
  ⟨(band_eq_true_iff.mp h).1, B.nonneg_sound h (Bmem_lbOf a)⟩

lemma B_negPred_ok {a : B} (h : B.negPred a = true) : a.ok = true ∧ a.ubOf < 0 :=
  ⟨(B_lt_ok h).1, B.negPred_sound h (Bmem_ubOf a)⟩

lemma B_nonpos_ok {a : B} (h : B.nonpos a = true) : a.ok = true ∧ a.ubOf ≤ 0 :=
  ⟨(B_le_ok h).1, B.nonpos_sound h (Bmem_ubOf a)⟩

lemma B_le_ub_lb {a b : B} {x y : ℝ} (h : B.le a b = true)
    (hx : BUb a x) (hy : BLb b y) : x ≤ y := by
  obtain ⟨ha, hb⟩ := B_le_ok h
  exact (hx ha).trans ((B.le_sound h (Bmem_ubOf a) (Bmem_lbOf b)).trans (hy hb))

lemma B_lt_ub_lb {a b : B} {x y : ℝ} (h : B.lt a b = true)
    (hx : BUb a x) (hy : BLb b y) : x < y := by
  obtain ⟨ha, hb⟩ := B_lt_ok h
  exact (hx ha).trans_lt ((B.lt_sound h (Bmem_ubOf a) (Bmem_lbOf b)).trans_le (hy hb))

lemma B_add_ok_parts {a b : B} (h : (B.add a b).ok = true) : a.ok = true ∧ b.ok = true :=
  band_eq_true_iff.mp h

lemma B_sub_ok_parts {a b : B} (h : (B.sub a b).ok = true) : a.ok = true ∧ b.ok = true :=
  band_eq_true_iff.mp h

private lemma bsel_ok_const (c : Bool) (x y : B) (k : Bool) (hx : x.ok = k) (hy : y.ok = k) :
    (bsel c x y).ok = k := by cases c <;> simp [bsel, hx, hy]

private lemma fromNonnegBounds_ok' (lo hi : ℕ) (k : Bool) :
    (B.fromNonnegBounds lo hi k).ok = k := by
  unfold B.fromNonnegBounds; exact rfl

lemma B_mul_ok_parts {a b : B} (h : (B.mul a b).ok = true) : a.ok = true ∧ b.ok = true := by
  have hmk : ∀ (m r : ℕ) (k : Bool), (B.mk m r k).ok = k := fun _ _ _ => rfl
  have h1 : ∀ k, (B.mulR a b k).ok = k := fun k => by
    unfold B.mulR; exact hmk _ _ k
  have h2 : ∀ k, (B.mulNonnegR a b k).ok = k := fun k => by
    unfold B.mulNonnegR
    exact bsel_ok_const _ _ _ k (hmk _ _ k) (fromNonnegBounds_ok' _ _ k)
  unfold B.mul at h
  rw [bsel_ok_const _ _ _ (band a.ok b.ok) (h2 _) (h1 _)] at h
  exact band_eq_true_iff.mp h

lemma B_div_ok_parts {a b : B} (h : (B.div a b).ok = true) : a.ok = true ∧ b.ok = true := by
  have ⟨h1, h2⟩ := B_mul_ok_parts h
  exact ⟨h1, (band_eq_true_iff.mp h2).1⟩

lemma B_max_ok_parts {a b : B} (h : (B.max a b).ok = true) : a.ok = true ∧ b.ok = true :=
  band_eq_true_iff.mp h

lemma B_min_ok_parts {a b : B} (h : (B.min a b).ok = true) : a.ok = true ∧ b.ok = true :=
  band_eq_true_iff.mp h

lemma B_inv_pos_of_ok {a : B} (h : (B.inv a).ok = true) {x : ℝ} (hx : Bmem a x) : x ≠ 0 := by
  unfold B.inv at h
  obtain ⟨ha, hv⟩ := band_eq_true_iff.mp h
  exact ne_zero_of_invV hv (hx ha)

lemma BUb_add {a b : B} {x y : ℝ} (ha : BUb a x) (hb : BUb b y) : BUb (B.add a b) (x + y) := by
  intro hok
  obtain ⟨hao, hbo⟩ := B_add_ok_parts hok
  have h1 := ((Bin_iff_Icc (B.add a b) (a.ubOf + b.ubOf)).mp (Bmem_add (Bmem_ubOf a) (Bmem_ubOf b) hok)).2
  linarith [ha hao, hb hbo]

lemma BLb_add {a b : B} {x y : ℝ} (ha : BLb a x) (hb : BLb b y) : BLb (B.add a b) (x + y) := by
  intro hok
  obtain ⟨hao, hbo⟩ := B_add_ok_parts hok
  have h1 := ((Bin_iff_Icc (B.add a b) (a.lbOf + b.lbOf)).mp (Bmem_add (Bmem_lbOf a) (Bmem_lbOf b) hok)).1
  linarith [ha hao, hb hbo]

lemma BUb_sub {a b : B} {x y : ℝ} (ha : BUb a x) (hb : BLb b y) : BUb (B.sub a b) (x - y) := by
  intro hok
  obtain ⟨hao, hbo⟩ := B_sub_ok_parts hok
  have h1 := ((Bin_iff_Icc (B.sub a b) (a.ubOf - b.lbOf)).mp (Bmem_sub (Bmem_ubOf a) (Bmem_lbOf b) hok)).2
  linarith [ha hao, hb hbo]

lemma BLb_sub {a b : B} {x y : ℝ} (ha : BLb a x) (hb : BUb b y) : BLb (B.sub a b) (x - y) := by
  intro hok
  obtain ⟨hao, hbo⟩ := B_sub_ok_parts hok
  have h1 := ((Bin_iff_Icc (B.sub a b) (a.lbOf - b.ubOf)).mp (Bmem_sub (Bmem_lbOf a) (Bmem_ubOf b) hok)).1
  linarith [ha hao, hb hbo]

lemma BUb_mul_nonneg {a b : B} {x y : ℝ} (hx0 : 0 ≤ x) (hy0 : 0 ≤ y)
    (ha : BUb a x) (hb : BUb b y) : BUb (B.mul a b) (x * y) := by
  intro hok
  obtain ⟨hao, hbo⟩ := B_mul_ok_parts hok
  have h1 := ((Bin_iff_Icc (B.mul a b) (a.ubOf * b.ubOf)).mp (Bmem_mul (Bmem_ubOf a) (Bmem_ubOf b) hok)).2
  exact (mul_le_mul (ha hao) (hb hbo) hy0 (hx0.trans (ha hao))).trans h1

lemma BUb_div_pos {a b : B} {x y : ℝ} (hx0 : 0 ≤ x) (hy0 : 0 < y)
    (ha : BUb a x) (hb : BLb b y) (hbl : 0 < b.lbOf) : BUb (B.div a b) (x / y) := by
  intro hok
  obtain ⟨hao, hbo⟩ := B_div_ok_parts hok
  have h1 := ((Bin_iff_Icc (B.div a b) (a.ubOf / b.lbOf)).mp (Bmem_div (Bmem_ubOf a) (Bmem_lbOf b) hok)).2
  have hdiv : x / y ≤ a.ubOf / b.lbOf := by
    calc x / y ≤ a.ubOf / y := div_le_div_of_nonneg_right (ha hao) hy0.le
      _ ≤ a.ubOf / b.lbOf := div_le_div_of_nonneg_left (hx0.trans (ha hao)) hbl (hb hbo)
  exact hdiv.trans h1

lemma BUb_bestUb {a b : B} {y : ℝ} (ha : BUb a y) (hb : BUb b y) : BUb (bestUb a b) y := by
  unfold bestUb
  cases haok : a.ok
  · rw [bsel_false]; exact BUb_upperBall hb
  · rw [bsel_true]
    cases hbok : b.ok
    · rw [bsel_false]; exact BUb_upperBall ha
    · rw [bsel_true]
      cases Nat.blt (Nat.add a.M a.R) (Nat.add b.M b.R)
      · exact BUb_upperBall hb
      · exact BUb_upperBall ha

lemma BUb_maxUb {a b : B} {x y : ℝ} (ha : BUb a x) (hb : BUb b y) :
    BUb (maxUb a b) (max x y) := by
  intro hok
  unfold maxUb at hok ⊢
  obtain ⟨hao, hbo⟩ := B_max_ok_parts hok
  have h1 := ((Bin_iff_Icc (B.max a b) (max a.ubOf b.ubOf)).mp
    (Bmem_max (Bmem_ubOf a) (Bmem_ubOf b) hok)).2
  rw [(B.upperBall_spec (B.max a b)).2.2]
  exact (max_le_max (ha hao) (hb hbo)).trans h1

lemma BUb_posPartB {a : B} {y : ℝ} (ha : BUb a y) : BUb (posPartB a) (max y 0) := by
  intro hok
  unfold posPartB at hok ⊢
  obtain ⟨hao, _⟩ := B_max_ok_parts hok
  have h1 := ((Bin_iff_Icc (B.max a B.zero) (max a.ubOf 0)).mp
    (Bmem_max (Bmem_ubOf a) Bmem_zero hok)).2
  exact (max_le_max (ha hao) le_rfl).trans h1

lemma Bmem_posPartB {a : B} {x : ℝ} (h : Bmem a x) : Bmem (posPartB a) (max x 0) :=
  Bmem_max h Bmem_zero

lemma posPartB_ubOf_nonneg (a : B) (hok : (posPartB a).ok = true) : 0 ≤ (posPartB a).ubOf := by
  have h1 := ((Bin_iff_Icc (B.max a B.zero) (max a.ubOf 0)).mp
    (Bmem_max (Bmem_ubOf a) Bmem_zero hok)).2
  exact (le_max_right _ _).trans h1

lemma Bmem_twoOverPiB : Bmem twoOverPiB (2 / Real.pi) :=
  Bmem_div Bmem_two Bmem_piBall

lemma Bmem_sqrt2PiB : Bmem sqrt2PiB (Real.sqrt (2 * Real.pi)) := by
  unfold sqrt2PiB
  have h := Bmem_mul Bmem_sqrt2Ball Bmem_sqrtPiBall
  rwa [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)] at h

lemma Bmem_invSqrt2PiB : Bmem invSqrt2PiB (1 / Real.sqrt (2 * Real.pi)) := by
  unfold invSqrt2PiB
  simpa [one_div] using Bmem_inv Bmem_sqrt2PiB

lemma Bmem_sqrtPiDiv2B : Bmem sqrtPiDiv2B (Real.sqrt (Real.pi / 2)) := by
  unfold sqrtPiDiv2B
  have h := Bmem_div Bmem_sqrtPiBall Bmem_sqrt2Ball
  rwa [← Real.sqrt_div Real.pi_pos.le] at h

lemma Bmem_piSqB : Bmem piSqB (Real.pi ^ 2) := Bmem_sq Bmem_piBall
lemma Bmem_twoPiSqB : Bmem twoPiSqB (2 * Real.pi ^ 2) := Bmem_double Bmem_piSqB

lemma Bmem_piCubeB : Bmem piCubeB (Real.pi ^ 3) := by
  unfold piCubeB
  have h := Bmem_mul Bmem_piSqB Bmem_piBall
  rwa [show Real.pi ^ 2 * Real.pi = Real.pi ^ 3 by ring] at h

lemma Bmem_inv12B : Bmem inv12B (1 / 12 : ℝ) := by
  have h := Bmem_ofRat 1 12
  rw [show ((1 : ℤ) : ℝ) / ((12 : ℕ) : ℝ) = (1 / 12 : ℝ) by norm_num] at h
  exact h

lemma Bmem_inv45B : Bmem inv45B (1 / 45 : ℝ) := by
  have h := Bmem_ofRat 1 45
  rw [show ((1 : ℤ) : ℝ) / ((45 : ℕ) : ℝ) = (1 / 45 : ℝ) by norm_num] at h
  exact h

lemma Bmem_inv15B : Bmem inv15B (1 / 15 : ℝ) := by
  have h := Bmem_ofRat 1 15
  rw [show ((1 : ℤ) : ℝ) / ((15 : ℕ) : ℝ) = (1 / 15 : ℝ) by norm_num] at h
  exact h

lemma Bmem_c4BodyB : Bmem c4BodyB (43 / 10000 : ℝ) := by
  have h := Bmem_ofRat 43 10000
  rw [show ((43 : ℤ) : ℝ) / ((10000 : ℕ) : ℝ) = (43 / 10000 : ℝ) by norm_num] at h
  exact h

lemma Bmem_c4Body15B : Bmem c4Body15B (15 * 43 / 10000 : ℝ) := by
  have h := Bmem_ofRat 645 10000
  rw [show ((645 : ℤ) : ℝ) / ((10000 : ℕ) : ℝ) = (15 * 43 / 10000 : ℝ) by norm_num] at h
  exact h

/-- Constant upper bound `C_max = 1/12 + (π/2)²/45 + (43/10000) (π/2)⁴`. -/
noncomputable def cMaxBodyReal : ℝ :=
  1 / 12 + (Real.pi / 2) ^ 2 / 45 + (43 / 10000 : ℝ) * (Real.pi / 2) ^ 4

lemma cMaxBodyReal_pos : 0 < cMaxBodyReal := by
  unfold cMaxBodyReal; positivity

lemma Bmem_cMaxBodyB : Bmem cMaxBodyB cMaxBodyReal := by
  unfold cMaxBodyB cMaxBodyReal
  rw [B.withStrict_eq]
  have hh2 := Bmem_sq Bmem_halfPiBall
  have h4 : Bmem (B.sq (B.sq B.halfPiBall)) ((Real.pi / 2) ^ 4) := by
    have := Bmem_sq hh2
    rwa [show ((Real.pi / 2) ^ 2) ^ 2 = (Real.pi / 2) ^ 4 by ring] at this
  have h2 := Bmem_mul hh2 Bmem_inv45B
  rw [show (Real.pi / 2) ^ 2 * (1 / 45 : ℝ) = (Real.pi / 2) ^ 2 / 45 by ring] at h2
  have h3 := Bmem_mul Bmem_c4BodyB h4
  have hadd := Bmem_add Bmem_inv12B (Bmem_add h2 h3)
  simpa [add_assoc] using hadd

lemma Bmem_q15_4B : Bmem q15_4B (15 / 4 : ℝ) := by
  have h := Bmem_ofRat 15 4
  rw [show ((15 : ℤ) : ℝ) / ((4 : ℕ) : ℝ) = (15 / 4 : ℝ) by norm_num] at h; exact h
lemma Bmem_q5_2B : Bmem q5_2B (5 / 2 : ℝ) := by
  have h := Bmem_ofRat 5 2
  rw [show ((5 : ℤ) : ℝ) / ((2 : ℕ) : ℝ) = (5 / 2 : ℝ) by norm_num] at h; exact h
lemma Bmem_q3_5B : Bmem q3_5B (3 / 5 : ℝ) := by
  have h := Bmem_ofRat 3 5
  rw [show ((3 : ℤ) : ℝ) / ((5 : ℕ) : ℝ) = (3 / 5 : ℝ) by norm_num] at h; exact h
lemma Bmem_q3_4B : Bmem q3_4B (3 / 4 : ℝ) := by
  have h := Bmem_ofRat 3 4
  rw [show ((3 : ℤ) : ℝ) / ((4 : ℕ) : ℝ) = (3 / 4 : ℝ) by norm_num] at h; exact h

/-! ## 3. Gaussian Tail `I_exp(T, α)` Soundness -/

lemma I_exp_nonneg {T α : ℝ} (_hT : 0 < T) : 0 ≤ I_exp T α := by
  unfold I_exp
  refine mul_nonneg (by positivity) (setIntegral_nonneg measurableSet_Ioi fun t ht => ?_)
  exact div_nonneg (Real.exp_pos _).le (sq_nonneg t)

lemma I_exp_antitone_left {T₁ T₂ α : ℝ} (hT₁ : 0 < T₁) (h12 : T₁ ≤ T₂) (hα : 0 < α) :
    I_exp T₂ α ≤ I_exp T₁ α := by
  unfold I_exp
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact setIntegral_mono_set (integrableOn_exp_div_sq hT₁ hα)
    (Filter.Eventually.of_forall fun t => div_nonneg (Real.exp_pos _).le (sq_nonneg t))
    (Filter.Eventually.of_forall (Ioi_subset_Ioi h12))

lemma I_exp_antitone_right {T α₁ α₂ : ℝ} (hT : 0 < T) (hα₁ : 0 < α₁) (h12 : α₁ ≤ α₂) :
    I_exp T α₂ ≤ I_exp T α₁ := by
  unfold I_exp
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hα₂ : 0 < α₂ := hα₁.trans_le h12
  refine setIntegral_mono_on (integrableOn_exp_div_sq hT hα₂) (integrableOn_exp_div_sq hT hα₁)
    measurableSet_Ioi fun t _ => ?_
  refine div_le_div_of_nonneg_right (Real.exp_le_exp.mpr ?_) (sq_nonneg t)
  nlinarith [sq_nonneg t]

lemma I_exp_le_asym {T α : ℝ} (hT : 0 < T) (hα : 0 < α) :
    I_exp T α ≤ (2 / Real.pi) * (Real.exp (-(α * T ^ 2) / 2) / (α * T ^ 3)) := by
  unfold I_exp
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have htail_int : IntegrableOn (fun t : ℝ => (1 / T ^ 3) * (t * Real.exp (-(α * t ^ 2) / 2)))
      (Ioi T) volume := by
    have h1 : Integrable (fun t : ℝ => t * Real.exp (-(α * t ^ 2) / 2)) :=
      (integrable_pow_mul_exp_neg_mul_sq 1 (b := α / 2) (by positivity)).congr
        (Filter.Eventually.of_forall fun t => by dsimp only; rw [pow_one]; congr 2; ring)
    exact (h1.const_mul (1 / T ^ 3)).integrableOn
  have hmono : ∫ t in Ioi T, Real.exp (-(α * t ^ 2) / 2) / t ^ 2 ≤
      ∫ t in Ioi T, (1 / T ^ 3) * (t * Real.exp (-(α * t ^ 2) / 2)) := by
    refine setIntegral_mono_on (integrableOn_exp_div_sq hT hα) htail_int measurableSet_Ioi fun t ht => ?_
    have ht0 : 0 < t := hT.trans ht
    have hcube : T ^ 3 ≤ t ^ 3 := pow_le_pow_left₀ hT.le ht.le 3
    calc Real.exp (-(α * t ^ 2) / 2) / t ^ 2
        = t * Real.exp (-(α * t ^ 2) / 2) / t ^ 3 := by field_simp [ht0.ne']
      _ ≤ t * Real.exp (-(α * t ^ 2) / 2) / T ^ 3 :=
          div_le_div_of_nonneg_left (mul_nonneg ht0.le (Real.exp_pos _).le) (pow_pos hT 3) hcube
      _ = (1 / T ^ 3) * (t * Real.exp (-(α * t ^ 2) / 2)) := by ring
  have hval : ∫ t in Ioi T, t * Real.exp (-(α * t ^ 2) / 2) =
      Real.exp (-(α * T ^ 2) / 2) / α := by
    let F : ℝ → ℝ := fun t => -Real.exp (-(α * t ^ 2) / 2) / α
    have hF' : ∀ t ∈ Ici T, HasDerivAt F (t * Real.exp (-(α * t ^ 2) / 2)) t := by
      intro t _
      have harg : HasDerivAt (fun x : ℝ => -(α * x ^ 2) / 2) (-(α * t)) t := by
        have := ((hasDerivAt_pow 2 t).const_mul α).neg.div_const 2
        exact this.congr_deriv (by simp; ring)
      exact (((Real.hasDerivAt_exp _).comp t harg).neg.div_const α).congr_deriv
        (by field_simp [hα.ne'])
    have htend : Filter.Tendsto F Filter.atTop (nhds 0) := by
      have harg : Filter.Tendsto (fun t : ℝ => -(α * t ^ 2) / 2) Filter.atTop Filter.atBot := by
        have hsq : Filter.Tendsto (fun t : ℝ => t ^ 2) Filter.atTop Filter.atTop :=
          Filter.tendsto_pow_atTop (by norm_num : 2 ≠ 0)
        have hm := Filter.Tendsto.const_mul_atTop (show (0 : ℝ) < α / 2 by positivity) hsq
        have hneg := Filter.tendsto_neg_atTop_atBot.comp hm
        exact hneg.congr fun t => by dsimp only [Function.comp_apply]; ring
      have hexp := Real.tendsto_exp_atBot.comp harg
      simpa [F] using (hexp.neg.div_const α)
    have h1 := integral_Ioi_of_hasDerivAt_of_tendsto' hF'
      (((integrable_pow_mul_exp_neg_mul_sq 1 (b := α / 2) (by positivity)).congr
        (Filter.Eventually.of_forall fun t => by dsimp only; rw [pow_one]; congr 2; ring)).integrableOn)
      htend
    have h1' : ∫ x in Ioi T, x * Real.exp (-(α * x ^ 2) / 2) = 0 - F T := h1
    rw [h1']; dsimp only [F]; ring
  rw [integral_const_mul, hval] at hmono
  calc ∫ t in Ioi T, Real.exp (-(α * t ^ 2) / 2) / t ^ 2
      ≤ (1 / T ^ 3) * (Real.exp (-(α * T ^ 2) / 2) / α) := hmono
    _ = Real.exp (-(α * T ^ 2) / 2) / (α * T ^ 3) := by ring

theorem Bmem_iExpExactB {tB aB : B} {T α : ℝ} (hT : Bmem tB T) (hα : Bmem aB α) :
    Bmem (iExpExactB tB aB) (I_exp T α) := by
  unfold iExpExactB
  cases hcond : band (B.pos tB) (B.pos aB) <;> simp only [bsel]
  · exact Bmem_false _
  · obtain ⟨hpt, hpa⟩ := band_eq_true_iff.mp hcond
    have hTpos : 0 < T := B.pos_sound hpt hT
    have hαpos : 0 < α := B.pos_sound hpa hα
    rw [I_exp_eq hTpos hαpos]
    simp only [B.withStrict_eq]
    have hhalf := Bmem_half hα
    have hsa := Bmem_sqrt hhalf
    have hsT := Bmem_mul hsa hT
    have hsq := Bmem_neg (Bmem_sq hsT)
    have hsq_eq : -((Real.sqrt (α / 2) * T) ^ 2) = -(α * T ^ 2) / 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ α / 2)]; ring
    rw [hsq_eq] at hsq
    have hE := Bmem_exp hsq
    have hpi := Bmem_sqrt (Bmem_mul Bmem_piBall hhalf)
    have hpi_eq : Real.pi * (α / 2) = Real.pi * α / 2 := by ring
    rw [hpi_eq] at hpi
    exact Bmem_mul Bmem_twoOverPiB
      (Bmem_sub (Bmem_div hE hT) (Bmem_mul hpi (Bmem_erfc hsT)))

theorem BUb_iExpAsymUb {tB aB : B} {T α : ℝ} (hT : Bmem tB T) (hα : Bmem aB α) :
    BUb (iExpAsymUb tB aB) (I_exp T α) := by
  unfold iExpAsymUb
  cases hcond : band (B.pos tB) (B.pos aB) <;> simp only [bsel]
  · exact BUb_badB _
  · obtain ⟨hpt, hpa⟩ := band_eq_true_iff.mp hcond
    have hTpos : 0 < T := B.pos_sound hpt hT
    have hαpos : 0 < α := B.pos_sound hpa hα
    simp only [B.withStrict_eq]
    have hmul : Bmem (B.scalePow2 (B.mul aB (B.sq tB)) (-1)) (α * T ^ 2 / 2) :=
      Bmem_half (Bmem_mul hα (Bmem_sq hT))
    have hneg : Bmem (B.neg (B.scalePow2 (B.mul aB (B.sq tB)) (-1))) (-(α * T ^ 2) / 2) := by
      have h := Bmem_neg hmul; rwa [show -(α * T ^ 2 / 2) = -(α * T ^ 2) / 2 by ring] at h
    have he := Bmem_exp hneg
    have hval := Bmem_mul Bmem_twoOverPiB (Bmem_div he (Bmem_mul hα (Bmem_powNat hT 3)))
    exact BUb_mono (I_exp_le_asym hTpos hαpos) (BUb_of_Bmem hval)

/-- Outward soundness of `iExpUb`: `tB ≤ T` (`BLb`) and `aB ≤ α` (`BLb`) suffices! -/
theorem BUb_iExpUb_lb {tB aB : B} {T α : ℝ} (hT : BLb tB T) (hα : BLb aB α) :
    BUb (iExpUb tB aB) (I_exp T α) := by
  unfold iExpUb
  cases hcond : band (B.pos tB) (B.pos aB) <;> simp only [bsel]
  · exact BUb_badB _
  · obtain ⟨hpt, hpa⟩ := band_eq_true_iff.mp hcond
    obtain ⟨htok, htpos⟩ := B_pos_ok hpt
    obtain ⟨haok, hapos⟩ := B_pos_ok hpa
    simp only [B.withStrict_eq]
    have h1 := Bmem_iExpExactB (Bmem_lowerBall_lbOf tB) (Bmem_lowerBall_lbOf aB)
    have h2 := BUb_iExpAsymUb (Bmem_lowerBall_lbOf tB) (Bmem_lowerBall_lbOf aB)
    have hbest : BUb (bestUb (iExpExactB tB.lowerBall aB.lowerBall) (iExpAsymUb tB.lowerBall aB.lowerBall))
        (I_exp tB.lbOf aB.lbOf) :=
      BUb_bestUb (BUb_of_Bmem h1) h2
    have hmono : I_exp T α ≤ I_exp tB.lbOf aB.lbOf :=
      (I_exp_antitone_left htpos (hT htok) (hapos.trans_le (hα haok))).trans
        (I_exp_antitone_right htpos hapos (hα haok))
    have hle_max : I_exp T α ≤ max (I_exp tB.lbOf aB.lbOf) 0 := hmono.trans (le_max_left _ _)
    exact BUb_mono hle_max (BUb_posPartB hbest)

theorem BUb_iExpUb {tB aB : B} {T α : ℝ} (hT : Bmem tB T) (hα : Bmem aB α) :
    BUb (iExpUb tB aB) (I_exp T α) :=
  BUb_iExpUb_lb (BLb_of_Bmem hT) (BLb_of_Bmem hα)

lemma I_exp_sub_le_rect {ta tb α : ℝ} (hta : 0 < ta) (hab : ta ≤ tb) (hα : 0 < α) :
    I_exp ta α - I_exp tb α ≤ (2 / Real.pi) * ((tb - ta) * Real.exp (-(α * ta ^ 2) / 2) / ta ^ 2) := by
  have htb : 0 < tb := hta.trans_le hab
  have hdiff : (∫ t in Ioi ta, Real.exp (-(α * t ^ 2) / 2) / t ^ 2) -
      (∫ t in Ioi tb, Real.exp (-(α * t ^ 2) / 2) / t ^ 2) =
      ∫ t in Ioc ta tb, Real.exp (-(α * t ^ 2) / 2) / t ^ 2 := by
    have hunion : Ioc ta tb ∪ Ioi tb = Ioi ta := Set.Ioc_union_Ioi_eq_Ioi hab
    have hdisj : Disjoint (Ioc ta tb) (Ioi tb) := Set.Ioc_disjoint_Ioi_same
    have hint := integrableOn_exp_div_sq hta hα
    have hsum := setIntegral_union hdisj measurableSet_Ioi
      (hint.mono_set (hunion ▸ Set.subset_union_left))
      (hint.mono_set (hunion ▸ Set.subset_union_right))
    rw [hunion] at hsum
    linarith [hsum]
  unfold I_exp
  calc (2 / Real.pi) * (∫ t in Ioi ta, Real.exp (-(α * t ^ 2) / 2) / t ^ 2) -
        (2 / Real.pi) * (∫ t in Ioi tb, Real.exp (-(α * t ^ 2) / 2) / t ^ 2)
      = (2 / Real.pi) * ((∫ t in Ioi ta, Real.exp (-(α * t ^ 2) / 2) / t ^ 2) -
          (∫ t in Ioi tb, Real.exp (-(α * t ^ 2) / 2) / t ^ 2)) := by ring
    _ = (2 / Real.pi) * ∫ t in Ioc ta tb, Real.exp (-(α * t ^ 2) / 2) / t ^ 2 := by rw [hdiff]
    _ ≤ (2 / Real.pi) * ((tb - ta) * Real.exp (-(α * ta ^ 2) / 2) / ta ^ 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have hconst : IntegrableOn (fun _ : ℝ => Real.exp (-(α * ta ^ 2) / 2) / ta ^ 2)
            (Ioc ta tb) volume :=
          integrableOn_const (hs := measure_Ioc_lt_top.ne)
        have hle : ∫ t in Ioc ta tb, Real.exp (-(α * t ^ 2) / 2) / t ^ 2 ≤
            ∫ _ in Ioc ta tb, Real.exp (-(α * ta ^ 2) / 2) / ta ^ 2 := by
          refine setIntegral_mono_on ((integrableOn_exp_div_sq hta hα).mono_set Ioc_subset_Ioi_self)
            hconst measurableSet_Ioc fun t ht => ?_
          have h1 : Real.exp (-(α * t ^ 2) / 2) ≤ Real.exp (-(α * ta ^ 2) / 2) := by
            apply Real.exp_le_exp.mpr
            have hsq : ta ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hta.le ht.1.le 2
            nlinarith [hα, hsq]
          calc Real.exp (-(α * t ^ 2) / 2) / t ^ 2
              ≤ Real.exp (-(α * ta ^ 2) / 2) / t ^ 2 := div_le_div_of_nonneg_right h1 (sq_nonneg t)
            _ ≤ Real.exp (-(α * ta ^ 2) / 2) / ta ^ 2 :=
                div_le_div_of_nonneg_left (Real.exp_pos _).le (sq_pos_of_pos hta)
                  (pow_le_pow_left₀ hta.le ht.1.le 2)
        have hconst_val : ∫ _ in Ioc ta tb, Real.exp (-(α * ta ^ 2) / 2) / ta ^ 2 =
            (tb - ta) * (Real.exp (-(α * ta ^ 2) / 2) / ta ^ 2) := by
          rw [setIntegral_const, smul_eq_mul, MeasureTheory.Measure.real_def, Real.volume_Ioc,
            ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
        rw [hconst_val] at hle
        exact hle.trans_eq (by ring)

theorem BUb_iExpDiffUb {taB tbB aB : B} {ta tb α : ℝ}
    (hta : Bmem taB ta) (htb : Bmem tbB tb) (hα : Bmem aB α) :
    BUb (iExpDiffUb taB tbB aB) (I_exp ta α - I_exp tb α) := by
  unfold iExpDiffUb
  cases hcond : band (band (B.pos taB) (B.le taB tbB)) (B.pos aB) <;> simp only [bsel]
  · exact BUb_badB _
  · obtain ⟨h12, hpa⟩ := band_eq_true_iff.mp hcond
    obtain ⟨hpta, hle⟩ := band_eq_true_iff.mp h12
    have hta_pos : 0 < ta := B.pos_sound hpta hta
    have hab : ta ≤ tb := B.le_sound hle hta htb
    have htb_pos : 0 < tb := hta_pos.trans_le hab
    have hα_pos : 0 < α := B.pos_sound hpa hα
    simp only [B.withStrict_eq]
    have hd1 : BUb (B.sub (iExpExactB taB aB) (iExpExactB tbB aB)) (I_exp ta α - I_exp tb α) :=
      BUb_of_Bmem (Bmem_sub (Bmem_iExpExactB hta hα) (Bmem_iExpExactB htb hα))
    have hd2 : BUb (iExpUb taB aB) (I_exp ta α - I_exp tb α) :=
      BUb_mono (by linarith [I_exp_nonneg (α := α) htb_pos]) (BUb_iExpUb hta hα)
    have hExp : Bmem (B.exp (B.neg (B.scalePow2 (B.mul aB (B.sq taB)) (-1))))
        (Real.exp (-(α * ta ^ 2) / 2)) := by
      have h := Bmem_neg (Bmem_half (Bmem_mul hα (Bmem_sq hta)))
      rw [show -(α * ta ^ 2 / 2) = -(α * ta ^ 2) / 2 by ring] at h
      exact Bmem_exp h
    have hRect := Bmem_mul Bmem_twoOverPiB
      (Bmem_div (Bmem_mul (Bmem_sub htb hta) hExp) (Bmem_sq hta))
    have hd3 : BUb _ (I_exp ta α - I_exp tb α) :=
      BUb_mono (I_exp_sub_le_rect hta_pos hab hα_pos) (BUb_of_Bmem hRect)
    exact BUb_mono (le_max_left _ _) (BUb_posPartB (BUb_bestUb (BUb_bestUb hd1 hd2) hd3))

/-! ## 4. Truncated Gaussian Moments `M₁, M₂, M₃, R₁` & Body Integral `I_body(u; s) / u⁴` -/

lemma M_body_mono_u {u₁ u₂ s : ℝ} (hu₁ : 0 ≤ u₁) (h12 : u₁ ≤ u₂) :
    M_body u₁ s ≤ M_body u₂ s := by
  unfold M_body a0
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hα : 0 < 1 + s ^ 2 := by positivity
  have hu2 : u₁ ^ 2 ≤ u₂ ^ 2 := pow_le_pow_left₀ hu₁ h12 2
  have hu4 : u₁ ^ 4 ≤ u₂ ^ 4 := pow_le_pow_left₀ hu₁ h12 4
  have h1 : u₁ ^ 2 / (15 * (1 + s ^ 2)) ≤ u₂ ^ 2 / (15 * (1 + s ^ 2)) :=
    div_le_div_of_nonneg_right hu2 (by positivity)
  have h2 : (15 * 43 / 10000 : ℝ) * u₁ ^ 4 / (1 + s ^ 2) ^ 2 ≤
      (15 * 43 / 10000 : ℝ) * u₂ ^ 4 / (1 + s ^ 2) ^ 2 :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hu4 (by norm_num)) (by positivity)
  linarith

lemma M_body_antitone_s {u s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (h12 : s₁ ≤ s₂) :
    M_body u s₂ ≤ M_body u s₁ := by
  unfold M_body a0
  have ha1 : 0 < 1 + s₁ ^ 2 := by positivity
  have ha12 : 1 + s₁ ^ 2 ≤ 1 + s₂ ^ 2 := by nlinarith
  have hsq : Real.sqrt (1 + s₁ ^ 2) ≤ Real.sqrt (1 + s₂ ^ 2) := Real.sqrt_le_sqrt ha12
  have hpref : Real.sqrt (2 / Real.pi) / Real.sqrt (1 + s₂ ^ 2) ^ 3 ≤
      Real.sqrt (2 / Real.pi) / Real.sqrt (1 + s₁ ^ 2) ^ 3 :=
    div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (pow_pos (Real.sqrt_pos.mpr ha1) 3)
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) hsq 3)
  have hfac : 1 / 12 + u ^ 2 / (15 * (1 + s₂ ^ 2)) + (15 * 43 / 10000 : ℝ) * u ^ 4 / (1 + s₂ ^ 2) ^ 2 ≤
      1 / 12 + u ^ 2 / (15 * (1 + s₁ ^ 2)) + (15 * 43 / 10000 : ℝ) * u ^ 4 / (1 + s₁ ^ 2) ^ 2 := by
    have h1 : u ^ 2 / (15 * (1 + s₂ ^ 2)) ≤ u ^ 2 / (15 * (1 + s₁ ^ 2)) :=
      div_le_div_of_nonneg_left (sq_nonneg u) (by positivity) (by linarith)
    have h2 : (15 * 43 / 10000 : ℝ) * u ^ 4 / (1 + s₂ ^ 2) ^ 2 ≤
        (15 * 43 / 10000 : ℝ) * u ^ 4 / (1 + s₁ ^ 2) ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos ha1)
        (pow_le_pow_left₀ ha1.le ha12 2)
    linarith
  exact mul_le_mul hpref hfac (by positivity) (by positivity)

theorem Bmem_mBodyClosedB {uB sB : B} {u s : ℝ} (hu : Bmem uB u) (hs : Bmem sB s) :
    Bmem (mBodyClosedB uB sB) (M_body u s) := by
  unfold mBodyClosedB
  cases hcond : band (B.nonneg uB) (B.nonneg sB)
  · rw [bsel_false]; exact Bmem_false _
  · rw [bsel_true, B.withStrict_eq, B.withStrict_eq, B.withStrict_eq]
    have hsig2 := Bmem_add Bmem_one (Bmem_sq hs)
    have hsig := Bmem_sqrt hsig2
    have hu2 := Bmem_sq hu
    have hu4 : Bmem (B.sq (B.sq uB)) (u ^ 4) := by
      have h := Bmem_sq hu2
      rwa [show (u ^ 2) ^ 2 = u ^ 4 by ring] at h
    have hden : Bmem (B.mul (B.add B.one (B.sq sB)) (B.sqrt (B.add B.one (B.sq sB))))
        (Real.sqrt (1 + s ^ 2) ^ 3) := by
      have h := Bmem_mul hsig2 hsig
      have heq : (1 + s ^ 2) * Real.sqrt (1 + s ^ 2) = Real.sqrt (1 + s ^ 2) ^ 3 := by
        rw [show Real.sqrt (1 + s ^ 2) ^ 3 = Real.sqrt (1 + s ^ 2) ^ 2 * Real.sqrt (1 + s ^ 2) by ring,
          Real.sq_sqrt (by positivity : 0 ≤ 1 + s ^ 2)]
      rwa [heq] at h
    have h15 : Bmem (B.ofInt 15) (15 : ℝ) := by
      have h := Bmem_ofInt 15
      rwa [show ((15 : ℤ) : ℝ) = (15 : ℝ) by norm_num] at h
    have hp1 := Bmem_div hu2 (Bmem_mul h15 hsig2)
    have hp2 : Bmem (B.mul c4Body15B (B.div (B.sq (B.sq uB)) (B.sq (B.add B.one (B.sq sB)))))
        ((15 * 43 / 10000 : ℝ) * u ^ 4 / (1 + s ^ 2) ^ 2) := by
      have h := Bmem_mul Bmem_c4Body15B (Bmem_div hu4 (Bmem_sq hsig2))
      rwa [mul_div_assoc'] at h
    have hpref := Bmem_div Bmem_sqrt2DivPiBall hden
    have hsum := Bmem_add Bmem_inv12B (Bmem_add hp1 hp2)
    have hres := Bmem_mul hpref hsum
    have hval : (Real.sqrt (2 / Real.pi) / Real.sqrt (1 + s ^ 2) ^ 3) *
        (1 / 12 + (u ^ 2 / (15 * (1 + s ^ 2)) + (15 * 43 / 10000 : ℝ) * u ^ 4 / (1 + s ^ 2) ^ 2)) =
        M_body u s := by
      unfold M_body a0; ring
    rwa [hval] at hres

private lemma integral_Ioc_pow_step {α T : ℝ} (hα : 0 < α) (hT : 0 ≤ T) (k : ℕ) :
    ∫ t in Ioc 0 T, t ^ (k + 2) * Real.exp (-(α * t ^ 2) / 2) =
      ((k + 1 : ℝ) * (∫ t in Ioc 0 T, t ^ k * Real.exp (-(α * t ^ 2) / 2)) -
        T ^ (k + 1) * Real.exp (-(α * T ^ 2) / 2)) / α := by
  have hderiv : ∀ t : ℝ, HasDerivAt (fun x : ℝ => x ^ (k + 1) * Real.exp (-(α * x ^ 2) / 2))
      ((k + 1 : ℝ) * t ^ k * Real.exp (-(α * t ^ 2) / 2) -
        α * (t ^ (k + 2) * Real.exp (-(α * t ^ 2) / 2))) t := by
    intro t
    have h1 := hasDerivAt_pow (k + 1) t
    have harg : HasDerivAt (fun x : ℝ => -(α * x ^ 2) / 2) (-(α * t)) t := by
      have := ((hasDerivAt_pow 2 t).const_mul α).neg.div_const 2
      exact this.congr_deriv (by simp; ring)
    have h2 := (Real.hasDerivAt_exp _).comp t harg
    refine (h1.mul h2).congr_deriv ?_
    have hpow : t ^ (k + 2) = t ^ (k + 1) * t := by rw [pow_succ]
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one, add_tsub_cancel_right]
    rw [hpow]; ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hderiv t) (Continuous.intervalIntegrable (by fun_prop) 0 T)
  have h0 : (0 : ℝ) ^ (k + 1) * Real.exp (-(α * 0 ^ 2) / 2) = 0 := by simp
  rw [h0, sub_zero] at hftc
  have hsplit : ∫ t in (0 : ℝ)..T, ((k + 1 : ℝ) * t ^ k * Real.exp (-(α * t ^ 2) / 2) -
      α * (t ^ (k + 2) * Real.exp (-(α * t ^ 2) / 2))) =
      (k + 1 : ℝ) * (∫ t in Ioc 0 T, t ^ k * Real.exp (-(α * t ^ 2) / 2)) -
        α * (∫ t in Ioc 0 T, t ^ (k + 2) * Real.exp (-(α * t ^ 2) / 2)) := by
    rw [intervalIntegral.integral_sub
      (Continuous.intervalIntegrable (by fun_prop) 0 T)
      (Continuous.intervalIntegrable (by fun_prop) 0 T)]
    have ha : (fun t : ℝ => (k + 1 : ℝ) * t ^ k * Real.exp (-(α * t ^ 2) / 2)) =
        fun t => (k + 1 : ℝ) * (t ^ k * Real.exp (-(α * t ^ 2) / 2)) := funext fun t => by ring
    rw [ha, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_of_le hT, intervalIntegral.integral_of_le hT]
  rw [hsplit] at hftc
  rw [eq_div_iff hα.ne']
  linarith

lemma integral_Ioi_sq_mul_exp_from {α T : ℝ} (hα : 0 < α) (hT : 0 ≤ T) :
    ∫ t in Ioi T, t ^ 2 * Real.exp (-(α * t ^ 2) / 2) =
      (Real.sqrt (Real.pi / (2 * α)) * erfcReal (Real.sqrt (α / 2) * T) +
        T * Real.exp (-(α * T ^ 2) / 2)) / α := by
  have h12 : IntegrableOn (fun t : ℝ => t ^ 2 * Real.exp (-(α * t ^ 2) / 2)) (Ioi 0) volume :=
    ((integrable_pow_mul_exp_neg_mul_sq 2 (b := α / 2) (by positivity)).congr
      (Filter.Eventually.of_forall fun t => by dsimp only; congr 1; congr 1; ring)).integrableOn
  have hsum : (Set.Ioc (0 : ℝ) T ∪ Set.Ioi T) = Set.Ioi 0 := Set.Ioc_union_Ioi_eq_Ioi hT
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) T) (Set.Ioi T) := Set.Ioc_disjoint_Ioi_same
  have hsplit : ∫ t in Ioi 0, t ^ 2 * Real.exp (-(α * t ^ 2) / 2) =
      (∫ t in Ioc 0 T, t ^ 2 * Real.exp (-(α * t ^ 2) / 2)) +
      (∫ t in Ioi T, t ^ 2 * Real.exp (-(α * t ^ 2) / 2)) := by
    have h := setIntegral_union hdisj measurableSet_Ioi
      (h12.mono_set (hsum ▸ Set.subset_union_left))
      (h12.mono_set (hsum ▸ Set.subset_union_right))
    simpa only [hsum] using h
  have hfull := integral_Ioi_sq_mul_exp_neg_sq hα
  have hhead := integral_Ioc_sq_mul_exp_neg_sq hα hT
  have hM0 : M1_antideriv α 0 = 0 := by
    unfold M1_antideriv erfReal; simp [erfIntReal_zero]
  rw [hM0, sub_zero] at hhead
  unfold M1_antideriv at hhead
  rw [erfReal_eq_one_sub_erfcReal] at hhead
  have : ∫ t in Ioi T, t ^ 2 * Real.exp (-(α * t ^ 2) / 2) =
      Real.sqrt (Real.pi / (2 * α)) / α -
        (1 / α) * (Real.sqrt (Real.pi / (2 * α)) * (1 - erfcReal (Real.sqrt (α / 2) * T)) -
          T * Real.exp (-(α * T ^ 2) / 2)) := by linarith
  rw [this]; field_simp [hα.ne']; ring

lemma M1_eq_tail_zero {α T : ℝ} :
    M1_antideriv α T =
      (Real.sqrt (Real.pi / (2 * α)) * erfReal (Real.sqrt (α / 2) * T) -
        T * Real.exp (-(α * T ^ 2) / 2)) / α := by
  unfold M1_antideriv; ring

lemma I_body_antitone_s {u s₁ s₂ : ℝ} (hu : u ≠ 0) (hs₁ : 0 ≤ s₁) (h12 : s₁ ≤ s₂) :
    I_body u s₂ ≤ I_body u s₁ := by
  unfold I_body
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hle : ∀ t ∈ Ioc 0 (Real.pi / (2 * |u|)),
      Real.exp (-((1 + s₂ ^ 2) * t ^ 2) / 2) * ((1 - Real.exp (u ^ 2 * t ^ 2 / 2) * Real.cos (u * t)) / t ^ 2) ≤
      Real.exp (-((1 + s₁ ^ 2) * t ^ 2) / 2) * ((1 - Real.exp (u ^ 2 * t ^ 2 / 2) * Real.cos (u * t)) / t ^ 2) := by
    intro t ht
    have hut : |u * t| ≤ Real.pi / 2 := by
      rw [abs_mul, abs_of_pos ht.1]
      linarith [(le_div_iff₀ (by positivity : (0 : ℝ) < 2 * |u|)).mp ht.2]
    have hnn : 0 ≤ (1 - Real.exp (u ^ 2 * t ^ 2 / 2) * Real.cos (u * t)) / t ^ 2 := by
      have hcos := (cos_le_exp_neg_sq_div_two hut).2
      have hprod : Real.exp (u ^ 2 * t ^ 2 / 2) * Real.cos (u * t) ≤ 1 := by
        calc Real.exp (u ^ 2 * t ^ 2 / 2) * Real.cos (u * t)
            ≤ Real.exp (u ^ 2 * t ^ 2 / 2) * Real.exp (-((u * t) ^ 2) / 2) :=
              mul_le_mul_of_nonneg_left hcos (Real.exp_pos _).le
          _ = 1 := by rw [← Real.exp_add]; simp [show u ^ 2 * t ^ 2 / 2 + -((u * t) ^ 2) / 2 = 0 by ring]
      exact div_nonneg (by linarith) (sq_nonneg t)
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) hnn
    have hs_sq : s₁ ^ 2 ≤ s₂ ^ 2 := pow_le_pow_left₀ hs₁ h12 2
    nlinarith [sq_nonneg t]
  have hint_fn : ∀ s : ℝ, IntegrableOn (fun t : ℝ => Real.exp (-((1 + s ^ 2) * t ^ 2) / 2) *
      ((1 - Real.exp (u ^ 2 * t ^ 2 / 2) * Real.cos (u * t)) / t ^ 2))
      (Ioc 0 (Real.pi / (2 * |u|))) volume := fun s => by
    have hT : 0 < Real.pi / (2 * |u|) := div_pos Real.pi_pos (by positivity)
    have hdom : IntegrableOn (fun t : ℝ => u ^ 4 * (t ^ 2 / 12 + u ^ 2 * t ^ 4 / 45 + (43 / 10000 : ℝ) * u ^ 4 * t ^ 6))
        (Ioc 0 (Real.pi / (2 * |u|))) volume :=
      (Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    refine hdom.mono' ?_ (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => ?_)
    · exact ((Continuous.continuousOn (by fun_prop)).mul
        ((Continuous.continuousOn (by fun_prop)).div (Continuous.continuousOn (by fun_prop))
          fun t ht => (sq_pos_of_pos ht.1).ne')).aestronglyMeasurable measurableSet_Ioc
    · have hut : |u * t| ≤ Real.pi / 2 := by
        rw [abs_mul, abs_of_pos ht.1]
        linarith [(le_div_iff₀ (by positivity : (0 : ℝ) < 2 * |u|)).mp ht.2]
      have hpoly := body_poly_bound hut
      have hcos := (cos_le_exp_neg_sq_div_two hut).2
      have hnn : 0 ≤ 1 - Real.exp (u ^ 2 * t ^ 2 / 2) * Real.cos (u * t) := by
        have : Real.exp (u ^ 2 * t ^ 2 / 2) * Real.cos (u * t) ≤ 1 :=
          (mul_le_mul_of_nonneg_left hcos (Real.exp_pos _).le).trans_eq (by
            rw [← Real.exp_add]; simp [show u ^ 2 * t ^ 2 / 2 + -((u * t) ^ 2) / 2 = 0 by ring])
        linarith
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (div_nonneg hnn (sq_nonneg t)))]
      have he1 : Real.exp (-((1 + s ^ 2) * t ^ 2) / 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg s, sq_nonneg t])
      calc Real.exp (-((1 + s ^ 2) * t ^ 2) / 2) * ((1 - Real.exp (u ^ 2 * t ^ 2 / 2) * Real.cos (u * t)) / t ^ 2)
          ≤ 1 * ((1 - Real.exp (u ^ 2 * t ^ 2 / 2) * Real.cos (u * t)) / t ^ 2) :=
            mul_le_mul_of_nonneg_right he1 (div_nonneg hnn (sq_nonneg t))
        _ ≤ u ^ 4 * (t ^ 2 / 12 + u ^ 2 * t ^ 4 / 45 + (43 / 10000 : ℝ) * u ^ 4 * t ^ 6) := by
            rw [one_mul, div_le_iff₀ (sq_pos_of_pos ht.1)]
            have hp : 1 - Real.exp (u ^ 2 * t ^ 2 / 2) * Real.cos (u * t) ≤
                (u * t) ^ 4 / 12 + (u * t) ^ 6 / 45 + (43 / 10000 : ℝ) * (u * t) ^ 8 := by
              simpa [mul_pow] using hpoly
            linarith [show (u * t) ^ 4 / 12 + (u * t) ^ 6 / 45 + (43 / 10000 : ℝ) * (u * t) ^ 8 =
              u ^ 4 * (t ^ 2 / 12 + u ^ 2 * t ^ 4 / 45 + (43 / 10000 : ℝ) * u ^ 4 * t ^ 6) * t ^ 2 by ring]
  exact setIntegral_mono_on (hint_fn s₂) (hint_fn s₁) measurableSet_Ioc hle

private lemma I_body_panel_real {u uLo uHi s : ℝ} (hu : 0 < u) (hlo : uLo ≤ u) (hhi : u ≤ uHi)
    (_hs : 0 ≤ s) :
    let α := 1 + s ^ 2
    let tHi := Real.pi / (2 * uHi)
    let eHi := Real.exp (-(α * tHi ^ 2) / 2)
    let pref := Real.sqrt (Real.pi / (2 * α))
    let m0 := pref * erfReal (Real.sqrt (α / 2) * tHi)
    let m1 := (m0 - tHi * eHi) / α
    let m2 := (3 * m1 - tHi ^ 3 * eHi) / α
    let m3 := (5 * m2 - tHi ^ 5 * eHi) / α
    let r1Hi := (pref * erfcReal (Real.sqrt (α / 2) * tHi) + tHi * eHi) / α
    let r1Lo := if 0 < uLo then
        let tLo := Real.pi / (2 * uLo)
        (pref * erfcReal (Real.sqrt (α / 2) * tLo) + tLo * Real.exp (-(α * tLo ^ 2) / 2)) / α
      else 0
    I_body u s / u ^ 4 ≤ (2 / Real.pi) *
      (1 / 12 * m1 + uHi ^ 2 * (1 / 45) * m2 + (43 / 10000 : ℝ) * uHi ^ 4 * m3 +
        cMaxBodyReal * max (r1Hi - r1Lo) 0) := by
  intro α tHi eHi pref m0 m1 m2 m3 r1Hi r1Lo
  have huHi : 0 < uHi := hu.trans_le hhi
  have hα : 0 < α := by positivity
  have htHi_pos : 0 < tHi := div_pos Real.pi_pos (by positivity)
  set Tu := Real.pi / (2 * u)
  have htHi_le_Tu : tHi ≤ Tu :=
    div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by linarith)
  have hm1_eq : m1 = ∫ t in Ioc 0 tHi, t ^ 2 * Real.exp (-(α * t ^ 2) / 2) := by
    rw [integral_Ioc_sq_mul_exp_neg_sq hα htHi_pos.le]
    have h0 : M1_antideriv α 0 = 0 := by unfold M1_antideriv erfReal; simp [erfIntReal_zero]
    rw [h0, sub_zero, M1_eq_tail_zero]
  have hm2_eq : m2 = ∫ t in Ioc 0 tHi, t ^ 4 * Real.exp (-(α * t ^ 2) / 2) := by
    have hs := integral_Ioc_pow_step hα htHi_pos.le 2
    rw [← hm1_eq] at hs
    simpa [m2, show (2 : ℝ) + 1 = 3 by norm_num] using hs.symm
  have hm3_eq : m3 = ∫ t in Ioc 0 tHi, t ^ 6 * Real.exp (-(α * t ^ 2) / 2) := by
    have hs := integral_Ioc_pow_step hα htHi_pos.le 4
    rw [← hm2_eq] at hs
    simpa [m3, show (4 : ℝ) + 1 = 5 by norm_num] using hs.symm
  have hr1Hi_eq : r1Hi = ∫ t in Ioi tHi, t ^ 2 * Real.exp (-(α * t ^ 2) / 2) :=
    (integral_Ioi_sq_mul_exp_from hα htHi_pos.le).symm
  have htail_le : ∫ t in Ioc tHi Tu, t ^ 2 * Real.exp (-(α * t ^ 2) / 2) ≤ max (r1Hi - r1Lo) 0 := by
    have hint_t2 : IntegrableOn (fun t : ℝ => t ^ 2 * Real.exp (-(α * t ^ 2) / 2)) (Ioi tHi) volume :=
      ((integrable_pow_mul_exp_neg_mul_sq 2 (b := α / 2) (by positivity)).congr
        (Filter.Eventually.of_forall fun t => by dsimp only; congr 2; ring)).integrableOn
    by_cases hup : 0 < uLo
    · have htLo_ge : Tu ≤ Real.pi / (2 * uLo) :=
        div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by linarith)
      set Tlo := Real.pi / (2 * uLo)
      have hr1Lo_eq : r1Lo = ∫ t in Ioi Tlo, t ^ 2 * Real.exp (-(α * t ^ 2) / 2) := by
        dsimp only [r1Lo]; rw [if_pos hup]
        exact (integral_Ioi_sq_mul_exp_from hα (div_pos Real.pi_pos (by positivity)).le).symm
      have hdisj : Disjoint (Ioc tHi Tlo) (Ioi Tlo) := Set.Ioc_disjoint_Ioi_same
      have hunion : Ioc tHi Tlo ∪ Ioi Tlo = Ioi tHi := Set.Ioc_union_Ioi_eq_Ioi (htHi_le_Tu.trans htLo_ge)
      have hdiff : r1Hi - r1Lo = ∫ t in Ioc tHi Tlo, t ^ 2 * Real.exp (-(α * t ^ 2) / 2) := by
        have h := setIntegral_union hdisj measurableSet_Ioi
          (hint_t2.mono_set (hunion ▸ Set.subset_union_left))
          (hint_t2.mono_set (hunion ▸ Set.subset_union_right))
        rw [hunion] at h; linarith [hr1Hi_eq, hr1Lo_eq, h]
      refine le_trans ?_ (le_max_left _ _)
      rw [hdiff]
      exact setIntegral_mono_set (hint_t2.mono_set (hunion ▸ Set.subset_union_left))
        (Filter.Eventually.of_forall fun t => by positivity)
        (Filter.Eventually.of_forall (Ioc_subset_Ioc_right htLo_ge))
    · have hr1Lo_eq : r1Lo = 0 := by dsimp only [r1Lo]; exact if_neg hup
      refine le_trans ?_ (le_max_left _ _)
      rw [hr1Lo_eq, sub_zero, hr1Hi_eq]
      exact setIntegral_mono_set hint_t2 (Filter.Eventually.of_forall fun t => by positivity)
        (Filter.Eventually.of_forall Ioc_subset_Ioi_self)
  -- Split `I_body u s / u^4` into `(0, tHi]` and `(tHi, Tu]`:
  let fn : ℝ → ℝ := fun t => Real.exp (-(α * t ^ 2) / 2) *
    ((1 - Real.exp (u ^ 2 * t ^ 2 / 2) * Real.cos (u * t)) / t ^ 2) / u ^ 4
  have hfn_int : IntegrableOn fn (Ioc 0 Tu) volume := by
    have hdom : IntegrableOn (fun t : ℝ => cMaxBodyReal * (t ^ 2 * Real.exp (-(α * t ^ 2) / 2)))
        (Ioc 0 Tu) volume :=
      (Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    refine hdom.mono' ?_ (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => ?_)
    · exact (((Continuous.continuousOn (by fun_prop)).mul
        ((Continuous.continuousOn (by fun_prop)).div (Continuous.continuousOn (by fun_prop))
          fun t ht => (sq_pos_of_pos ht.1).ne')).div_const _).aestronglyMeasurable measurableSet_Ioc
    · have hut : |u * t| ≤ Real.pi / 2 := by
        rw [abs_mul, abs_of_pos hu, abs_of_pos ht.1]
        linarith [(le_div_iff₀ (by positivity : (0 : ℝ) < 2 * u)).mp ht.2]
      have hcos := (cos_le_exp_neg_sq_div_two hut).2
      have hnn : 0 ≤ 1 - Real.exp (u ^ 2 * t ^ 2 / 2) * Real.cos (u * t) := by
        have : Real.exp (u ^ 2 * t ^ 2 / 2) * Real.cos (u * t) ≤ 1 :=
          (mul_le_mul_of_nonneg_left hcos (Real.exp_pos _).le).trans_eq (by
            rw [← Real.exp_add]; simp [show u ^ 2 * t ^ 2 / 2 + -((u * t) ^ 2) / 2 = 0 by ring])
        linarith
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (mul_nonneg (Real.exp_pos _).le (div_nonneg hnn (sq_nonneg t))) (by positivity))]
      have hpoly := body_poly_bound hut
      have hut2 : (u * t) ^ 2 ≤ (Real.pi / 2) ^ 2 := by
        rw [← sq_abs (u * t)]; exact pow_le_pow_left₀ (abs_nonneg _) hut 2
      have hq : (1 - Real.exp (u ^ 2 * t ^ 2 / 2) * Real.cos (u * t)) ≤
          cMaxBodyReal * (u * t) ^ 4 := by
        have hp : 1 - Real.exp (u ^ 2 * t ^ 2 / 2) * Real.cos (u * t) ≤
            (u * t) ^ 4 * (1 / 12 + (u * t) ^ 2 / 45 + (43 / 10000 : ℝ) * (u * t) ^ 4) := by
          have hp0 := hpoly
          rw [show (u * t) ^ 2 / 2 = u ^ 2 * t ^ 2 / 2 by ring] at hp0
          linarith [hp0, show (u * t) ^ 4 / 12 + (u * t) ^ 6 / 45 + (43 / 10000 : ℝ) * (u * t) ^ 8 =
            (u * t) ^ 4 * (1 / 12 + (u * t) ^ 2 / 45 + (43 / 10000 : ℝ) * (u * t) ^ 4) by ring]
        have hf : 1 / 12 + (u * t) ^ 2 / 45 + (43 / 10000 : ℝ) * (u * t) ^ 4 ≤ cMaxBodyReal := by
          unfold cMaxBodyReal
          have h4 : (u * t) ^ 4 ≤ (Real.pi / 2) ^ 4 := by
            rw [show (u * t) ^ 4 = ((u * t) ^ 2) ^ 2 by ring, show (Real.pi / 2) ^ 4 = ((Real.pi / 2) ^ 2) ^ 2 by ring]
            exact pow_le_pow_left₀ (sq_nonneg _) hut2 2
          linarith
        exact hp.trans (by nlinarith [show 0 ≤ (u * t) ^ 4 by positivity])
      have hmul : fn t ≤ cMaxBodyReal * (t ^ 2 * Real.exp (-(α * t ^ 2) / 2)) := by
        dsimp only [fn]
        rw [div_le_iff₀ (by positivity : 0 < u ^ 4)]
        calc Real.exp (-(α * t ^ 2) / 2) * ((1 - Real.exp (u ^ 2 * t ^ 2 / 2) * Real.cos (u * t)) / t ^ 2)
            ≤ Real.exp (-(α * t ^ 2) / 2) * ((cMaxBodyReal * (u * t) ^ 4) / t ^ 2) :=
              mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hq (sq_nonneg t)) (Real.exp_pos _).le
          _ = cMaxBodyReal * (t ^ 2 * Real.exp (-(α * t ^ 2) / 2)) * u ^ 4 := by
              field_simp [ht.1.ne']
      exact hmul
  have hpart : I_body u s / u ^ 4 = (2 / Real.pi) * ((∫ t in Ioc 0 tHi, fn t) + (∫ t in Ioc tHi Tu, fn t)) := by
    unfold I_body
    rw [abs_of_pos hu, mul_div_assoc, ← integral_div]
    congr 1
    have hdisj : Disjoint (Ioc 0 tHi) (Ioc tHi Tu) := by
      rw [Set.disjoint_left]; intro x hx1 hx2; linarith [hx1.2, hx2.1]
    have h := setIntegral_union hdisj measurableSet_Ioc
      (hfn_int.mono_set (Ioc_subset_Ioc_right htHi_le_Tu))
      (hfn_int.mono_set (Ioc_subset_Ioc_left htHi_pos.le))
    rw [Set.Ioc_union_Ioc_eq_Ioc htHi_pos.le htHi_le_Tu] at h
    exact h
  rw [hpart]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hhead : ∫ t in Ioc 0 tHi, fn t ≤
      1 / 12 * m1 + uHi ^ 2 * (1 / 45) * m2 + (43 / 10000 : ℝ) * uHi ^ 4 * m3 := by
    rw [hm1_eq, hm2_eq, hm3_eq]
    have hi1 : IntegrableOn (fun t : ℝ => (1 / 12 : ℝ) * (t ^ 2 * Real.exp (-(α * t ^ 2) / 2)))
        (Ioc 0 tHi) volume :=
      (Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hi2 : IntegrableOn (fun t : ℝ => (uHi ^ 2 * (1 / 45)) * (t ^ 4 * Real.exp (-(α * t ^ 2) / 2)))
        (Ioc 0 tHi) volume :=
      (Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hi3 : IntegrableOn (fun t : ℝ => ((43 / 10000 : ℝ) * uHi ^ 4) * (t ^ 6 * Real.exp (-(α * t ^ 2) / 2)))
        (Ioc 0 tHi) volume :=
      (Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hi12 : IntegrableOn (fun t : ℝ =>
        (1 / 12 : ℝ) * (t ^ 2 * Real.exp (-(α * t ^ 2) / 2)) +
        (uHi ^ 2 * (1 / 45)) * (t ^ 4 * Real.exp (-(α * t ^ 2) / 2))) (Ioc 0 tHi) volume :=
      (hi1.add hi2).congr_fun (fun _ _ => rfl) measurableSet_Ioc
    have hsum : 1 / 12 * (∫ t in Ioc 0 tHi, t ^ 2 * Real.exp (-(α * t ^ 2) / 2)) +
        uHi ^ 2 * (1 / 45) * (∫ t in Ioc 0 tHi, t ^ 4 * Real.exp (-(α * t ^ 2) / 2)) +
        (43 / 10000 : ℝ) * uHi ^ 4 * (∫ t in Ioc 0 tHi, t ^ 6 * Real.exp (-(α * t ^ 2) / 2)) =
        ∫ t in Ioc 0 tHi,
          ((1 / 12 : ℝ) * (t ^ 2 * Real.exp (-(α * t ^ 2) / 2)) +
           (uHi ^ 2 * (1 / 45)) * (t ^ 4 * Real.exp (-(α * t ^ 2) / 2)) +
           ((43 / 10000 : ℝ) * uHi ^ 4) * (t ^ 6 * Real.exp (-(α * t ^ 2) / 2))) := by
      rw [integral_add hi12 hi3, integral_add hi1 hi2,
        integral_const_mul, integral_const_mul, integral_const_mul]
    rw [hsum]
    refine setIntegral_mono_on (hfn_int.mono_set (Ioc_subset_Ioc_right htHi_le_Tu))
      (hi12.add hi3) measurableSet_Ioc fun t ht => ?_
    have hut : |u * t| ≤ Real.pi / 2 := by
      rw [abs_mul, abs_of_pos hu, abs_of_pos ht.1]
      exact (mul_le_mul_of_nonneg_right hhi ht.1.le).trans
        (by linarith [(le_div_iff₀ (by positivity : (0 : ℝ) < 2 * uHi)).mp ht.2])
    have hp := body_poly_bound hut
    have h1 : (1 - Real.exp (u ^ 2 * t ^ 2 / 2) * Real.cos (u * t)) / (t ^ 2 * u ^ 4) ≤
        t ^ 2 / 12 + uHi ^ 2 * t ^ 4 / 45 + (43 / 10000 : ℝ) * uHi ^ 4 * t ^ 6 := by
      have htu4 : 0 < t ^ 2 * u ^ 4 := mul_pos (sq_pos_of_pos ht.1) (pow_pos hu 4)
      rw [div_le_iff₀ htu4]
      have hp' : 1 - Real.exp (u ^ 2 * t ^ 2 / 2) * Real.cos (u * t) ≤
          (u * t) ^ 4 / 12 + (u * t) ^ 6 / 45 + (43 / 10000 : ℝ) * (u * t) ^ 8 := by
        simpa [mul_pow] using hp
      have hu2 : u ^ 2 ≤ uHi ^ 2 := pow_le_pow_left₀ hu.le hhi 2
      have hu4 : u ^ 4 ≤ uHi ^ 4 := pow_le_pow_left₀ hu.le hhi 4
      calc 1 - Real.exp (u ^ 2 * t ^ 2 / 2) * Real.cos (u * t)
          ≤ (u * t) ^ 4 / 12 + (u * t) ^ 6 / 45 + (43 / 10000 : ℝ) * (u * t) ^ 8 := hp'
        _ = (t ^ 2 / 12 + u ^ 2 * t ^ 4 / 45 + (43 / 10000 : ℝ) * u ^ 4 * t ^ 6) * (t ^ 2 * u ^ 4) := by ring
        _ ≤ (t ^ 2 / 12 + uHi ^ 2 * t ^ 4 / 45 + (43 / 10000 : ℝ) * uHi ^ 4 * t ^ 6) * (t ^ 2 * u ^ 4) :=
            mul_le_mul_of_nonneg_right (by nlinarith [pow_nonneg ht.1.le 4, pow_nonneg ht.1.le 6]) (by positivity)
    calc fn t = Real.exp (-(α * t ^ 2) / 2) * ((1 - Real.exp (u ^ 2 * t ^ 2 / 2) * Real.cos (u * t)) / (t ^ 2 * u ^ 4)) := by
          dsimp only [fn]; ring
      _ ≤ Real.exp (-(α * t ^ 2) / 2) * (t ^ 2 / 12 + uHi ^ 2 * t ^ 4 / 45 + (43 / 10000 : ℝ) * uHi ^ 4 * t ^ 6) :=
          mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ = _ := by ring
  have htail : ∫ t in Ioc tHi Tu, fn t ≤ cMaxBodyReal * max (r1Hi - r1Lo) 0 := by
    have h1 : ∫ t in Ioc tHi Tu, fn t ≤ ∫ t in Ioc tHi Tu, cMaxBodyReal * (t ^ 2 * Real.exp (-(α * t ^ 2) / 2)) := by
      refine setIntegral_mono_on (hfn_int.mono_set (Ioc_subset_Ioc_left htHi_pos.le))
        ((Continuous.continuousOn (by fun_prop)).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
        measurableSet_Ioc fun t ht => ?_
      have ht0 : 0 < t := htHi_pos.trans ht.1
      have hut : |u * t| ≤ Real.pi / 2 := by
        rw [abs_mul, abs_of_pos hu, abs_of_pos ht0]
        linarith [(le_div_iff₀ (by positivity : (0 : ℝ) < 2 * u)).mp ht.2]
      have hpoly := body_poly_bound hut
      have hut2 : (u * t) ^ 2 ≤ (Real.pi / 2) ^ 2 := by
        rw [← sq_abs (u * t)]; exact pow_le_pow_left₀ (abs_nonneg _) hut 2
      have hq : 1 - Real.exp (u ^ 2 * t ^ 2 / 2) * Real.cos (u * t) ≤ cMaxBodyReal * (u * t) ^ 4 := by
        have hp' : 1 - Real.exp (u ^ 2 * t ^ 2 / 2) * Real.cos (u * t) ≤
            (u * t) ^ 4 * (1 / 12 + (u * t) ^ 2 / 45 + (43 / 10000 : ℝ) * (u * t) ^ 4) := by
          have hp0 := hpoly
          rw [show (u * t) ^ 2 / 2 = u ^ 2 * t ^ 2 / 2 by ring] at hp0
          linarith [hp0, show (u * t) ^ 4 / 12 + (u * t) ^ 6 / 45 + (43 / 10000 : ℝ) * (u * t) ^ 8 =
            (u * t) ^ 4 * (1 / 12 + (u * t) ^ 2 / 45 + (43 / 10000 : ℝ) * (u * t) ^ 4) by ring]
        have hf : 1 / 12 + (u * t) ^ 2 / 45 + (43 / 10000 : ℝ) * (u * t) ^ 4 ≤ cMaxBodyReal := by
          unfold cMaxBodyReal
          have h4 : (u * t) ^ 4 ≤ (Real.pi / 2) ^ 4 := by
            rw [show (u * t) ^ 4 = ((u * t) ^ 2) ^ 2 by ring, show (Real.pi / 2) ^ 4 = ((Real.pi / 2) ^ 2) ^ 2 by ring]
            exact pow_le_pow_left₀ (sq_nonneg _) hut2 2
          linarith
        exact hp'.trans (by nlinarith [show 0 ≤ (u * t) ^ 4 by positivity])
      dsimp only [fn]
      rw [div_le_iff₀ (by positivity : 0 < u ^ 4)]
      calc Real.exp (-(α * t ^ 2) / 2) * ((1 - Real.exp (u ^ 2 * t ^ 2 / 2) * Real.cos (u * t)) / t ^ 2)
          ≤ Real.exp (-(α * t ^ 2) / 2) * ((cMaxBodyReal * (u * t) ^ 4) / t ^ 2) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hq (sq_nonneg t)) (Real.exp_pos _).le
        _ = cMaxBodyReal * (t ^ 2 * Real.exp (-(α * t ^ 2) / 2)) * u ^ 4 := by
            field_simp [ht0.ne']
    rw [integral_const_mul] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left htail_le cMaxBodyReal_pos.le)
  linarith

lemma I_body_div_pow_four_le_nonneg {u s : ℝ} (hu : u ≠ 0) (hs : 0 ≤ s) :
    I_body u s / u ^ 4 ≤ M_body u s := by
  rcases lt_or_eq_of_le hs with hsp | rfl
  · exact I_body_div_pow_four_le hu hsp
  · -- At `s = 0`, exact same proof with `α = 1 > 0`!
    have hu4 : 0 < u ^ 4 := by positivity
    have hdom : IntegrableOn (fun t : ℝ => Real.exp (-(t ^ 2) / 2) *
        (t ^ 2 / 12 + u ^ 2 * t ^ 4 / 45 + (43 / 10000 : ℝ) * u ^ 4 * t ^ 6)) (Ioi 0) volume := by
      have h2 : Integrable (fun t : ℝ => (1 / 12 : ℝ) * (t ^ 2 * Real.exp (-(t ^ 2) / 2))) volume :=
        ((integrable_pow_mul_exp_neg_mul_sq 2 (b := (1 : ℝ) / 2) (by positivity)).congr
          (Filter.Eventually.of_forall fun t => by dsimp only; congr 1; congr 1; ring)).const_mul (1 / 12 : ℝ)
      have h4 : Integrable (fun t : ℝ => (u ^ 2 / 45) * (t ^ 4 * Real.exp (-(t ^ 2) / 2))) volume :=
        ((integrable_pow_mul_exp_neg_mul_sq 4 (b := (1 : ℝ) / 2) (by positivity)).congr
          (Filter.Eventually.of_forall fun t => by dsimp only; congr 1; congr 1; ring)).const_mul (u ^ 2 / 45)
      have h6 : Integrable (fun t : ℝ => ((43 / 10000 : ℝ) * u ^ 4) * (t ^ 6 * Real.exp (-(t ^ 2) / 2))) volume :=
        ((integrable_pow_mul_exp_neg_mul_sq 6 (b := (1 : ℝ) / 2) (by positivity)).congr
          (Filter.Eventually.of_forall fun t => by dsimp only; congr 1; congr 1; ring)).const_mul ((43 / 10000 : ℝ) * u ^ 4)
      exact ((h2.add h4).add h6).integrableOn.congr_fun
        (fun t _ => by dsimp only [Pi.add_apply]; ring) measurableSet_Ioi
    have hstep : I_body u 0 / u ^ 4 ≤ (2 / Real.pi) *
        ∫ t in Ioi (0 : ℝ), Real.exp (-(t ^ 2) / 2) *
          (t ^ 2 / 12 + u ^ 2 * t ^ 4 / 45 + (43 / 10000 : ℝ) * u ^ 4 * t ^ 6) := by
      unfold I_body
      rw [mul_div_assoc, ← integral_div]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have h1 : ∫ t in Ioc 0 (Real.pi / (2 * |u|)),
          Real.exp (-((1 + (0 : ℝ) ^ 2) * t ^ 2) / 2) *
            ((1 - Real.exp (u ^ 2 * t ^ 2 / 2) * Real.cos (u * t)) / t ^ 2) / u ^ 4 ≤
          ∫ t in Ioc 0 (Real.pi / (2 * |u|)), Real.exp (-(t ^ 2) / 2) *
            (t ^ 2 / 12 + u ^ 2 * t ^ 4 / 45 + (43 / 10000 : ℝ) * u ^ 4 * t ^ 6) := by
        refine setIntegral_mono_on ?_ (hdom.mono_set Ioc_subset_Ioi_self) measurableSet_Ioc fun t ht => ?_
        · exact (hdom.mono_set Ioc_subset_Ioi_self).mono'
            ((((Continuous.continuousOn (by fun_prop)).mul
              ((Continuous.continuousOn (by fun_prop)).div (Continuous.continuousOn (by fun_prop))
                fun t ht => (sq_pos_of_pos ht.1).ne')).div_const _).aestronglyMeasurable measurableSet_Ioc)
            (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => by
              have hut : |u * t| ≤ Real.pi / 2 := by
                rw [abs_mul, abs_of_pos ht.1]
                linarith [(le_div_iff₀ (by positivity : (0 : ℝ) < 2 * |u|)).mp ht.2]
              have hcos := (cos_le_exp_neg_sq_div_two hut).2
              have hnn : 0 ≤ 1 - Real.exp (u ^ 2 * t ^ 2 / 2) * Real.cos (u * t) := by
                have : Real.exp (u ^ 2 * t ^ 2 / 2) * Real.cos (u * t) ≤ 1 :=
                  (mul_le_mul_of_nonneg_left hcos (Real.exp_pos _).le).trans_eq (by
                    rw [← Real.exp_add]; simp [show u ^ 2 * t ^ 2 / 2 + -((u * t) ^ 2) / 2 = 0 by ring])
                linarith
              rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
              have hp := body_poly_bound hut
              have hbd : (1 - Real.exp (u ^ 2 * t ^ 2 / 2) * Real.cos (u * t)) / t ^ 2 / u ^ 4 ≤
                  t ^ 2 / 12 + u ^ 2 * t ^ 4 / 45 + (43 / 10000 : ℝ) * u ^ 4 * t ^ 6 := by
                rw [div_le_iff₀ hu4, div_le_iff₀ (sq_pos_of_pos ht.1)]
                have hp0 := hp; rw [show (u * t) ^ 2 / 2 = u ^ 2 * t ^ 2 / 2 by ring] at hp0
                linarith [hp0, show (u * t) ^ 4 / 12 + (u * t) ^ 6 / 45 + (43 / 10000 : ℝ) * (u * t) ^ 8 =
                  (t ^ 2 / 12 + u ^ 2 * t ^ 4 / 45 + (43 / 10000 : ℝ) * u ^ 4 * t ^ 6) * u ^ 4 * t ^ 2 by ring]
              have hexp : Real.exp (-((1 + (0 : ℝ) ^ 2) * t ^ 2) / 2) = Real.exp (-(t ^ 2) / 2) := by
                congr 1; ring
              rw [hexp]
              calc Real.exp (-(t ^ 2) / 2) * ((1 - Real.exp (u ^ 2 * t ^ 2 / 2) * Real.cos (u * t)) / t ^ 2) / u ^ 4
                  = Real.exp (-(t ^ 2) / 2) * ((1 - Real.exp (u ^ 2 * t ^ 2 / 2) * Real.cos (u * t)) / t ^ 2 / u ^ 4) := by ring
                _ ≤ _ := mul_le_mul_of_nonneg_left hbd (Real.exp_pos _).le)
        · have hut : |u * t| ≤ Real.pi / 2 := by
            rw [abs_mul, abs_of_pos ht.1]
            linarith [(le_div_iff₀ (by positivity : (0 : ℝ) < 2 * |u|)).mp ht.2]
          have hp := body_poly_bound hut
          have hbd : (1 - Real.exp (u ^ 2 * t ^ 2 / 2) * Real.cos (u * t)) / t ^ 2 / u ^ 4 ≤
              t ^ 2 / 12 + u ^ 2 * t ^ 4 / 45 + (43 / 10000 : ℝ) * u ^ 4 * t ^ 6 := by
            rw [div_le_iff₀ hu4, div_le_iff₀ (sq_pos_of_pos ht.1)]
            have hp0 := hp; rw [show (u * t) ^ 2 / 2 = u ^ 2 * t ^ 2 / 2 by ring] at hp0
            linarith [hp0, show (u * t) ^ 4 / 12 + (u * t) ^ 6 / 45 + (43 / 10000 : ℝ) * (u * t) ^ 8 =
              (t ^ 2 / 12 + u ^ 2 * t ^ 4 / 45 + (43 / 10000 : ℝ) * u ^ 4 * t ^ 6) * u ^ 4 * t ^ 2 by ring]
          have hexp : Real.exp (-((1 + (0 : ℝ) ^ 2) * t ^ 2) / 2) = Real.exp (-(t ^ 2) / 2) := by
            congr 1; ring
          rw [hexp]
          calc Real.exp (-(t ^ 2) / 2) * ((1 - Real.exp (u ^ 2 * t ^ 2 / 2) * Real.cos (u * t)) / t ^ 2) / u ^ 4
              = Real.exp (-(t ^ 2) / 2) * ((1 - Real.exp (u ^ 2 * t ^ 2 / 2) * Real.cos (u * t)) / t ^ 2 / u ^ 4) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left hbd (Real.exp_pos _).le
      exact h1.trans (setIntegral_mono_set hdom
        (Filter.Eventually.of_forall fun t => mul_nonneg (Real.exp_pos _).le (by positivity))
        (Filter.Eventually.of_forall Ioc_subset_Ioi_self))
    refine hstep.trans_eq ?_
    have hi2 : IntegrableOn (fun t : ℝ => (1 / 12 : ℝ) * (t ^ 2 * Real.exp (-(1 * t ^ 2) / 2))) (Ioi 0) volume :=
      (((integrable_pow_mul_exp_neg_mul_sq 2 (b := (1 : ℝ) / 2) (by positivity)).congr
        (Filter.Eventually.of_forall fun t => by dsimp only; congr 2; ring)).const_mul _).integrableOn
    have hi4 : IntegrableOn (fun t : ℝ => (u ^ 2 / 45) * (t ^ 4 * Real.exp (-(1 * t ^ 2) / 2))) (Ioi 0) volume :=
      (((integrable_pow_mul_exp_neg_mul_sq 4 (b := (1 : ℝ) / 2) (by positivity)).congr
        (Filter.Eventually.of_forall fun t => by dsimp only; congr 2; ring)).const_mul _).integrableOn
    have hi6 : IntegrableOn (fun t : ℝ => ((43 / 10000 : ℝ) * u ^ 4) * (t ^ 6 * Real.exp (-(1 * t ^ 2) / 2))) (Ioi 0) volume :=
      (((integrable_pow_mul_exp_neg_mul_sq 6 (b := (1 : ℝ) / 2) (by positivity)).congr
        (Filter.Eventually.of_forall fun t => by dsimp only; congr 2; ring)).const_mul _).integrableOn
    have hrew : (fun t : ℝ => Real.exp (-(t ^ 2) / 2) *
        (t ^ 2 / 12 + u ^ 2 * t ^ 4 / 45 + (43 / 10000 : ℝ) * u ^ 4 * t ^ 6)) =
        fun t => (1 / 12 : ℝ) * (t ^ 2 * Real.exp (-(1 * t ^ 2) / 2)) +
          (u ^ 2 / 45) * (t ^ 4 * Real.exp (-(1 * t ^ 2) / 2)) +
          ((43 / 10000 : ℝ) * u ^ 4) * (t ^ 6 * Real.exp (-(1 * t ^ 2) / 2)) :=
      funext fun t => by ring_nf
    have h24 : IntegrableOn (fun t : ℝ => (1 / 12 : ℝ) * (t ^ 2 * Real.exp (-(1 * t ^ 2) / 2)) +
        (u ^ 2 / 45) * (t ^ 4 * Real.exp (-(1 * t ^ 2) / 2))) (Ioi 0) volume :=
      (hi2.add hi4).congr_fun (fun _ _ => rfl) measurableSet_Ioi
    rw [hrew, integral_add h24 hi6, integral_add hi2 hi4,
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_Ioi_sq_mul_exp_neg_sq zero_lt_one,
      integral_Ioi_pow4_mul_exp_neg_sq zero_lt_one,
      integral_Ioi_pow6_mul_exp_neg_sq zero_lt_one]
    unfold M_body a0
    have hsq : (2 / Real.pi) * Real.sqrt (Real.pi / 2) = Real.sqrt (2 / Real.pi) := by
      rw [Real.sqrt_div Real.pi_pos.le, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2)]
      have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
      have hsp : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      field_simp [hs2, hsp]
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sq_sqrt Real.pi_pos.le]; ring
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, Real.sqrt_one,
      one_pow, div_one, mul_one]
    rw [← hsq]; ring

theorem BUb_iBodyPanelUb {uLoB uHiB sB : B} {u s : ℝ}
    (hu0 : 0 < u) (hlo : BLb uLoB u) (hhi : BUb uHiB u) (hs : BLb sB s) :
    BUb (iBodyPanelUb uLoB uHiB sB) (I_body u s / u ^ 4) := by
  unfold iBodyPanelUb
  cases hcond : band (band (B.nonneg uLoB) (B.pos uHiB)) (band (B.le uLoB uHiB) (B.nonneg sB)) <;>
    simp only [bsel]
  · exact BUb_badB _
  · obtain ⟨h1, h2⟩ := band_eq_true_iff.mp hcond
    obtain ⟨hnnLo, hposHi⟩ := band_eq_true_iff.mp h1
    obtain ⟨_, hnnS⟩ := band_eq_true_iff.mp h2
    obtain ⟨hLok, _⟩ := B_nonneg_ok hnnLo
    obtain ⟨hHok, _⟩ := B_pos_ok hposHi
    obtain ⟨hSok, hSNN⟩ := B_nonneg_ok hnnS
    have huLo_le : uLoB.lbOf ≤ u := hlo hLok
    have huHi_ge : u ≤ uHiB.ubOf := hhi hHok
    have hs_ge : sB.lbOf ≤ s := hs hSok
    have hIb_s : I_body u s / u ^ 4 ≤ I_body u sB.lbOf / u ^ 4 :=
      div_le_div_of_nonneg_right (I_body_antitone_s hu0.ne' hSNN hs_ge) (by positivity)
    simp only [B.withStrict_eq]
    have hClosed : BUb (mBodyClosedB uHiB.upperBall sB.lowerBall) (I_body u s / u ^ 4) :=
      BUb_mono (hIb_s.trans ((I_body_div_pow_four_le_nonneg hu0.ne' hSNN).trans
        (M_body_mono_u hu0.le huHi_ge)))
        (BUb_of_Bmem (Bmem_mBodyClosedB (Bmem_upperBall_ubOf uHiB) (Bmem_lowerBall_lbOf sB)))
    -- Also prove `trunc` soundness via `I_body_panel_real`:
    have huHiB := Bmem_upperBall_ubOf uHiB
    have hsLoB := Bmem_lowerBall_lbOf sB
    set α : ℝ := 1 + sB.lbOf ^ 2
    set uHi : ℝ := uHiB.ubOf
    have hα_pos : 0 < α := by positivity
    have hαB : Bmem (B.add B.one (B.sq sB.lowerBall)) α := Bmem_add Bmem_one (Bmem_sq hsLoB)
    have hsHalfB : Bmem (B.sqrt (B.scalePow2 (B.add B.one (B.sq sB.lowerBall)) (-1))) (Real.sqrt (α / 2)) :=
      Bmem_sqrt (Bmem_half hαB)
    have hprefB : Bmem (B.sqrt (B.div B.piBall (B.scalePow2 (B.add B.one (B.sq sB.lowerBall)) 1)))
        (Real.sqrt (Real.pi / (2 * α))) :=
      Bmem_sqrt (Bmem_div Bmem_piBall (Bmem_double hαB))
    have htHiB : Bmem (B.div B.halfPiBall uHiB.upperBall) (Real.pi / (2 * uHi)) := by
      have h := Bmem_div Bmem_halfPiBall huHiB
      rwa [show Real.pi / 2 / uHi = Real.pi / (2 * uHi) by ring] at h
    set tHi := Real.pi / (2 * uHi)
    have hzHiB := Bmem_mul hsHalfB htHiB
    let heHiB := Bmem_exp (by
      have h := Bmem_neg (Bmem_sq hzHiB)
      rwa [show -((Real.sqrt (α / 2) * tHi) ^ 2) = -(α * tHi ^ 2) / 2 by
        rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ α / 2)]; ring] at h)
    have hm0B := Bmem_mul hprefB (Bmem_erf hzHiB)
    have hm1B := Bmem_div (Bmem_sub hm0B (Bmem_mul htHiB heHiB)) hαB
    have ht3B := Bmem_powNat htHiB 3
    have hm2B := Bmem_div (Bmem_sub (Bmem_mul Bmem_three hm1B) (Bmem_mul ht3B heHiB)) hαB
    let ht5B := show Bmem (B.mul (B.powNat (B.div B.halfPiBall uHiB.upperBall) 3)
        (B.sq (B.div B.halfPiBall uHiB.upperBall))) (tHi ^ 5) from by
      have h := Bmem_mul ht3B (Bmem_sq htHiB); rwa [show tHi ^ 3 * tHi ^ 2 = tHi ^ 5 by ring] at h
    have hm3B := Bmem_div (Bmem_sub (Bmem_mul Bmem_five hm2B) (Bmem_mul ht5B heHiB)) hαB
    have hr1HiB := Bmem_div (Bmem_add (Bmem_mul hprefB (Bmem_erfc hzHiB)) (Bmem_mul htHiB heHiB)) hαB
    let alphaB := B.add B.one (B.sq sB.lowerBall)
    let sHalfB := B.sqrt (B.scalePow2 alphaB (-1))
    let prefB := B.sqrt (B.div B.piBall (B.scalePow2 alphaB 1))
    have hr1Lo_bound : Bmem (bsel (B.pos uLoB)
        (B.div (B.add (B.mul prefB (B.erfc (B.mul sHalfB (B.div B.halfPiBall uLoB.lowerBall))))
          (B.mul (B.div B.halfPiBall uLoB.lowerBall)
            (B.exp (B.neg (B.sq (B.mul sHalfB (B.div B.halfPiBall uLoB.lowerBall))))))) alphaB)
        B.zero)
        (if B.pos uLoB = true then
          let tLo := Real.pi / (2 * uLoB.lbOf)
          (Real.sqrt (Real.pi / (2 * α)) * erfcReal (Real.sqrt (α / 2) * tLo) +
            tLo * Real.exp (-(α * tLo ^ 2) / 2)) / α else 0) := by
      cases hpos : B.pos uLoB
      · rw [bsel_false, if_neg (by decide)]; exact Bmem_zero
      · rw [bsel_true, if_pos rfl]
        have huLoB := Bmem_lowerBall_lbOf uLoB
        have htLoB : Bmem (B.div B.halfPiBall uLoB.lowerBall) (Real.pi / (2 * uLoB.lbOf)) := by
          have h := Bmem_div Bmem_halfPiBall huLoB
          rwa [show Real.pi / 2 / uLoB.lbOf = Real.pi / (2 * uLoB.lbOf) by ring] at h
        have hzLoB := Bmem_mul hsHalfB htLoB
        have heLoB := Bmem_exp (by
          have h := Bmem_neg (Bmem_sq hzLoB)
          rwa [show -((Real.sqrt (α / 2) * (Real.pi / (2 * uLoB.lbOf))) ^ 2) =
            -(α * (Real.pi / (2 * uLoB.lbOf)) ^ 2) / 2 by
            rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ α / 2)]; ring] at h)
        exact Bmem_div (Bmem_add (Bmem_mul hprefB (Bmem_erfc hzLoB)) (Bmem_mul htLoB heLoB)) hαB
    refine BUb_bestUb ?_ hClosed
    refine BUb_mono (hIb_s.trans ?_) (BUb_of_Bmem (Bmem_mul Bmem_twoOverPiB
      (Bmem_add (Bmem_mul Bmem_inv12B hm1B)
        (Bmem_add (Bmem_mul (Bmem_mul (Bmem_sq huHiB) Bmem_inv45B) hm2B)
          (Bmem_add (Bmem_mul (Bmem_mul Bmem_c4BodyB (Bmem_sq (Bmem_sq huHiB))) hm3B)
            (Bmem_mul Bmem_cMaxBodyB (Bmem_posPartB (Bmem_sub hr1HiB hr1Lo_bound))))))))
    cases hpos : B.pos uLoB
    · have hbase := I_body_panel_real (uLo := 0) hu0 hu0.le huHi_ge hSNN
      dsimp only at hbase
      simp only [lt_self_iff_false, ↓reduceIte] at hbase
      refine hbase.trans_eq ?_
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hu4 : uHi ^ 4 = (uHi ^ 2) ^ 2 := by ring
      rw [hu4]; ring
    · have hposLo : 0 < uLoB.lbOf := (B_pos_ok hpos).2
      have hbase := I_body_panel_real (uLo := uLoB.lbOf) hu0 huLo_le huHi_ge hSNN
      dsimp only at hbase
      simp only [hposLo, ↓reduceIte] at hbase
      refine hbase.trans_eq ?_
      simp only [↓reduceIte]
      have hu4 : uHi ^ 4 = (uHi ^ 2) ^ 2 := by ring
      rw [hu4]; ring

theorem BUb_iBodyUb5 {uHiB sB : B} {u s : ℝ}
    (hu0 : 0 < u) (hhi : BUb uHiB u) (hs : BLb sB s) :
    BUb (iBodyUb5 uHiB sB) (I_body u s / u ^ 4) := by
  unfold iBodyUb5
  cases hcond : band (B.pos uHiB) (B.nonneg sB) <;> simp only [bsel]
  · exact BUb_badB _
  · obtain ⟨hpU, hnnS⟩ := band_eq_true_iff.mp hcond
    obtain ⟨hHok, _⟩ := B_pos_ok hpU
    obtain ⟨hSok, hSNN⟩ := B_nonneg_ok hnnS
    simp only [B.withStrict_eq]
    have hClosed : BUb (mBodyClosedB uHiB.upperBall sB.lowerBall) (I_body u s / u ^ 4) := by
      have hIb_s : I_body u s / u ^ 4 ≤ I_body u sB.lbOf / u ^ 4 :=
        div_le_div_of_nonneg_right (I_body_antitone_s hu0.ne' hSNN (hs hSok)) (by positivity)
      exact BUb_mono (hIb_s.trans ((I_body_div_pow_four_le_nonneg hu0.ne' hSNN).trans
        (M_body_mono_u hu0.le (hhi hHok))))
        (BUb_of_Bmem (Bmem_mBodyClosedB (Bmem_upperBall_ubOf uHiB) (Bmem_lowerBall_lbOf sB)))
    set uHi := uHiB.upperBall
    set sLo := sB.lowerBall
    set c1 := (B.mul uHi (B.ofRat 7 20)).upperBall
    set c2 := (B.mul uHi (B.ofRat 11 20)).upperBall
    set c3 := (B.mul uHi (B.ofRat 18 25)).upperBall
    set c4 := (B.mul uHi (B.ofRat 43 50)).upperBall
    have h5 : BUb (maxUb (maxUb (maxUb (iBodyPanelUb B.zero c1 sLo) (iBodyPanelUb c1 c2 sLo))
        (maxUb (iBodyPanelUb c2 c3 sLo) (iBodyPanelUb c3 c4 sLo))) (iBodyPanelUb c4 uHi sLo))
        (I_body u s / u ^ 4) := by
      have hs' : BLb sLo s := BLb_lowerBall hs
      rcases le_or_gt u c1.ubOf with h0 | h0
      · exact BUb_mono (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
          (BUb_maxUb (BUb_maxUb (BUb_maxUb (BUb_iBodyPanelUb hu0 (fun _ => by rw [B.zero_exact.2.1]; exact hu0.le) (fun _ => h0) hs')
            (fun _ => le_rfl)) (fun _ => le_rfl)) (fun _ => le_rfl))
      · rcases le_or_gt u c2.ubOf with h1 | h1
        · have hc1 : c1.lbOf = c1.ubOf := by rw [(B.upperBall_spec _).2.1, (B.upperBall_spec _).2.2]
          exact BUb_mono (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
            (BUb_maxUb (BUb_maxUb (BUb_maxUb (fun _ => le_rfl)
              (BUb_iBodyPanelUb hu0 (fun _ => by rw [hc1]; exact h0.le) (fun _ => h1) hs'))
              (fun _ => le_rfl)) (fun _ => le_rfl))
        · rcases le_or_gt u c3.ubOf with h2 | h2
          · have hc2 : c2.lbOf = c2.ubOf := by rw [(B.upperBall_spec _).2.1, (B.upperBall_spec _).2.2]
            exact BUb_mono (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))
              (BUb_maxUb (BUb_maxUb (fun _ => le_rfl) (BUb_maxUb
                (BUb_iBodyPanelUb hu0 (fun _ => by rw [hc2]; exact h1.le) (fun _ => h2) hs')
                (fun _ => le_rfl))) (fun _ => le_rfl))
          · rcases le_or_gt u c4.ubOf with h3 | h3
            · have hc3 : c3.lbOf = c3.ubOf := by rw [(B.upperBall_spec _).2.1, (B.upperBall_spec _).2.2]
              exact BUb_mono (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_left _ _)))
                (BUb_maxUb (BUb_maxUb (fun _ => le_rfl) (BUb_maxUb (fun _ => le_rfl)
                  (BUb_iBodyPanelUb hu0 (fun _ => by rw [hc3]; exact h2.le) (fun _ => h3) hs')))
                  (fun _ => le_rfl))
            · have hc4 : c4.lbOf = c4.ubOf := by rw [(B.upperBall_spec _).2.1, (B.upperBall_spec _).2.2]
              exact BUb_mono (le_max_right _ _)
                (BUb_maxUb (fun _ => le_rfl)
                  (BUb_iBodyPanelUb hu0 (fun _ => by rw [hc4]; exact h3.le) (BUb_upperBall hhi) hs'))
    exact BUb_bestUb h5 hClosed

end YuQ9.Cert.FourierSound


