-- Prove2me | Definitions.hex_8d.hex_ee.Def_YuQ9_Cert_Base97SoundTails
-- name    : YuQ9_Cert_Base97SoundTails
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-18T06:00:51.877657+00:00
-- url     : https://prove2.me/theorems/8deea5a3-7863-5b5b-b988-a3405ad2df85
-- title:
--   YuQ9.Cert.Base97SoundTails: verbatim lift of upstream YuQ9/Cert/Base97SoundTails.lean
-- statement:
--   Verbatim lift of upstream browse/YuQ9/Cert/Base97SoundTails.lean (0 bytes) into its own platform card. The upstream import list is mapped one-for-one onto platform cards (Definitions.Def_*) and Mathlib module imports are kept as they are; the body is otherwise byte-identical to upstream: 58 public constants, 23 private. Absolute-value bars are left exactly as upstream wrote them, because no module in this card's import closure defines its own abs - the notation resolves to Mathlib's abs on a linear ordered additive commutative group, as it does upstream. Verified against the 1332-card live universe: zero constant-vs-constant collisions. Part of the YuQ9/Headline downstream lane.

import Mathlib
import Definitions.hex_de.hex_39.Def_QStab_Fourier_HCAux
import Definitions.hex_95.hex_f4.Def_QStab_Fourier_Hypercontractive
import Definitions.hex_19.hex_cb.Def_YuHalf_Cert_Ball96Sound
import Definitions.hex_25.hex_06.Def_YuHalf_Cert_Data_C2_B4_Base
import Definitions.hex_cd.hex_7e.Def_YuQ9_Base97_Stein
import Definitions.hex_5e.hex_f2.Def_YuQ9_Base97_SteinCertSound
import Definitions.hex_a6.hex_7e.Def_YuQ9_Cert_Ball96ExtSound
import Definitions.hex_7b.hex_1e.Def_YuQ9_Cert_Base97EvalTails
import Definitions.hex_ab.hex_bd.Def_YuQ9_Tails_EP3
import Definitions.hex_98.hex_02.Def_YuQ9_Tails_LowBeta
import Definitions.hex_0e.hex_a2.Def_YuQ9_Tails_Weven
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
# `YuQ9.Cert.Base97SoundTails`: Soundness of Pure-`Init` Tail RHS Evaluators

Proves real-number soundness of every definition in `YuQ9.Cert.Base97EvalTails`:
1. Exact `RatPair` arithmetic & predicates (`qValid`, `qLe`, `qLt`, `qEq`, `qAdd`, `qSub`, `qMul`,
   `qNeg`, `qToB`), `gateB`, `rpow01Ball`, and upper-bound propagation helpers.
2. **Cubic Eaton–Pinelis (`ep3RhsBall_Bmem`, `ep3RhsBall_sound`)** against `YuQ9.Tails.ep3_abs_box`.
3. **Even-Degree Spectral Cap (`peanoSteinAlphaBall_sound`, `wevenCapBall_sound`,
   `wevenRhsBall_sound`, `wevenRow{1,2,3}RhsBall_sound`)** against `YuQ9.Tails.Weven`.
4. **Low-`β` Exponential Bounds (`expYUpperBall_sound`, `expYLowerBall_sound`)** against
   `YuQ9.Tails.{exp_y_upper, exp_y_lower_u0, exp_y_zero_alpha}`.
5. **Low-`β` Self-Adjoint `erf` Regression Error (`erfLinErrBall_sound`)** against
   `YuQ9.Tails.{erf_lin_bound, erf_lin_bound_zero_alpha}`.
-/

set_option autoImplicit false

namespace YuQ9.Cert.Base97Sound

open YuHalf.Cert YuQ9.Cert.Base97Eval QStab YuQ9.Tails

/-! ## 1. Exact `RatPair` & Ball96 Helper Soundness -/

/-- Exact real value of a `RatPair`. -/
noncomputable def ratReal (q : RatPair) : ℝ := (q.1 : ℝ) / (q.2 : ℝ)

lemma intBle_iff (a b : Int) : intBle a b = true ↔ a ≤ b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => simp [intBle, Nat.ble_eq]
    | negSucc n => simp [intBle]; omega
  | negSucc m =>
    cases b with
    | ofNat n => simp [intBle]; omega
    | negSucc n => simp [intBle, Nat.ble_eq]; omega

lemma intBlt_iff (a b : Int) : intBlt a b = true ↔ a < b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => simp [intBlt, Nat.blt_eq]
    | negSucc n => simp [intBlt]; omega
  | negSucc m =>
    cases b with
    | ofNat n => simp [intBlt]; omega
    | negSucc n => simp [intBlt, Nat.blt_eq]; omega

lemma intBeq_iff (a b : Int) : intBeq a b = true ↔ a = b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => simp [intBeq]
    | negSucc n => simp [intBeq]
  | negSucc m =>
    cases b with
    | ofNat n => simp [intBeq]
    | negSucc n => simp [intBeq]

lemma qValid_iff (q : RatPair) : qValid q = true ↔ 0 < q.2 := by
  unfold qValid; simp [Nat.blt_eq]

lemma qValid_pos_real {q : RatPair} (h : qValid q = true) : (0 : ℝ) < (q.2 : ℝ) :=
  Nat.cast_pos.mpr ((qValid_iff q).mp h)

lemma qLe_sound {x y : RatPair} (h : qLe x y = true) :
    qValid x = true ∧ qValid y = true ∧ ratReal x ≤ ratReal y := by
  unfold qLe at h
  obtain ⟨hx, hyz⟩ := band_eq_true_iff.mp h
  obtain ⟨hy, hle⟩ := band_eq_true_iff.mp hyz
  refine ⟨hx, hy, ?_⟩
  have hZ : x.1 * Int.ofNat y.2 ≤ y.1 * Int.ofNat x.2 := (intBle_iff _ _).mp hle
  have hR : (x.1 : ℝ) * (y.2 : ℝ) ≤ (y.1 : ℝ) * (x.2 : ℝ) := by exact_mod_cast hZ
  unfold ratReal
  exact (div_le_div_iff₀ (qValid_pos_real hx) (qValid_pos_real hy)).mpr hR

lemma qLt_sound {x y : RatPair} (h : qLt x y = true) :
    qValid x = true ∧ qValid y = true ∧ ratReal x < ratReal y := by
  unfold qLt at h
  obtain ⟨hx, hyz⟩ := band_eq_true_iff.mp h
  obtain ⟨hy, hlt⟩ := band_eq_true_iff.mp hyz
  refine ⟨hx, hy, ?_⟩
  have hZ : x.1 * Int.ofNat y.2 < y.1 * Int.ofNat x.2 := (intBlt_iff _ _).mp hlt
  have hR : (x.1 : ℝ) * (y.2 : ℝ) < (y.1 : ℝ) * (x.2 : ℝ) := by exact_mod_cast hZ
  unfold ratReal
  exact (div_lt_div_iff₀ (qValid_pos_real hx) (qValid_pos_real hy)).mpr hR

lemma qEq_iff {x y : RatPair} (hx : qValid x = true) (hy : qValid y = true) :
    qEq x y = true ↔ ratReal x = ratReal y := by
  unfold qEq
  rw [band_eq_true_iff, band_eq_true_iff, intBeq_iff]
  constructor
  · rintro ⟨_, _, heq⟩
    have hR : (x.1 : ℝ) * (y.2 : ℝ) = (y.1 : ℝ) * (x.2 : ℝ) := by exact_mod_cast heq
    unfold ratReal
    exact (div_eq_div_iff (qValid_pos_real hx).ne' (qValid_pos_real hy).ne').mpr hR
  · intro heq
    refine ⟨hx, hy, ?_⟩
    unfold ratReal at heq
    have hR : (x.1 : ℝ) * (y.2 : ℝ) = (y.1 : ℝ) * (x.2 : ℝ) :=
      (div_eq_div_iff (qValid_pos_real hx).ne' (qValid_pos_real hy).ne').mp heq
    exact_mod_cast hR

lemma qAdd_valid {x y : RatPair} (hx : qValid x = true) (hy : qValid y = true) :
    qValid (qAdd x y) = true := by
  rw [qValid_iff] at hx hy ⊢; exact Nat.mul_pos hx hy

lemma ratReal_qAdd {x y : RatPair} (hx : qValid x = true) (hy : qValid y = true) :
    ratReal (qAdd x y) = ratReal x + ratReal y := by
  have hx0 : (x.2 : ℝ) ≠ 0 := (qValid_pos_real hx).ne'
  have hy0 : (y.2 : ℝ) ≠ 0 := (qValid_pos_real hy).ne'
  show ((x.1 * (y.2 : ℤ) + y.1 * (x.2 : ℤ) : ℤ) : ℝ) / ((x.2 * y.2 : ℕ) : ℝ) =
    (x.1 : ℝ) / (x.2 : ℝ) + (y.1 : ℝ) / (y.2 : ℝ)
  push_cast; field_simp [hx0, hy0]

lemma ratReal_qSub {x y : RatPair} (hx : qValid x = true) (hy : qValid y = true) :
    ratReal (qSub x y) = ratReal x - ratReal y := by
  have hx0 : (x.2 : ℝ) ≠ 0 := (qValid_pos_real hx).ne'
  have hy0 : (y.2 : ℝ) ≠ 0 := (qValid_pos_real hy).ne'
  show ((x.1 * (y.2 : ℤ) - y.1 * (x.2 : ℤ) : ℤ) : ℝ) / ((x.2 * y.2 : ℕ) : ℝ) =
    (x.1 : ℝ) / (x.2 : ℝ) - (y.1 : ℝ) / (y.2 : ℝ)
  push_cast; field_simp [hx0, hy0]

lemma qMul_valid {x y : RatPair} (hx : qValid x = true) (hy : qValid y = true) :
    qValid (qMul x y) = true := by
  rw [qValid_iff] at hx hy ⊢; exact Nat.mul_pos hx hy

lemma ratReal_qMul (x y : RatPair) : ratReal (qMul x y) = ratReal x * ratReal y := by
  show ((x.1 * y.1 : ℤ) : ℝ) / ((x.2 * y.2 : ℕ) : ℝ) =
    ((x.1 : ℝ) / (x.2 : ℝ)) * ((y.1 : ℝ) / (y.2 : ℝ))
  push_cast; ring

lemma ratReal_qNeg (x : RatPair) : ratReal (qNeg x) = -ratReal x := by
  show ((-x.1 : ℤ) : ℝ) / (x.2 : ℝ) = -((x.1 : ℝ) / (x.2 : ℝ))
  push_cast; ring

lemma Bmem_qToB (q : RatPair) : Bmem (qToB q) (ratReal q) := by
  unfold qToB
  cases hq : qValid q
  · rw [bsel_false]; intro h; cases h
  · rw [bsel_true]; exact Bmem_ofRat q.1 q.2

lemma Bmem_gateB {cond : Bool} {a : B} {x : ℝ} (ha : Bmem a x) :
    Bmem (gateB cond a) x := by
  unfold gateB
  cases cond
  · rw [bsel_false]; intro h; cases h
  · rw [bsel_true]; exact ha

lemma gateB_ok_iff {cond : Bool} {a : B} :
    (gateB cond a).ok = true ↔ cond = true ∧ a.ok = true := by
  unfold gateB; cases cond <;> simp [bsel_true, bsel_false]

lemma Bmem_kappaB : Bmem kappaB YuQ9.Base97.Stein.kappa := by
  unfold kappaB YuQ9.Base97.Stein.kappa
  simpa using Bmem_ofRat 399 500

lemma Bmem_of_exactEq_zero {a : B} {x : ℝ} (heq : B.exactEq a B.zero = true) (ha : Bmem a x) :
    x = 0 :=
  B.exactEq_sound heq ha Bmem_zero

lemma Bmem_of_exactEq_one {a : B} {x : ℝ} (heq : B.exactEq a B.one = true) (ha : Bmem a x) :
    x = 1 :=
  B.exactEq_sound heq ha Bmem_one

lemma Bmem_rpow01Ball {muB eB : B} {μ e : ℝ} (hmu : Bmem muB μ) (he : Bmem eB e) :
    Bmem (rpow01Ball muB eB) (μ ^ e) := by
  unfold rpow01Ball
  cases h0 : B.exactEq muB B.zero
  · rw [bsel_false]
    cases h1 : B.exactEq muB B.one
    · rw [bsel_false]; exact Bmem_rpow hmu he
    · rw [bsel_true]
      have hμ1 : μ = 1 := Bmem_of_exactEq_one h1 hmu
      rw [hμ1, Real.one_rpow]
      intro _; exact (Bmem_one rfl)
  · rw [bsel_true]
    cases hp : B.pos eB
    · rw [bsel_false]; intro h; cases h
    · rw [bsel_true]
      have hμ0 : μ = 0 := Bmem_of_exactEq_zero h0 hmu
      have he0 : 0 < e := B.pos_sound hp he
      rw [hμ0, Real.zero_rpow he0.ne']
      intro _; exact Bin_zero

lemma Bmem_sqrt2PiBall : Bmem sqrt2PiBall (Real.sqrt (2 * Real.pi)) := by
  unfold sqrt2PiBall
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  exact Bmem_mul Bmem_sqrt2Ball Bmem_sqrtPiBall

lemma Bmem_stdNormalPdfBall {uB : B} {u : ℝ} (hu : Bmem uB u) :
    Bmem (stdNormalPdfBall uB) (stdNormalPdf u) := by
  unfold stdNormalPdfBall stdNormalPdf
  have h1 := Bmem_div (Bmem_exp (Bmem_scalePow2 (Bmem_neg (Bmem_sq hu)) (-1))) Bmem_sqrt2PiBall
  have heq : Real.exp (-(u ^ 2) * (2 : ℝ) ^ (-1 : Int)) / Real.sqrt (2 * Real.pi) =
      Real.exp (-(u ^ 2) / 2) / Real.sqrt (2 * Real.pi) := by
    congr 2; norm_num; ring
  rwa [heq] at h1

lemma Bmem_le_ubOf {a : B} {x : ℝ} (ha : Bmem a x) (hok : a.ok = true) : x ≤ a.ubOf :=
  ((Bin_iff_Icc a x).mp (ha hok)).2

lemma Bmem_lbOf_le {a : B} {x : ℝ} (ha : Bmem a x) (hok : a.ok = true) : a.lbOf ≤ x :=
  ((Bin_iff_Icc a x).mp (ha hok)).1

lemma Bin_ubOf (a : B) : Bin a a.ubOf := by
  rw [Bin_iff_Icc]
  refine ⟨?_, le_rfl⟩
  unfold B.lbOf B.ubOf
  have hrad : 0 ≤ a.rad := div_nonneg (Nat.cast_nonneg _) (by positivity)
  linarith

lemma add_ok_iff (a b : B) : (B.add a b).ok = true ↔ a.ok = true ∧ b.ok = true :=
  band_eq_true_iff

private lemma mk_ok (M R : ℕ) (k : Bool) : (B.mk M R k).ok = k := rfl

private lemma fromNonnegBounds_eq (lo hi : ℕ) (k : Bool) :
    B.fromNonnegBounds lo hi k =
      B.mk (Nat.add B.cO (Nat.shiftRight (Nat.add (Nat.add lo hi) 1) 1))
        (B.natMax
          (Nat.sub (Nat.shiftRight (Nat.add (Nat.add lo hi) 1) 1) lo)
          (Nat.sub hi (Nat.shiftRight (Nat.add (Nat.add lo hi) 1) 1)))
        k := rfl

private lemma fromNonnegBounds_ok (lo hi : Nat) (k : Bool) : (B.fromNonnegBounds lo hi k).ok = k :=
  (congrArg B.ok (fromNonnegBounds_eq lo hi k)).trans (mk_ok _ _ _)

private lemma bsel_ok_same (c : Bool) (x y : B) (k : Bool) (hx : x.ok = k) (hy : y.ok = k) :
    (bsel c x y).ok = k := by
  cases c
  · exact hy
  · exact hx

private lemma mulNonnegR_eq (a b : B) (k : Bool) :
    B.mulNonnegR a b k =
      bsel (bor (Nat.beq (B.hiNat a) 0) (Nat.beq (B.hiNat b) 0))
        ⟨B.cO, 0, k⟩
        (B.fromNonnegBounds
          (Nat.shiftRight (Nat.mul (B.loNat a) (B.loNat b)) 96)
          (Nat.add (Nat.shiftRight (Nat.mul (B.hiNat a) (B.hiNat b)) 96) 1)
          k) := rfl

private lemma mulNonnegR_ok (a b : B) (k : Bool) : (B.mulNonnegR a b k).ok = k :=
  (congrArg B.ok (mulNonnegR_eq a b k)).trans
    (bsel_ok_same _ _ _ k rfl (fromNonnegBounds_ok _ _ k))

private lemma mulR_ok (a b : B) (k : Bool) : (B.mulR a b k).ok = k := rfl

lemma mul_ok_iff (a b : B) : (B.mul a b).ok = true ↔ a.ok = true ∧ b.ok = true := by
  have hok : (B.mul a b).ok = band a.ok b.ok :=
    bsel_ok_same _ _ _ _ (mulNonnegR_ok a b _) (mulR_ok a b _)
  rw [hok]
  exact band_eq_true_iff

private lemma fromShifted_ok (lo hi sh : ℕ) (k : Bool) : (B.fromShifted lo hi sh k).ok = k := rfl

lemma max_ok_iff (a b : B) : (B.max a b).ok = true ↔ a.ok = true ∧ b.ok = true := by
  have hok : (B.max a b).ok = band a.ok b.ok := fromShifted_ok _ _ _ _
  rw [hok]
  exact band_eq_true_iff

private lemma absMax_eq (a : B) : a.absMax = B.mk (Nat.add B.cO (Nat.add (B.am a) a.R)) 0 a.ok := rfl

lemma absMax_ok (a : B) : a.absMax.ok = a.ok :=
  (congrArg B.ok (absMax_eq a)).trans (mk_ok _ _ _)

private lemma match_prod4_eq {α β γ δ ε : Type*} (a : α) (b : β) (c : γ) (d : δ)
    (f : α → β → γ → δ → ε) :
    (match (a, b, c, d) with | (a, b, c, d) => f a b c d) = f a b c d := rfl

private lemma Bmem_withOk {a : B} {x : ℝ} {c : Bool} (ha : Bmem a x) :
    Bmem ⟨a.M, a.R, band a.ok c⟩ x :=
  fun hk => ha (band_eq_true_iff.mp hk).1

private lemma bsel_le_ubOf {c : Bool} {a b : B} {x : ℝ}
    (ht : c = true → a.ok = true → x ≤ a.ubOf)
    (hf : c = false → b.ok = true → x ≤ b.ubOf)
    (hok : (bsel c a b).ok = true) : x ≤ (bsel c a b).ubOf := by
  cases c
  · exact hf rfl hok
  · exact ht rfl hok

private lemma withStrict_le_ubOf {a : B} {k : B → B} {x : ℝ}
    (h : ∀ v : B, v = a → (k v).ok = true → x ≤ (k v).ubOf)
    (hok : (B.withStrict a k).ok = true) : x ≤ (B.withStrict a k).ubOf := by
  rw [B.withStrict_eq] at hok ⊢
  exact h a rfl hok

lemma le_ubOf_add {a b : B} {x y : ℝ}
    (hx : a.ok = true → x ≤ a.ubOf) (hy : b.ok = true → y ≤ b.ubOf)
    (hok : (B.add a b).ok = true) : x + y ≤ (B.add a b).ubOf := by
  obtain ⟨ha, hb⟩ := (add_ok_iff a b).mp hok
  have hbin := Bmem_add (Bmem_of_Bin (Bin_ubOf a)) (Bmem_of_Bin (Bin_ubOf b)) hok
  have hub := ((Bin_iff_Icc _ _).mp hbin).2
  linarith [hx ha, hy hb]

lemma le_ubOf_mul_nonneg {a b : B} {x y : ℝ} (hx0 : 0 ≤ x) (hy0 : 0 ≤ y)
    (hx : a.ok = true → x ≤ a.ubOf) (hy : b.ok = true → y ≤ b.ubOf)
    (hok : (B.mul a b).ok = true) : x * y ≤ (B.mul a b).ubOf := by
  obtain ⟨ha, hb⟩ := (mul_ok_iff a b).mp hok
  have hbin := Bmem_mul (Bmem_of_Bin (Bin_ubOf a)) (Bmem_of_Bin (Bin_ubOf b)) hok
  have hub := ((Bin_iff_Icc _ _).mp hbin).2
  have hmul : x * y ≤ a.ubOf * b.ubOf := mul_le_mul (hx ha) (hy hb) hy0 (hx0.trans (hx ha))
  exact hmul.trans hub

/-! ## 2. Cubic Eaton–Pinelis Soundness (`YuQ9.Tails.EP3`) -/

/-- Exact `Ball96Ext` enclosure of `YuQ9.Tails.ep3Rhs`. -/
theorem ep3RhsBall_Bmem {tB vHiB : B} {t V_hi : ℝ}
    (ht : Bmem tB t) (hV : Bmem vHiB V_hi) :
    Bmem (ep3RhsBall tB vHiB) (ep3Rhs t V_hi) := by
  unfold ep3RhsBall
  cases htnn : B.nonneg tB
  · rw [bsel_false]; intro h; cases h
  · rw [bsel_true]
    cases hv0 : B.exactEq vHiB B.zero
    · rw [bsel_false]
      cases hvp : B.pos vHiB
      · rw [bsel_false]; intro h; cases h
      · rw [bsel_true, B.withStrict_eq, B.withStrict_eq, B.withStrict_eq]
        have hVpos : 0 < V_hi := B.pos_sound hvp hV
        unfold ep3Rhs
        rw [if_neg (not_le.mpr hVpos)]
        have hsv : Bmem (B.sqrt vHiB) (Real.sqrt V_hi) := Bmem_sqrt hV
        have hu : Bmem (B.div tB (B.sqrt vHiB)) (t / Real.sqrt V_hi) := Bmem_div ht hsv
        have hu2 : Bmem (B.sq (B.div tB (B.sqrt vHiB))) ((t / Real.sqrt V_hi) ^ 2) := Bmem_sq hu
        have hphi : Bmem (stdNormalPdfBall (B.div tB (B.sqrt vHiB))) (stdNormalPdf (t / Real.sqrt V_hi)) :=
          Bmem_stdNormalPdfBall hu
        have htail : Bmem (B.PhiNeg (B.div tB (B.sqrt vHiB))) (stdNormalTail (t / Real.sqrt V_hi)) :=
          Bmem_PhiNeg hu
        have hinner := Bmem_sub (Bmem_mul (Bmem_add hu2 Bmem_two) hphi)
          (Bmem_mul (Bmem_mul hu (Bmem_add hu2 Bmem_three)) htail)
        have hpref := Bmem_scalePow2 (Bmem_mul hV hsv) 1
        have hres := Bmem_mul hpref hinner
        have heq : (V_hi * Real.sqrt V_hi) * (2 : ℝ) ^ (1 : Int) *
            (((t / Real.sqrt V_hi) ^ 2 + 2) * stdNormalPdf (t / Real.sqrt V_hi) -
              t / Real.sqrt V_hi * ((t / Real.sqrt V_hi) ^ 2 + 3) * stdNormalTail (t / Real.sqrt V_hi)) =
            2 * V_hi * Real.sqrt V_hi *
              (((t / Real.sqrt V_hi) ^ 2 + 2) * stdNormalPdf (t / Real.sqrt V_hi) -
               t / Real.sqrt V_hi * ((t / Real.sqrt V_hi) ^ 2 + 3) * stdNormalTail (t / Real.sqrt V_hi)) := by
          simp only [zpow_one]; ring
        rw [heq] at hres
        exact hres
    · rw [bsel_true]
      have hVeq : V_hi = 0 := Bmem_of_exactEq_zero hv0 hV
      rw [hVeq]; unfold ep3Rhs; simp only [le_refl, ↓reduceIte]
      intro _; exact Bin_zero

/-- Soundness of `ep3RhsBall` against `YuQ9.Tails.ep3_abs_box`. -/
theorem ep3RhsBall_sound {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ℝ)
    {tB vHiB : B} {t V_hi : ℝ}
    (ht : Bmem tB t) (hV : Bmem vHiB V_hi) (hv_le : pow_sum a 2 ≤ V_hi)
    (hok : (ep3RhsBall tB vHiB).ok = true) :
    E (fun x => (max (|radSum a x| - t) 0) ^ 3) ≤ (ep3RhsBall tB vHiB).ubOf := by
  have htnn : 0 ≤ t := by
    unfold ep3RhsBall at hok
    cases h : B.nonneg tB
    · rw [h, bsel_false] at hok; cases hok
    · exact B.nonneg_sound h ht
  exact (ep3_abs_box a htnn hv_le).trans (Bmem_le_ubOf (ep3RhsBall_Bmem ht hV) hok)

/-! ## 3. Even-Degree Spectral Cap Soundness (`YuQ9.Tails.Weven`) -/

/-- Cauchy–Schwarz upper bound `E|Y| ≤ √v`. -/
private lemma E_abs_radSum_le_sqrt_v {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ℝ) :
    E (fun x => |radSum a x|) ≤ Real.sqrt (pow_sum a 2) := by
  have hcs := QStab.HC.E_mul_sq_le (fun _ : ι → Bool => (1 : ℝ)) (fun x => |radSum a x|)
  have h1 : E (fun _ : ι → Bool => (1 : ℝ) ^ 2) = 1 := by simp [E_const]
  have h2 : E (fun x => (1 : ℝ) * |radSum a x|) = E (fun x => |radSum a x|) := by simp
  have h3 : E (fun x => |radSum a x| ^ 2) = pow_sum a 2 := by
    simp_rw [sq_abs]; exact E_radSum_pow_two a
  rw [h1, h2, h3, one_mul] at hcs
  have hsq : E (fun x => |radSum a x|) ^ 2 ≤ Real.sqrt (pow_sum a 2) ^ 2 := by
    rwa [Real.sq_sqrt (QStab.HC.pow_sum_two_nonneg a)]
  exact le_of_sq_le_sq hsq (Real.sqrt_nonneg _)

/-- Soundness of `peanoSteinAlphaBall`: produces an enclosure of a valid Khintchine ratio
upper bound `α ≥ 0` with `E[|Y|] ≤ α √v`. -/
theorem peanoSteinAlphaBall_sound {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ℝ)
    {bHiB vLoB : B} {B_hi V_lo : ℝ}
    (hB : Bmem bHiB B_hi) (hVlo : Bmem vLoB V_lo)
    (hfc_le : ∀ i, |a i| ≤ B_hi) (hv_lo : V_lo ≤ pow_sum a 2) :
    ∃ α : ℝ, 0 ≤ α ∧ E (fun x => |radSum a x|) ≤ α * Real.sqrt (pow_sum a 2) ∧
      Bmem (peanoSteinAlphaBall bHiB vLoB) α := by
  unfold peanoSteinAlphaBall
  cases hok1 : band (B.nonneg bHiB) (B.pos vLoB)
  · rw [bsel_false]
    refine ⟨1, zero_le_one, by simpa using E_abs_radSum_le_sqrt_v a, ?_⟩
    intro _; exact Bmem_one rfl
  · rw [bsel_true, B.withStrict_eq]
    obtain ⟨hBnn, hVpos⟩ := band_eq_true_iff.mp hok1
    have hB0 : 0 ≤ B_hi := B.nonneg_sound hBnn hB
    have hV0 : 0 < V_lo := B.pos_sound hVpos hVlo
    have hv_pos : 0 < pow_sum a 2 := lt_of_lt_of_le hV0 hv_lo
    have hd2_mem : Bmem (B.div (B.sq bHiB) vLoB) (B_hi ^ 2 / V_lo) := Bmem_div (Bmem_sq hB) hVlo
    cases hlt : B.lt (B.div (B.sq bHiB) vLoB) B.one
    · rw [bsel_false]
      refine ⟨1, zero_le_one, by simpa using E_abs_radSum_le_sqrt_v a, ?_⟩
      intro _; exact Bmem_one rfl
    · rw [bsel_true, B.withStrict_eq]
      have hd2_lt1 : B_hi ^ 2 / V_lo < 1 := B.lt_sound hlt hd2_mem Bmem_one
      have hBpos : 0 < B_hi := by
        rcases eq_or_lt_of_le hB0 with rfl | hp
        · exfalso
          have ha0 : ∀ i, a i = 0 := fun i => abs_nonpos_iff.mp (hfc_le i)
          have : pow_sum a 2 = 0 := by unfold pow_sum; simp [ha0]
          linarith
        · exact hp
      set δ : ℝ := B_hi / Real.sqrt V_lo
      have hδ0 : 0 < δ := div_pos hBpos (Real.sqrt_pos.mpr hV0)
      have hδ2 : δ ^ 2 = B_hi ^ 2 / V_lo := by
        dsimp [δ]; rw [div_pow, Real.sq_sqrt hV0.le]
      have hδ1 : δ < 1 := by
        have hsq : δ ^ 2 < 1 ^ 2 := by rw [hδ2]; linarith
        nlinarith [hδ0]
      set u : ι → ℝ := fun i => a i / Real.sqrt (pow_sum a 2)
      have hnorm : pow_sum u 2 = 1 := by
        unfold pow_sum u
        simp_rw [div_pow, Real.sq_sqrt hv_pos.le]
        rw [← Finset.sum_div]; exact div_self hv_pos.ne'
      have hu_le : ∀ i, |u i| ≤ δ := fun i => by
        dsimp [u, δ]
        rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr hv_pos)]
        calc |a i| / Real.sqrt (pow_sum a 2) ≤ B_hi / Real.sqrt (pow_sum a 2) :=
              div_le_div_of_nonneg_right (hfc_le i) (Real.sqrt_nonneg _)
          _ ≤ B_hi / Real.sqrt V_lo :=
              div_le_div_of_nonneg_left hB0 (Real.sqrt_pos.mpr hV0) (Real.sqrt_le_sqrt hv_lo)
      have hkh := YuQ9.Base97.Stein.khintchine_stein_part2 hnorm hδ0 hδ1 hu_le
      have hE_u : E (fun x => |radSum a x|) = Real.sqrt (pow_sum a 2) * E (fun x => |radSum u x|) := by
        have hrew : (fun x => |radSum a x|) = fun x => Real.sqrt (pow_sum a 2) * |radSum u x| := by
          funext x
          have hs : radSum a x = Real.sqrt (pow_sum a 2) * radSum u x := by
            unfold radSum u; rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            have hne : Real.sqrt (pow_sum a 2) ≠ 0 := (Real.sqrt_pos.mpr hv_pos).ne'
            field_simp [hne]
          rw [hs, abs_mul, abs_of_pos (Real.sqrt_pos.mpr hv_pos)]
        rw [hrew, E_smul]
      set α : ℝ := min 1 (Real.sqrt (2 / Real.pi) *
        (1 + (1 / (2 * Real.sqrt (1 - B_hi ^ 2 / V_lo)) - 1 / 8) * (B_hi ^ 2 / V_lo)))
      have hα_nn : 0 ≤ α := by
        dsimp [α]; apply le_min zero_le_one
        have h1 : Real.sqrt (1 - B_hi ^ 2 / V_lo) ≤ 1 := by
          rw [Real.sqrt_le_one]
          have hnn : 0 ≤ B_hi ^ 2 / V_lo := by positivity
          linarith
        have h2 : 1 / 2 ≤ 1 / (2 * Real.sqrt (1 - B_hi ^ 2 / V_lo)) := by
          rw [div_le_div_iff₀ (by norm_num) (mul_pos (by norm_num) (Real.sqrt_pos.mpr (by linarith)))]
          linarith
        have : 0 ≤ B_hi ^ 2 / V_lo := by positivity
        exact mul_nonneg (Real.sqrt_nonneg _) (by nlinarith)
      have hE_le : E (fun x => |radSum a x|) ≤ α * Real.sqrt (pow_sum a 2) := by
        dsimp [α]; rw [min_mul_of_nonneg _ _ (Real.sqrt_nonneg _), one_mul]
        apply le_min (E_abs_radSum_le_sqrt_v a)
        rw [hE_u, mul_comm]
        apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
        rw [hδ2] at hkh
        simpa [YuQ9.Base97.Stein.a0] using hkh
      refine ⟨α, hα_nn, hE_le, ?_⟩
      have hsq := Bmem_sqrt (Bmem_sub Bmem_one hd2_mem)
      have h18 : Bmem (B.ofRat 1 8) (1 / 8 : ℝ) := by simpa using Bmem_ofRat 1 8
      have hcoeff := Bmem_sub (Bmem_inv (Bmem_scalePow2 hsq 1)) h18
      have hrhs := Bmem_mul Bmem_sqrt2DivPiBall (Bmem_add Bmem_one (Bmem_mul hcoeff hd2_mem))
      have hmin := Bmem_min Bmem_one hrhs
      have heq : min (1 : ℝ) (Real.sqrt (2 / Real.pi) *
          (1 + ((Real.sqrt (1 - B_hi ^ 2 / V_lo) * (2 : ℝ) ^ (1 : Int))⁻¹ - (1 : ℝ) / 8) *
            (B_hi ^ 2 / V_lo))) = α := by
        dsimp [α]; simp only [zpow_one, one_div]; ring_nf
      rw [heq] at hmin; exact hmin

/-- Soundness of parametric `wevenCapBall` against `YuQ9.Tails.{weven_cap, W_even_le_parseval}`. -/
theorem wevenCapBall_sound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {c : (ι → Bool) → ℝ} (hc : ∀ z, c z = -1 ∨ c z = 0 ∨ c z = 1) (hbal : E c = 0)
    {bLoB bHiB vLoB vHiB sigmaB alphaB : B} {B_lo B_hi V_lo V_hi σ α β : ℝ}
    (hBlo : Bmem bLoB B_lo) (hBhi : Bmem bHiB B_hi)
    (hVlo : Bmem vLoB V_lo) (hVhi : Bmem vHiB V_hi)
    (hσ : Bmem sigmaB σ) (hα : Bmem alphaB α)
    (hc2 : E (fun z => c z ^ 2) = 1 - β) (hβ_lo : B_lo ≤ β)
    (hfc_le : ∀ i, |fc c {i}| ≤ B_hi)
    (hv_lo : V_lo ≤ pow_sum (fun i => fc c {i}) 2)
    (hv_hi : pow_sum (fun i => fc c {i}) 2 ≤ V_hi)
    (hEabs : E (fun z => |radSum (fun i => fc c {i}) z|) ≤ α * Real.sqrt (pow_sum (fun i => fc c {i}) 2))
    (hok : (wevenCapBall bLoB bHiB vLoB vHiB sigmaB alphaB).ok = true) :
    W_even c ≤ (wevenCapBall bLoB bHiB vLoB vHiB sigmaB alphaB).ubOf := by
  unfold wevenCapBall at hok ⊢
  set okTriv := band (B.nonneg bLoB) (band (B.le bLoB bHiB) (band (B.nonneg vLoB) (B.le vLoB vHiB)))
  have htriv_true : okTriv = true := by
    cases h : okTriv
    · rw [h, bsel_false] at hok; cases hok
    · rfl
  rw [htriv_true, bsel_true] at hok ⊢
  have htriv_mem : Bmem (B.max B.zero (B.sub (B.sub B.one bLoB) vLoB)) (max 0 (1 - B_lo - V_lo)) :=
    Bmem_max Bmem_zero (Bmem_sub (Bmem_sub Bmem_one hBlo) hVlo)
  have hW_triv : W_even c ≤ max 0 (1 - B_lo - V_lo) :=
    le_trans (le_trans (W_even_le_parseval hbal hc2) (by linarith)) (le_max_right 0 _)
  cases hcond : band (B.pos bHiB) (band (B.pos sigmaB) (band (B.nonneg alphaB) (B.pos vLoB)))
  · simp only [hcond, bsel_false] at hok ⊢
    exact hW_triv.trans (Bmem_le_ubOf (Bmem_withOk htriv_mem) hok)
  · simp only [hcond, bsel_true, B.withStrict_eq] at hok ⊢
    obtain ⟨hBpos_b, h2⟩ := band_eq_true_iff.mp hcond
    obtain ⟨hσpos_b, h3⟩ := band_eq_true_iff.mp h2
    obtain ⟨hαnn_b, hVpos_b⟩ := band_eq_true_iff.mp h3
    have hBpos : 0 < B_hi := B.pos_sound hBpos_b hBhi
    have hσpos : 0 < σ := B.pos_sound hσpos_b hσ
    have hαnn : 0 ≤ α := B.nonneg_sound hαnn_b hα
    have hVpos : 0 < V_lo := B.pos_sound hVpos_b hVlo
    have hvStar_mem : Bmem (B.scalePow2 (B.sq alphaB) (-2)) (α ^ 2 / 4) := by
      have h := Bmem_scalePow2 (Bmem_sq hα) (-2)
      have heq : α ^ 2 * (2 : ℝ) ^ (-2 : Int) = α ^ 2 / 4 := by norm_num; ring
      rwa [heq] at h
    set v : ℝ := pow_sum (fun i => fc c {i}) 2
    have hg_exists : ∃ M_g : ℝ, α * Real.sqrt v - v ≤ M_g ∧
        Bmem (bsel (B.le (B.scalePow2 (B.sq alphaB) (-2)) vLoB)
                (B.sub (B.mul alphaB (B.sqrtNonneg vLoB)) vLoB)
                (bsel (B.le vHiB (B.scalePow2 (B.sq alphaB) (-2)))
                  (B.sub (B.mul alphaB (B.sqrtNonneg vHiB)) vHiB)
                  (B.scalePow2 (B.sq alphaB) (-2)))) M_g := by
      cases h1 : B.le (B.scalePow2 (B.sq alphaB) (-2)) vLoB
      · rw [bsel_false]
        cases h2' : B.le vHiB (B.scalePow2 (B.sq alphaB) (-2))
        · rw [bsel_false]
          refine ⟨α ^ 2 / 4, ?_, hvStar_mem⟩
          have hv0 : 0 ≤ v := QStab.HC.pow_sum_two_nonneg _
          have hsq : Real.sqrt v ^ 2 = v := Real.sq_sqrt hv0
          nlinarith [sq_nonneg (Real.sqrt v - α / 2)]
        · rw [bsel_true]
          have hle2 : V_hi ≤ α ^ 2 / 4 := B.le_sound h2' hVhi hvStar_mem
          have hle := alpha_sqrt_sub_self_le hαnn hVpos.le hv_lo hv_hi
          refine ⟨α * Real.sqrt V_hi - V_hi, ?_, Bmem_sub (Bmem_mul hα (Bmem_sqrtNonneg hVhi)) hVhi⟩
          split_ifs at hle with h1'
          · have hVeq : V_lo = V_hi := by
              have hle_lh : V_lo ≤ V_hi := hv_lo.trans hv_hi; linarith
            rw [← hVeq]; exact hle
          · exact hle
      · rw [bsel_true]
        have hle1 : α ^ 2 / 4 ≤ V_lo := B.le_sound h1 hvStar_mem hVlo
        have hle := alpha_sqrt_sub_self_le hαnn hVpos.le hv_lo hv_hi
        rw [if_pos hle1] at hle
        exact ⟨α * Real.sqrt V_lo - V_lo, hle, Bmem_sub (Bmem_mul hα (Bmem_sqrtNonneg hVlo)) hVlo⟩
    obtain ⟨M_g, hMg_ge, hMg_mem⟩ := hg_exists
    have hwev := weven_cap hc hbal hBpos hσpos hfc_le
    have ht1_le : (E (fun z => |radSum (fun i => fc c {i}) z|) - v) / (2 * σ) ≤ M_g / (2 * σ) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    have ht2_le : σ / Real.sqrt (σ ^ 2 + v) ≤ σ / Real.sqrt (σ ^ 2 + V_lo) :=
      div_le_div_of_nonneg_left hσpos.le (Real.sqrt_pos.mpr (by positivity))
        (Real.sqrt_le_sqrt (by linarith))
    have hW_bd : W_even c ≤ min (max 0 (1 - B_lo - V_lo))
        (M_g / (2 * σ) + σ / Real.sqrt (σ ^ 2 + V_lo) + 2 * stdNormalTail (Real.pi * σ / (2 * B_hi))) :=
      le_min hW_triv (by linarith)
    have ht1_mem := Bmem_div hMg_mem (Bmem_scalePow2 hσ 1)
    have ht1_eq : M_g / (σ * (2 : ℝ) ^ (1 : Int)) = M_g / (2 * σ) := by simp only [zpow_one]; ring
    rw [ht1_eq] at ht1_mem
    have ht2_mem : Bmem (B.div sigmaB (B.sqrt (B.add (B.sq sigmaB) vLoB)))
        (σ / Real.sqrt (σ ^ 2 + V_lo)) :=
      Bmem_div hσ (Bmem_sqrt (Bmem_add (Bmem_sq hσ) hVlo))
    have ht3_mem : Bmem (B.scalePow2 (B.PhiNeg (B.div (B.mul B.halfPiBall sigmaB) bHiB)) 1)
        (2 * stdNormalTail (Real.pi * σ / (2 * B_hi))) := by
      have h := Bmem_scalePow2 (Bmem_PhiNeg (Bmem_div (Bmem_mul Bmem_halfPiBall hσ) hBhi)) 1
      have heq : PhiNegReal ((Real.pi / 2) * σ / B_hi) * (2 : ℝ) ^ (1 : Int) =
          2 * stdNormalTail (Real.pi * σ / (2 * B_hi)) := by
        have harg : Real.pi / 2 * σ / B_hi = Real.pi * σ / (2 * B_hi) := by ring
        rw [harg]; change stdNormalTail _ * (2 : ℝ) ^ (1 : Int) = _; norm_num; ring
      rwa [heq] at h
    have hmin_mem := Bmem_min htriv_mem (Bmem_add (Bmem_add ht1_mem ht2_mem) ht3_mem)
    exact hW_bd.trans (Bmem_le_ubOf hmin_mem hok)

/-- Soundness of default box-uniform `wevenRhsBall`. -/
theorem wevenRhsBall_sound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {c : (ι → Bool) → ℝ} (hc : ∀ z, c z = -1 ∨ c z = 0 ∨ c z = 1) (hbal : E c = 0)
    {bLoB bHiB vLoB vHiB rHiB : B} {B_lo B_hi V_lo V_hi β : ℝ}
    (hBlo : Bmem bLoB B_lo) (hBhi : Bmem bHiB B_hi)
    (hVlo : Bmem vLoB V_lo) (hVhi : Bmem vHiB V_hi)
    (hc2 : E (fun z => c z ^ 2) = 1 - β) (hβ_lo : B_lo ≤ β)
    (hfc_le : ∀ i, |fc c {i}| ≤ B_hi)
    (hv_lo : V_lo ≤ pow_sum (fun i => fc c {i}) 2)
    (hv_hi : pow_sum (fun i => fc c {i}) 2 ≤ V_hi)
    (hok : (wevenRhsBall bLoB bHiB vLoB vHiB rHiB).ok = true) :
    W_even c ≤ (wevenRhsBall bLoB bHiB vLoB vHiB rHiB).ubOf := by
  unfold wevenRhsBall at hok ⊢
  obtain ⟨hR, hcap_ok⟩ := gateB_ok_iff.mp hok
  rw [gateB, hR, bsel_true]
  obtain ⟨α, _, hEabs, hα_mem⟩ :=
    peanoSteinAlphaBall_sound (fun i => fc c {i}) hBhi hVlo hfc_le hv_lo
  have hσ_mem : Bmem (B.max (B.ofRat 1 4) (B.sqrtNonneg vLoB)) (max (1 / 4) (Real.sqrt V_lo)) := by
    have h := Bmem_max (Bmem_ofRat 1 4) (Bmem_sqrtNonneg hVlo)
    simpa using h
  exact wevenCapBall_sound hc hbal hBlo hBhi hVlo hVhi hσ_mem hα_mem hc2 hβ_lo hfc_le hv_lo hv_hi
    hEabs hcap_ok

theorem wevenRow1RhsBall_sound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {r r₀ W_ev : ℝ} {r0B wevB : B}
    (hr0 : 0 ≤ r) (hrr₀ : r ≤ r₀) (hr₀1 : r₀ ≤ 1)
    {c d : (ι → Bool) → ℝ} (hcd : ∀ z, c z ^ 2 + d z = 1) (hbal : E c = 0)
    (hWev : W_even c ≤ W_ev) (hr0B : Bmem r0B r₀) (hwevB : Bmem wevB W_ev)
    (hok : (wevenRow1RhsBall r0B wevB).ok = true) :
    let a := T r c; let Y := radSum (fun i => fc c {i})
    E (fun z => a z ^ 2 + r₀ ^ 6 * d z - (r₀ ^ 2 - r₀ ^ 6) * Y z ^ 2) ≤
      (wevenRow1RhsBall r0B wevB).ubOf := by
  have hmem : Bmem (wevenRow1RhsBall r0B wevB) (r₀ ^ 6 + (r₀ ^ 4 - r₀ ^ 6) * W_ev) := by
    unfold wevenRow1RhsBall; rw [B.withStrict_eq, B.withStrict_eq]
    exact Bmem_add (Bmem_powNat hr0B 6) (Bmem_mul (Bmem_sub (Bmem_powNat hr0B 4) (Bmem_powNat hr0B 6)) hwevB)
  exact (weven_spectral_row1 hr0 hrr₀ hr₀1 hcd hbal hWev).trans (Bmem_le_ubOf hmem hok)

theorem wevenRow2RhsBall_sound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {r r₀ W_ev : ℝ} {r0B wevB : B}
    (hr0 : 0 ≤ r) (hrr₀ : r ≤ r₀) (hr₀1 : r₀ ≤ 1)
    {c d : (ι → Bool) → ℝ} (hcd : ∀ z, c z ^ 2 + d z = 1) (hbal : E c = 0)
    (hWev : W_even c ≤ W_ev) (hr0B : Bmem r0B r₀) (hwevB : Bmem wevB W_ev)
    (hok : (wevenRow2RhsBall r0B wevB).ok = true) :
    let a := T r c; let Y := radSum (fun i => fc c {i})
    E (fun z => c z * a z + r₀ ^ 3 * d z - (r₀ - r₀ ^ 3) * Y z ^ 2) ≤
      (wevenRow2RhsBall r0B wevB).ubOf := by
  have hmem : Bmem (wevenRow2RhsBall r0B wevB) (r₀ ^ 3 + (r₀ ^ 2 - r₀ ^ 3) * W_ev) := by
    unfold wevenRow2RhsBall; rw [B.withStrict_eq, B.withStrict_eq]
    exact Bmem_add (Bmem_powNat hr0B 3) (Bmem_mul (Bmem_sub (Bmem_sq hr0B) (Bmem_powNat hr0B 3)) hwevB)
  exact (weven_spectral_row2 hr0 hrr₀ hr₀1 hcd hbal hWev).trans (Bmem_le_ubOf hmem hok)

theorem wevenRow3RhsBall_sound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {r r₀ W_ev : ℝ} {r0B wevB : B}
    (hr0 : 0 ≤ r) (hrr₀ : r ≤ r₀) (hr₀1 : r₀ ≤ 1)
    {c : (ι → Bool) → ℝ} (hbal : E c = 0)
    (hWev : W_even c ≤ W_ev) (hr0B : Bmem r0B r₀) (hwevB : Bmem wevB W_ev)
    (hok : (wevenRow3RhsBall r0B wevB).ok = true) :
    let a := T r c; let Y := radSum (fun i => fc c {i})
    E (fun z => a z ^ 2 - r₀ ^ 3 * (c z * a z) - (r₀ ^ 2 - r₀ ^ 4) * Y z ^ 2) ≤
      (wevenRow3RhsBall r0B wevB).ubOf := by
  have hmem : Bmem (wevenRow3RhsBall r0B wevB) ((r₀ ^ 4 - r₀ ^ 5) * W_ev) := by
    unfold wevenRow3RhsBall; rw [B.withStrict_eq, B.withStrict_eq]
    exact Bmem_mul (Bmem_sub (Bmem_powNat hr0B 4) (Bmem_powNat hr0B 5)) hwevB
  exact (weven_spectral_row3 hr0 hrr₀ hr₀1 hbal hWev).trans (Bmem_le_ubOf hmem hok)

/-! ## 4. Low-`β` Exponential Bounds Soundness (`YuQ9.Tails.LowBeta`, Part 1) -/

/-- Soundness of `expYUpperBall` against `YuQ9.Tails.{exp_y_upper, exp_y_zero_alpha}`. -/
theorem expYUpperBall_sound {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ℝ)
    {gB alphaB vLoB : B} {g α V_lo : ℝ}
    (hgB : Bmem gB g) (hαB : Bmem alphaB α) (hVloB : Bmem vLoB V_lo)
    (hv_lo : V_lo ≤ pow_sum a 2) (ha_le : ∀ j, |a j| ≤ α)
    (hok : (expYUpperBall gB alphaB vLoB).ok = true) :
    E (fun z => Real.exp (-(g * radSum a z ^ 2))) ≤ (expYUpperBall gB alphaB vLoB).ubOf := by
  unfold expYUpperBall at hok ⊢
  cases hdom : band (B.pos gB) (B.nonneg vLoB)
  · simp only [hdom, bsel_false] at hok; cases hok
  · simp only [hdom, bsel_true, B.withStrict_eq] at hok ⊢
    obtain ⟨hg_b, hv_b⟩ := band_eq_true_iff.mp hdom
    have hg : 0 < g := B.pos_sound hg_b hgB
    have hV0 : 0 ≤ V_lo := B.nonneg_sound hv_b hVloB
    have hE_le1 : E (fun z => Real.exp (-(g * radSum a z ^ 2))) ≤ 1 := by
      calc E (fun z => Real.exp (-(g * radSum a z ^ 2)))
          ≤ E (fun _ : ι → Bool => (1 : ℝ)) :=
            E_mono fun z => Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
        _ = 1 := E_const 1
    have hmain_mem : Bmem (B.inv (B.sqrt (B.add B.one (B.scalePow2 (B.mul gB vLoB) 1))))
        (1 / Real.sqrt (1 + 2 * g * V_lo)) := by
      have h := Bmem_inv (Bmem_sqrt (Bmem_add Bmem_one (Bmem_scalePow2 (Bmem_mul hgB hVloB) 1)))
      have heq : (Real.sqrt (1 + g * V_lo * (2 : ℝ) ^ (1 : Int)))⁻¹ =
          1 / Real.sqrt (1 + 2 * g * V_lo) := by norm_num; ring_nf
      rwa [heq] at h
    cases h0 : B.exactEq alphaB B.zero
    · simp only [h0, bsel_false] at hok ⊢
      cases hp : B.pos alphaB
      · simp only [hp, bsel_false] at hok; cases hok
      · simp only [hp, bsel_true] at hok ⊢
        have hα : 0 < α := B.pos_sound hp hαB
        have hbd := le_min hE_le1 (exp_y_upper a hg hα hV0 hv_lo ha_le)
        have htail_mem : Bmem (B.erfc (B.div B.piBall (B.scalePow2 (B.mul alphaB (B.sqrt gB)) 2)))
            (erfc (Real.pi / (4 * α * Real.sqrt g))) := by
          have h := Bmem_erfc (Bmem_div Bmem_piBall (Bmem_scalePow2 (Bmem_mul hαB (Bmem_sqrt hgB)) 2))
          have heq : Real.pi / (α * Real.sqrt g * (2 : ℝ) ^ (2 : Int)) =
              Real.pi / (4 * α * Real.sqrt g) := by norm_num; ring
          rwa [heq] at h
        exact hbd.trans (Bmem_le_ubOf (Bmem_min Bmem_one (Bmem_add hmain_mem htail_mem)) hok)
    · simp only [h0, bsel_true] at hok ⊢
      have hα0 : α = 0 := Bmem_of_exactEq_zero h0 hαB
      rw [hα0] at ha_le
      have hbd := le_min hE_le1 (exp_y_zero_alpha a hg hV0 hv_lo (le_refl _) ha_le).2
      exact hbd.trans (Bmem_le_ubOf (Bmem_min Bmem_one (Bmem_withOk hmain_mem)) hok)

lemma Bmem_expYC0Ball :
    Bmem expYC0Ball ((-Real.log (Real.cos (5 / 4 : ℝ)) - (5 / 4 : ℝ) ^ 2 / 2) / (5 / 4 : ℝ) ^ 4) := by
  unfold expYC0Ball
  have hu0 : Bmem (B.ofRat 5 4) (5 / 4 : ℝ) := by simpa using Bmem_ofRat 5 4
  have h := Bmem_div (Bmem_sub (Bmem_neg (Bmem_log (Bmem_cos hu0)))
    (Bmem_scalePow2 (Bmem_sq hu0) (-1))) (Bmem_powNat hu0 4)
  have heq : (-Real.log (Real.cos (5 / 4 : ℝ)) - (5 / 4 : ℝ) ^ 2 * (2 : ℝ) ^ (-1 : Int)) / (5 / 4 : ℝ) ^ 4 =
      (-Real.log (Real.cos (5 / 4 : ℝ)) - (5 / 4 : ℝ) ^ 2 / 2) / (5 / 4 : ℝ) ^ 4 := by norm_num
  rwa [heq] at h

/-- Soundness of `expYLowerBall` against `YuQ9.Tails.{exp_y_lower_u0, exp_y_zero_alpha}`. -/
theorem expYLowerBall_sound {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ℝ)
    {gB alphaB vLoB vHiB : B} {g α V_lo V_hi : ℝ}
    (hgB : Bmem gB g) (hαB : Bmem alphaB α) (hVloB : Bmem vLoB V_lo) (hVhiB : Bmem vHiB V_hi)
    (hv_lo : V_lo ≤ pow_sum a 2) (hv_hi : pow_sum a 2 ≤ V_hi) (ha_le : ∀ j, |a j| ≤ α)
    (hok : (expYLowerBall gB alphaB vLoB vHiB).ok = true) :
    (expYLowerBall gB alphaB vLoB vHiB).lbOf ≤ E (fun z => Real.exp (-(g * radSum a z ^ 2))) := by
  unfold expYLowerBall at hok ⊢
  cases hdom : band (B.pos gB) (band (B.nonneg vLoB) (B.le vLoB vHiB))
  · simp only [hdom, bsel_false] at hok; cases hok
  · simp only [hdom, bsel_true, B.withStrict_eq] at hok ⊢
    obtain ⟨hg_b, hv_b⟩ := band_eq_true_iff.mp hdom
    obtain ⟨hv0_b, _⟩ := band_eq_true_iff.mp hv_b
    have hg : 0 < g := B.pos_sound hg_b hgB
    have hV0 : 0 ≤ V_lo := B.nonneg_sound hv0_b hVloB
    have hE_nn : 0 ≤ E (fun z => Real.exp (-(g * radSum a z ^ 2))) :=
      QStab.HC.E_nonneg_of fun _ => (Real.exp_pos _).le
    have hmain_mem : Bmem (B.inv (B.sqrt (B.add B.one (B.scalePow2 (B.mul gB vHiB) 1))))
        (1 / Real.sqrt (1 + 2 * g * V_hi)) := by
      have h := Bmem_inv (Bmem_sqrt (Bmem_add Bmem_one (Bmem_scalePow2 (Bmem_mul hgB hVhiB) 1)))
      have heq : (Real.sqrt (1 + g * V_hi * (2 : ℝ) ^ (1 : Int)))⁻¹ =
          1 / Real.sqrt (1 + 2 * g * V_hi) := by norm_num; ring_nf
      rwa [heq] at h
    cases h0 : B.exactEq alphaB B.zero
    · simp only [h0, bsel_false] at hok ⊢
      cases hp : B.pos alphaB
      · simp only [hp, bsel_false] at hok; cases hok
      · simp only [hp, bsel_true] at hok ⊢
        have hα : 0 < α := B.pos_sound hp hαB
        have hbd := max_le hE_nn (exp_y_lower_u0 a hg hα hV0 hv_lo hv_hi ha_le)
        set u0 : ℝ := 5 / 4
        set c0 : ℝ := (-Real.log (Real.cos u0) - u0 ^ 2 / 2) / u0 ^ 4
        set vPk : ℝ := min V_hi (max V_lo (1 / (3 * g)))
        set dPk : ℝ := 1 + 2 * g * vPk
        have hvPk_mem : Bmem (B.min vHiB (B.max vLoB (B.inv (B.mul B.three gB)))) vPk := by
          have h := Bmem_min hVhiB (Bmem_max hVloB (Bmem_inv (Bmem_mul Bmem_three hgB)))
          simpa [vPk, one_div] using h
        have hdPk_mem : Bmem (B.add B.one (B.scalePow2 (B.mul gB (B.min vHiB (B.max vLoB (B.inv (B.mul B.three gB))))) 1)) dPk := by
          have h := Bmem_add Bmem_one (Bmem_scalePow2 (Bmem_mul hgB hvPk_mem) 1)
          have heq : 1 + g * vPk * (2 : ℝ) ^ (1 : Int) = dPk := by dsimp [dPk]; norm_num; ring
          rwa [heq] at h
        have hhMax_mem := Bmem_div hvPk_mem (Bmem_mul (Bmem_sq hdPk_mem) (Bmem_sqrt hdPk_mem))
        have hcorr_mem := Bmem_mul (Bmem_mul (Bmem_mul Bmem_three Bmem_expYC0Ball) (Bmem_sq hαB))
          (Bmem_mul (Bmem_sq (Bmem_scalePow2 hgB 1)) hhMax_mem)
        have hcorr_eq : 3 * c0 * α ^ 2 * ((g * (2 : ℝ) ^ (1 : Int)) ^ 2 * (vPk / (dPk ^ 2 * Real.sqrt dPk))) =
            3 * c0 * α ^ 2 * (2 * g) ^ 2 * (vPk / (dPk ^ 2 * Real.sqrt dPk)) := by norm_num; ring
        rw [hcorr_eq] at hcorr_mem
        have hu0 : Bmem (B.ofRat 5 4) u0 := by simpa [u0] using Bmem_ofRat 5 4
        have htail_mem := Bmem_scalePow2 (Bmem_erfc (Bmem_div hu0 (Bmem_scalePow2 (Bmem_mul hαB (Bmem_sqrt hgB)) 1))) 1
        have htail_eq : erfcReal (u0 / (α * Real.sqrt g * (2 : ℝ) ^ (1 : Int))) * (2 : ℝ) ^ (1 : Int) =
            2 * erfc (u0 / (2 * α * Real.sqrt g)) := by
          have ha : u0 / (α * Real.sqrt g * (2 : ℝ) ^ (1 : Int)) = u0 / (2 * α * Real.sqrt g) := by
            norm_num; ring
          rw [ha]; change erfc _ * (2 : ℝ) ^ (1 : Int) = _; norm_num; ring
        rw [htail_eq] at htail_mem
        have hres := Bmem_max Bmem_zero (Bmem_sub (Bmem_sub hmain_mem hcorr_mem) htail_mem)
        exact (Bmem_lbOf_le hres hok).trans hbd
    · simp only [h0, bsel_true] at hok ⊢
      have hα0 : α = 0 := Bmem_of_exactEq_zero h0 hαB
      rw [hα0] at ha_le
      have hbd := max_le hE_nn (exp_y_zero_alpha a hg hV0 hv_lo hv_hi ha_le).1
      exact (Bmem_lbOf_le (Bmem_max Bmem_zero (Bmem_withOk hmain_mem)) hok).trans hbd

/-! ## 5. Low-`β` Self-Adjoint `erf` Regression Error Soundness (`YuQ9.Tails.LowBeta`, Part 2) -/

lemma Bmem_gammaSqBall {beta0B rB vB : B} {β₀ r v : ℝ}
    (hβ : Bmem beta0B β₀) (hr : Bmem rB r) (hv : Bmem vB v) :
    Bmem (gammaSqBall beta0B rB vB) (gammaSq β₀ r v) := by
  unfold gammaSqBall gammaSq
  rw [B.withStrict_eq, B.withStrict_eq]
  have h := Bmem_div (Bmem_mul (Bmem_sq hβ) (Bmem_sq hr))
    (Bmem_add Bmem_one (Bmem_scalePow2 (Bmem_mul (Bmem_mul (Bmem_sq hβ) (Bmem_sub Bmem_one (Bmem_sq hr))) hv) 1))
  have heq : β₀ ^ 2 * r ^ 2 / (1 + β₀ ^ 2 * (1 - r ^ 2) * v * (2 : ℝ) ^ (1 : Int)) =
      β₀ ^ 2 * r ^ 2 / (1 + 2 * β₀ ^ 2 * (1 - r ^ 2) * v) := by norm_num; ring
  rwa [heq] at h

lemma Bmem_betaStarBall {beta0B rLoB rHiB vLoB vHiB : B} {β₀ r_lo r_hi V_lo V_hi : ℝ}
    (hβ : Bmem beta0B β₀) (hrlo : Bmem rLoB r_lo) (hrhi : Bmem rHiB r_hi)
    (hVlo : Bmem vLoB V_lo) (hVhi : Bmem vHiB V_hi) :
    Bmem (betaStarBall beta0B rLoB rHiB vLoB vHiB) (betaStar β₀ r_lo r_hi V_lo V_hi) := by
  unfold betaStarBall betaStar
  exact Bmem_sqrt (Bmem_sqrt (Bmem_mul (Bmem_gammaSqBall hβ hrlo hVhi) (Bmem_gammaSqBall hβ hrhi hVlo)))

lemma Bmem_erfShiftPlainBall {beta0B rLoB rHiB vLoB vHiB : B} {β₀ r_lo r_hi V_lo V_hi : ℝ}
    (hβ : Bmem beta0B β₀) (hrlo : Bmem rLoB r_lo) (hrhi : Bmem rHiB r_hi)
    (hVlo : Bmem vLoB V_lo) (hVhi : Bmem vHiB V_hi) :
    Bmem (erfShiftPlainBall beta0B rLoB rHiB vLoB vHiB) (erfShiftPlain β₀ r_lo r_hi V_lo V_hi) := by
  unfold erfShiftPlainBall erfShiftPlain
  exact Bmem_div (Bmem_log (Bmem_div (Bmem_gammaSqBall hβ hrhi hVlo) (Bmem_gammaSqBall hβ hrlo hVhi)))
    Bmem_twoPiBall

lemma Bmem_erfShiftRefinedBall {beta0B rLoB rHiB vLoB vHiB alphaB : B} {β₀ r_lo r_hi V_lo V_hi α : ℝ}
    (hβ : Bmem beta0B β₀) (hrlo : Bmem rLoB r_lo) (hrhi : Bmem rHiB r_hi)
    (hVlo : Bmem vLoB V_lo) (hVhi : Bmem vHiB V_hi) (hα : Bmem alphaB α) :
    Bmem (erfShiftRefinedBall beta0B rLoB rHiB vLoB vHiB alphaB)
      (erfShiftRefined β₀ r_lo r_hi V_lo V_hi α) := by
  unfold erfShiftRefinedBall erfShiftRefined
  rw [B.withStrict_eq, B.withStrict_eq, B.withStrict_eq, B.withStrict_eq, B.withStrict_eq]
  have hgMin := Bmem_gammaSqBall hβ hrlo hVhi
  have hgMax := Bmem_gammaSqBall hβ hrhi hVlo
  have homS := Bmem_div Bmem_piBall (Bmem_scalePow2 hα 2)
  have homS_eq : Real.pi / (α * (2 : ℝ) ^ (2 : Int)) = Real.pi / (4 * α) := by norm_num; ring
  rw [homS_eq] at homS
  have ha0 := Bmem_div (Bmem_sq homS) (Bmem_scalePow2 hgMax 2)
  have ha0_eq : (Real.pi / (4 * α)) ^ 2 / (gammaSq β₀ r_hi V_lo * (2 : ℝ) ^ (2 : Int)) =
      (Real.pi / (4 * α)) ^ 2 / (4 * gammaSq β₀ r_hi V_lo) := by norm_num; ring
  rw [ha0_eq] at ha0
  have hinvS2 : Bmem (B.inv B.sqrt2Ball) (1 / Real.sqrt 2) := by
    have h := Bmem_inv Bmem_sqrt2Ball
    rwa [← one_div] at h
  have ht1 := Bmem_div (Bmem_log (Bmem_div hgMax hgMin))
    (Bmem_mul (Bmem_scalePow2 Bmem_sqrt2Ball 1) Bmem_piBall)
  have ht1_eq : Real.log (gammaSq β₀ r_hi V_lo / gammaSq β₀ r_lo V_hi) /
      (Real.sqrt 2 * (2 : ℝ) ^ (1 : Int) * Real.pi) =
      Real.log (gammaSq β₀ r_hi V_lo / gammaSq β₀ r_lo V_hi) / (2 * Real.sqrt 2 * Real.pi) := by
    norm_num; ring
  rw [ht1_eq] at ht1
  have ht2 := Bmem_mul (Bmem_sub Bmem_one hinvS2)
    (Bmem_div (Bmem_exp (Bmem_neg ha0)) (Bmem_mul Bmem_piBall ha0))
  exact Bmem_add ht1 ht2

lemma Bmem_erfShiftBall {beta0B rLoB rHiB vLoB vHiB alphaB : B} {β₀ r_lo r_hi V_lo V_hi α : ℝ}
    (hβ : Bmem beta0B β₀) (hrlo : Bmem rLoB r_lo) (hrhi : Bmem rHiB r_hi)
    (hVlo : Bmem vLoB V_lo) (hVhi : Bmem vHiB V_hi) (hα : Bmem alphaB α) :
    Bmem (erfShiftBall beta0B rLoB rHiB vLoB vHiB alphaB)
      (erfShiftBound β₀ r_lo r_hi V_lo V_hi α) :=
  Bmem_min (Bmem_erfShiftPlainBall hβ hrlo hrhi hVlo hVhi)
           (Bmem_erfShiftRefinedBall hβ hrlo hrhi hVlo hVhi hα)

lemma Bmem_erfTailBall {beta0B omCutB : B} {β₀ Ω_cut : ℝ}
    (hβ : Bmem beta0B β₀) (hΩ : Bmem omCutB Ω_cut) :
    Bmem (erfTailBall beta0B omCutB) (erfTailBound β₀ Ω_cut) := by
  unfold erfTailBall erfTailBound
  rw [B.withStrict_eq, B.withStrict_eq]
  have h := Bmem_mul
    (Bmem_div (Bmem_scalePow2 (Bmem_sq hβ) 3) (Bmem_mul Bmem_piBall (Bmem_sq hΩ)))
    (Bmem_exp (Bmem_neg (Bmem_div (Bmem_sq hΩ) (Bmem_scalePow2 (Bmem_sq hβ) 2))))
  have heq : β₀ ^ 2 * (2 : ℝ) ^ (3 : Int) / (Real.pi * Ω_cut ^ 2) *
      Real.exp (-(Ω_cut ^ 2 / (β₀ ^ 2 * (2 : ℝ) ^ (2 : Int)))) =
      8 * β₀ ^ 2 / (Real.pi * Ω_cut ^ 2) * Real.exp (-(Ω_cut ^ 2) / (4 * β₀ ^ 2)) := by
    norm_num; ring_nf
  rwa [heq] at h

private lemma erfPanelTermBall_eq
    (beta0B omMinB vLoB vHiB alphaB cA4MaxB kaB kbB waB wbB : B) (isPosWa : Bool) :
    erfPanelTermBall beta0B omMinB vLoB vHiB alphaB cA4MaxB kaB kbB waB wbB isPosWa =
    B.withStrict (B.sq beta0B) (fun b2 =>
      B.withStrict (B.sq alphaB) fun a2 =>
      B.withStrict (B.sq a2) fun a4 =>
      B.withStrict (B.sq wbB) fun wb2 =>
      B.withStrict (B.mul (B.mul vHiB a2) (B.mul wb2 wbB)) fun s4w =>
      B.withStrict (B.mul (B.scalePow2 (B.mul cA4MaxB s4w) (-1)) wbB) fun x4 =>
      B.withStrict (B.mul (B.mul (B.mul kaB vHiB) a4) (B.powNat wb2 3)) fun ea =>
      B.withStrict (B.exp (B.neg (B.div (B.sq waB) (B.scalePow2 b2 2)))) fun gw =>
      B.withStrict (B.sub wbB waB) fun dw =>
      B.mul (B.mul gw dw)
        (bsel (band isPosWa (B.le (B.ofInt 25) (B.add (B.scalePow2 x4 1) ea)))
          (B.div B.two waB)
          (B.withStrict (B.exp x4) fun ex4 =>
           B.withStrict (B.mul (B.mul vHiB a4) (B.sq wb2)) fun va4w4 =>
           bsel isPosWa
             (B.min (B.div B.two waB)
               (B.sqrtNonneg (B.mul (B.exp (B.neg (B.mul (B.mul omMinB vLoB) (B.sq waB))))
                 (B.add (B.add
                   (B.sq (B.mul (B.scalePow2 (B.mul cA4MaxB s4w) (-1)) ex4))
                   (B.mul (B.exp (B.add (B.scalePow2 x4 1) ea)) (B.mul kaB va4w4)))
                   (B.mul (B.scalePow2 ex4 1) (B.mul kbB va4w4))))))
             (B.sqrtNonneg (B.mul (B.exp (B.neg (B.mul (B.mul omMinB vLoB) (B.sq waB))))
               (B.add (B.add
                 (B.sq (B.mul (B.scalePow2 (B.mul cA4MaxB s4w) (-1)) ex4))
                 (B.mul (B.exp (B.add (B.scalePow2 x4 1) ea)) (B.mul kaB va4w4)))
                 (B.mul (B.scalePow2 ex4 1) (B.mul kbB va4w4)))))))) := rfl

private lemma erfPanelTermBall_core_eq
    (beta0B omMinB vLoB vHiB alphaB cA4MaxB kaB kbB waB wbB : B) (isPosWa : Bool)
    (b2 a2 a4 wb2 s4w x4 ea gw dw ex4 va4w4 : B)
    (hb2 : b2 = B.sq beta0B) (ha2 : a2 = B.sq alphaB) (ha4 : a4 = B.sq a2)
    (hwb2 : wb2 = B.sq wbB) (hs4w : s4w = B.mul (B.mul vHiB a2) (B.mul wb2 wbB))
    (hx4 : x4 = B.mul (B.scalePow2 (B.mul cA4MaxB s4w) (-1)) wbB)
    (hea : ea = B.mul (B.mul (B.mul kaB vHiB) a4) (B.powNat wb2 3))
    (hgw : gw = B.exp (B.neg (B.div (B.sq waB) (B.scalePow2 b2 2))))
    (hdw : dw = B.sub wbB waB)
    (hex4 : ex4 = B.exp x4) (hva4w4 : va4w4 = B.mul (B.mul vHiB a4) (B.sq wb2)) :
    erfPanelTermBall beta0B omMinB vLoB vHiB alphaB cA4MaxB kaB kbB waB wbB isPosWa =
    B.mul (B.mul gw dw)
      (bsel (band isPosWa (B.le (B.ofInt 25) (B.add (B.scalePow2 x4 1) ea)))
        (B.div B.two waB)
        (bsel isPosWa
          (B.min (B.div B.two waB)
            (B.sqrtNonneg (B.mul (B.exp (B.neg (B.mul (B.mul omMinB vLoB) (B.sq waB))))
              (B.add (B.add
                (B.sq (B.mul (B.scalePow2 (B.mul cA4MaxB s4w) (-1)) ex4))
                (B.mul (B.exp (B.add (B.scalePow2 x4 1) ea)) (B.mul kaB va4w4)))
                (B.mul (B.scalePow2 ex4 1) (B.mul kbB va4w4))))))
          (B.sqrtNonneg (B.mul (B.exp (B.neg (B.mul (B.mul omMinB vLoB) (B.sq waB))))
            (B.add (B.add
              (B.sq (B.mul (B.scalePow2 (B.mul cA4MaxB s4w) (-1)) ex4))
              (B.mul (B.exp (B.add (B.scalePow2 x4 1) ea)) (B.mul kaB va4w4)))
              (B.mul (B.scalePow2 ex4 1) (B.mul kbB va4w4))))))) := by
  rw [erfPanelTermBall_eq, ← hb2, B.withStrict_eq, ← ha2, B.withStrict_eq,
      ← ha4, B.withStrict_eq, ← hwb2, B.withStrict_eq, ← hs4w, B.withStrict_eq,
      ← hx4, B.withStrict_eq, ← hea, B.withStrict_eq, ← hgw, B.withStrict_eq,
      ← hdw, B.withStrict_eq, ← hex4, B.withStrict_eq, ← hva4w4, B.withStrict_eq]

private lemma erfPanelTermBall_le_ubOf_core
    {omMinB vLoB cA4MaxB kaB kbB waB : B}
    {s4wB x4B eaB gwB dwB ex4B va4w4B : B}
    {β₀ ω_min V_lo V_hi α cA4_max KA KB wa wb : ℝ} {isPosWa : Bool}
    (hω : Bmem omMinB ω_min) (hVlo : Bmem vLoB V_lo)
    (hcA4 : Bmem cA4MaxB cA4_max) (hKA : Bmem kaB KA) (hKB : Bmem kbB KB)
    (hwa : Bmem waB wa)
    (hs4_mem : Bmem s4wB (V_hi * α ^ 2 * wb ^ 3))
    (hx4_mem : Bmem x4B ((1 / 2) * cA4_max * (V_hi * α ^ 2 * wb ^ 3) * wb))
    (hea_mem : Bmem eaB (KA * V_hi * α ^ 4 * wb ^ 6))
    (hgw_mem : Bmem gwB (Real.exp (-(wa ^ 2) / (4 * β₀ ^ 2))))
    (hdw_mem : Bmem dwB (wb - wa))
    (hex4 : Bmem ex4B (Real.exp ((1 / 2) * cA4_max * (V_hi * α ^ 2 * wb ^ 3) * wb)))
    (hva4w4 : Bmem va4w4B (V_hi * α ^ 4 * wb ^ 4))
    (hpos : isPosWa = true ↔ 0 < wa) (hwb_ge : wa ≤ wb)
    (hok : (B.mul (B.mul gwB dwB)
      (bsel (band isPosWa (B.le (B.ofInt 25) (B.add (B.scalePow2 x4B 1) eaB)))
        (B.div B.two waB)
        (bsel isPosWa
          (B.min (B.div B.two waB)
            (B.sqrtNonneg (B.mul (B.exp (B.neg (B.mul (B.mul omMinB vLoB) (B.sq waB))))
              (B.add (B.add
                (B.sq (B.mul (B.scalePow2 (B.mul cA4MaxB s4wB) (-1)) ex4B))
                (B.mul (B.exp (B.add (B.scalePow2 x4B 1) eaB)) (B.mul kaB va4w4B)))
                (B.mul (B.scalePow2 ex4B 1) (B.mul kbB va4w4B))))))
          (B.sqrtNonneg (B.mul (B.exp (B.neg (B.mul (B.mul omMinB vLoB) (B.sq waB))))
            (B.add (B.add
              (B.sq (B.mul (B.scalePow2 (B.mul cA4MaxB s4wB) (-1)) ex4B))
              (B.mul (B.exp (B.add (B.scalePow2 x4B 1) eaB)) (B.mul kaB va4w4B)))
              (B.mul (B.scalePow2 ex4B 1) (B.mul kbB va4w4B)))))))).ok = true) :
    erfPanelTerm β₀ ω_min V_lo V_hi α cA4_max KA KB wa wb ≤
      (B.mul (B.mul gwB dwB)
      (bsel (band isPosWa (B.le (B.ofInt 25) (B.add (B.scalePow2 x4B 1) eaB)))
        (B.div B.two waB)
        (bsel isPosWa
          (B.min (B.div B.two waB)
            (B.sqrtNonneg (B.mul (B.exp (B.neg (B.mul (B.mul omMinB vLoB) (B.sq waB))))
              (B.add (B.add
                (B.sq (B.mul (B.scalePow2 (B.mul cA4MaxB s4wB) (-1)) ex4B))
                (B.mul (B.exp (B.add (B.scalePow2 x4B 1) eaB)) (B.mul kaB va4w4B)))
                (B.mul (B.scalePow2 ex4B 1) (B.mul kbB va4w4B))))))
          (B.sqrtNonneg (B.mul (B.exp (B.neg (B.mul (B.mul omMinB vLoB) (B.sq waB))))
            (B.add (B.add
              (B.sq (B.mul (B.scalePow2 (B.mul cA4MaxB s4wB) (-1)) ex4B))
              (B.mul (B.exp (B.add (B.scalePow2 x4B 1) eaB)) (B.mul kaB va4w4B)))
              (B.mul (B.scalePow2 ex4B 1) (B.mul kbB va4w4B)))))))).ubOf := by
  set S4_w : ℝ := V_hi * α ^ 2 * wb ^ 3
  set x4 : ℝ := (1 / 2) * cA4_max * S4_w * wb
  set EA : ℝ := KA * V_hi * α ^ 4 * wb ^ 6
  set gw : ℝ := Real.exp (-(wa ^ 2) / (4 * β₀ ^ 2))
  set dw : ℝ := wb - wa
  have hpref_mem := Bmem_mul hgw_mem hdw_mem
  have hpref_nn : 0 ≤ gw * dw := mul_nonneg (Real.exp_pos _).le (by dsimp [dw]; linarith)
  set rad : ℝ := Real.exp (-(ω_min * V_lo * wa ^ 2)) *
    (((1 / 2) * cA4_max * S4_w * Real.exp x4) ^ 2 +
     Real.exp (2 * x4 + EA) * (KA * V_hi * α ^ 4 * wb ^ 4) +
     2 * Real.exp x4 * (KB * V_hi * α ^ 4 * wb ^ 4))
  set ratioR : ℝ := if 0 < wa then min (2 / wa) (Real.sqrt rad) else Real.sqrt rad
  have hratio_nn : 0 ≤ ratioR := by
    dsimp [ratioR]; split_ifs with hw
    · exact le_min (by positivity) (Real.sqrt_nonneg _)
    · exact Real.sqrt_nonneg _
  have hterm_eq : erfPanelTerm β₀ ω_min V_lo V_hi α cA4_max KA KB wa wb = gw * dw * ratioR := rfl
  rw [hterm_eq]
  refine le_ubOf_mul_nonneg hpref_nn hratio_nn (Bmem_le_ubOf hpref_mem) ?_ hok
  intro hrat_ok
  refine bsel_le_ubOf ?_ ?_ hrat_ok
  · intro hfast hdiv_ok
    have hwa_pos : 0 < wa := hpos.mp (band_eq_true_iff.mp hfast).1
    have hrat_le : ratioR ≤ 2 / wa := by
      dsimp [ratioR]; rw [if_pos hwa_pos]; exact min_le_left _ _
    exact hrat_le.trans (Bmem_le_ubOf (Bmem_div Bmem_two hwa) hdiv_ok)
  · intro _ hbr_ok
    have ht1 := Bmem_sq (Bmem_mul (Bmem_scalePow2 (Bmem_mul hcA4 hs4_mem) (-1)) hex4)
    rw [show (cA4_max * S4_w * (2 : ℝ) ^ (-1 : Int) * Real.exp x4) ^ 2 =
        ((1 / 2) * cA4_max * S4_w * Real.exp x4) ^ 2 by simp only [zpow_neg_one]; ring] at ht1
    have ht2 := Bmem_mul (Bmem_exp (Bmem_add (Bmem_scalePow2 hx4_mem 1) hea_mem)) (Bmem_mul hKA hva4w4)
    rw [show Real.exp (x4 * (2 : ℝ) ^ (1 : Int) + EA) * (KA * (V_hi * α ^ 4 * wb ^ 4)) =
        Real.exp (2 * x4 + EA) * (KA * V_hi * α ^ 4 * wb ^ 4) by simp only [zpow_one]; ring_nf] at ht2
    have ht3 := Bmem_mul (Bmem_scalePow2 hex4 1) (Bmem_mul hKB hva4w4)
    rw [show Real.exp x4 * (2 : ℝ) ^ (1 : Int) * (KB * (V_hi * α ^ 4 * wb ^ 4)) =
        2 * Real.exp x4 * (KB * V_hi * α ^ 4 * wb ^ 4) by simp only [zpow_one]; ring] at ht3
    have he0 := Bmem_exp (Bmem_neg (Bmem_mul (Bmem_mul hω hVlo) (Bmem_sq hwa)))
    have hsqRad := Bmem_sqrtNonneg (Bmem_mul he0 (Bmem_add (Bmem_add ht1 ht2) ht3))
    refine bsel_le_ubOf ?_ ?_ hbr_ok
    · intro hp hmin_ok
      have hwa_pos : 0 < wa := hpos.mp hp
      dsimp [ratioR]; rw [if_pos hwa_pos]
      exact Bmem_le_ubOf (Bmem_min (Bmem_div Bmem_two hwa) hsqRad) hmin_ok
    · intro hp hsq_ok
      have hnot : ¬ (0 < wa) := fun h => by have := hpos.mpr h; rw [hp] at this; cases this
      dsimp [ratioR]; rw [if_neg hnot]
      exact Bmem_le_ubOf hsqRad hsq_ok

/-- Upper-bound soundness of a single panel `erfPanelTermBall`. -/
lemma erfPanelTermBall_le_ubOf
    {beta0B omMinB vLoB vHiB alphaB cA4MaxB kaB kbB waB wbB : B}
    {β₀ ω_min V_lo V_hi α cA4_max KA KB wa wb : ℝ} {isPosWa : Bool}
    (hβ : Bmem beta0B β₀) (hω : Bmem omMinB ω_min)
    (hVlo : Bmem vLoB V_lo) (hVhi : Bmem vHiB V_hi)
    (hα : Bmem alphaB α) (hcA4 : Bmem cA4MaxB cA4_max)
    (hKA : Bmem kaB KA) (hKB : Bmem kbB KB)
    (hwa : Bmem waB wa) (hwb : Bmem wbB wb)
    (hpos : isPosWa = true ↔ 0 < wa) (hwb_ge : wa ≤ wb)
    (hok : (erfPanelTermBall beta0B omMinB vLoB vHiB alphaB cA4MaxB kaB kbB waB wbB isPosWa).ok = true) :
    erfPanelTerm β₀ ω_min V_lo V_hi α cA4_max KA KB wa wb ≤
      (erfPanelTermBall beta0B omMinB vLoB vHiB alphaB cA4MaxB kaB kbB waB wbB isPosWa).ubOf := by
  have hstep :
      ∀ (b2 : B), b2 = B.sq beta0B →
      ∀ (a2 : B), a2 = B.sq alphaB →
      ∀ (a4 : B), a4 = B.sq a2 →
      ∀ (wb2 : B), wb2 = B.sq wbB →
      ∀ (s4w : B), s4w = B.mul (B.mul vHiB a2) (B.mul wb2 wbB) →
      ∀ (x4 : B), x4 = B.mul (B.scalePow2 (B.mul cA4MaxB s4w) (-1)) wbB →
      ∀ (ea : B), ea = B.mul (B.mul (B.mul kaB vHiB) a4) (B.powNat wb2 3) →
      ∀ (gw : B), gw = B.exp (B.neg (B.div (B.sq waB) (B.scalePow2 b2 2))) →
      ∀ (dw : B), dw = B.sub wbB waB →
      ∀ (ex4 : B), ex4 = B.exp x4 →
      ∀ (va4w4 : B), va4w4 = B.mul (B.mul vHiB a4) (B.sq wb2) →
      erfPanelTerm β₀ ω_min V_lo V_hi α cA4_max KA KB wa wb ≤
        (erfPanelTermBall beta0B omMinB vLoB vHiB alphaB cA4MaxB kaB kbB waB wbB isPosWa).ubOf := by
    intro b2 hb2 a2 ha2 a4 ha4 wb2 hwb2 s4w hs4w x4 hx4 ea hea gw hgw dw hdw ex4 hex4 va4w4 hva4w4
    have hcore := erfPanelTermBall_core_eq beta0B omMinB vLoB vHiB alphaB cA4MaxB kaB kbB waB wbB isPosWa
      b2 a2 a4 wb2 s4w x4 ea gw dw ex4 va4w4 hb2 ha2 ha4 hwb2 hs4w hx4 hea hgw hdw hex4 hva4w4
    rw [hcore] at hok ⊢
    have hb2_mem : Bmem b2 (β₀ ^ 2) := hb2 ▸ Bmem_sq hβ
    have ha2_mem : Bmem a2 (α ^ 2) := ha2 ▸ Bmem_sq hα
    have ha4_mem : Bmem a4 ((α ^ 2) ^ 2) := ha4 ▸ Bmem_sq ha2_mem
    have hwb2_mem : Bmem wb2 (wb ^ 2) := hwb2 ▸ Bmem_sq hwb
    have hs4_mem : Bmem s4w (V_hi * α ^ 2 * wb ^ 3) := by
      have h := Bmem_mul (Bmem_mul hVhi ha2_mem) (Bmem_mul hwb2_mem hwb)
      rw [show V_hi * α ^ 2 * (wb ^ 2 * wb) = V_hi * α ^ 2 * wb ^ 3 by ring] at h
      exact hs4w ▸ h
    have hx4_mem : Bmem x4 ((1 / 2) * cA4_max * (V_hi * α ^ 2 * wb ^ 3) * wb) := by
      have h := Bmem_mul (Bmem_scalePow2 (Bmem_mul hcA4 hs4_mem) (-1)) hwb
      rw [show cA4_max * (V_hi * α ^ 2 * wb ^ 3) * (2 : ℝ) ^ (-1 : Int) * wb =
          (1 / 2) * cA4_max * (V_hi * α ^ 2 * wb ^ 3) * wb by simp only [zpow_neg_one]; ring] at h
      exact hx4 ▸ h
    have hea_mem : Bmem ea (KA * V_hi * α ^ 4 * wb ^ 6) := by
      have h := Bmem_mul (Bmem_mul (Bmem_mul hKA hVhi) ha4_mem) (Bmem_powNat hwb2_mem 3)
      rw [show KA * V_hi * (α ^ 2) ^ 2 * (wb ^ 2) ^ 3 = KA * V_hi * α ^ 4 * wb ^ 6 by ring] at h
      exact hea ▸ h
    have hgw_mem : Bmem gw (Real.exp (-(wa ^ 2) / (4 * β₀ ^ 2))) := by
      have h := Bmem_exp (Bmem_neg (Bmem_div (Bmem_sq hwa) (Bmem_scalePow2 hb2_mem 2)))
      rw [show Real.exp (-(wa ^ 2 / (β₀ ^ 2 * (2 : ℝ) ^ (2 : Int)))) =
          Real.exp (-(wa ^ 2) / (4 * β₀ ^ 2)) by norm_num; ring_nf] at h
      exact hgw ▸ h
    have hdw_mem : Bmem dw (wb - wa) := hdw ▸ Bmem_sub hwb hwa
    have hex4_mem : Bmem ex4 (Real.exp ((1 / 2) * cA4_max * (V_hi * α ^ 2 * wb ^ 3) * wb)) :=
      hex4 ▸ Bmem_exp hx4_mem
    have hva4w4_mem : Bmem va4w4 (V_hi * α ^ 4 * wb ^ 4) := by
      have h := Bmem_mul (Bmem_mul hVhi ha4_mem) (Bmem_sq hwb2_mem)
      rw [show V_hi * (α ^ 2) ^ 2 * (wb ^ 2) ^ 2 = V_hi * α ^ 4 * wb ^ 4 by ring] at h
      exact hva4w4 ▸ h
    exact erfPanelTermBall_le_ubOf_core hω hVlo hcA4 hKA hKB hwa hs4_mem hx4_mem hea_mem
      hgw_mem hdw_mem hex4_mem hva4w4_mem hpos hwb_ge hok
  exact hstep _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl

/-- Uniform `n`-panel list `[(k * step, (k + 1) * step) | k = 0..m-1]`. -/
def uniformPanels (step : ℝ) : ℕ → List (ℝ × ℝ)
  | 0 => []
  | k + 1 => uniformPanels step k ++ [((k : ℝ) * step, ((k + 1 : ℕ) : ℝ) * step)]

lemma isPanelCover_append {a b c : ℝ} {p1 p2 : List (ℝ × ℝ)}
    (h1 : IsPanelCover a b p1) (h2 : IsPanelCover b c p2) :
    IsPanelCover a c (p1 ++ p2) := by
  induction h1 with
  | nil _ => simpa using h2
  | cons hab _ ih => exact IsPanelCover.cons hab (ih h2)

lemma isPanelCover_uniformPanels {step : ℝ} (hstep : 0 ≤ step) :
    ∀ m : ℕ, IsPanelCover 0 ((m : ℝ) * step) (uniformPanels step m)
  | 0 => by simp [uniformPanels]; exact IsPanelCover.nil 0
  | k + 1 => by
    unfold uniformPanels
    refine isPanelCover_append (isPanelCover_uniformPanels hstep k) ?_
    refine IsPanelCover.cons ?_ (IsPanelCover.nil _)
    push_cast; nlinarith

private lemma erfDiscUniformAux_zero_eq
    (beta0B omMinB vLoB vHiB alphaB cA4MaxB kaB kbB stepB acc : B) :
    erfDiscUniformAux beta0B omMinB vLoB vHiB alphaB cA4MaxB kaB kbB stepB 0 acc = acc := rfl

private lemma erfDiscUniformAux_succ_eq
    (beta0B omMinB vLoB vHiB alphaB cA4MaxB kaB kbB stepB : B) (k : ℕ) (acc : B) :
    erfDiscUniformAux beta0B omMinB vLoB vHiB alphaB cA4MaxB kaB kbB stepB (k + 1) acc =
    B.withStrict (erfPanelTermBall beta0B omMinB vLoB vHiB alphaB cA4MaxB kaB kbB
        (B.mul (B.ofInt (Int.ofNat k)) stepB)
        (B.mul (B.ofInt (Int.ofNat (Nat.add k 1))) stepB) (Nat.blt 0 k))
      (fun term =>
       B.withStrict (B.add acc term) fun acc' =>
       erfDiscUniformAux beta0B omMinB vLoB vHiB alphaB cA4MaxB kaB kbB stepB k acc') := rfl

lemma erfDiscUniformAux_le_ubOf
    {beta0B omMinB vLoB vHiB alphaB cA4MaxB kaB kbB stepB : B}
    {β₀ ω_min V_lo V_hi α cA4_max KA KB step : ℝ}
    (hβ : Bmem beta0B β₀) (hω : Bmem omMinB ω_min)
    (hVlo : Bmem vLoB V_lo) (hVhi : Bmem vHiB V_hi)
    (hα : Bmem alphaB α) (hcA4 : Bmem cA4MaxB cA4_max)
    (hKA : Bmem kaB KA) (hKB : Bmem kbB KB)
    (hstep : Bmem stepB step) (hstep_pos : 0 < step) :
    ∀ (rem : ℕ) (accB : B) (acc : ℝ),
      (accB.ok = true → acc ≤ accB.ubOf) →
      (erfDiscUniformAux beta0B omMinB vLoB vHiB alphaB cA4MaxB kaB kbB stepB rem accB).ok = true →
      acc + ((uniformPanels step rem).map fun p =>
        erfPanelTerm β₀ ω_min V_lo V_hi α cA4_max KA KB p.1 p.2).sum ≤
      (erfDiscUniformAux beta0B omMinB vLoB vHiB alphaB cA4MaxB kaB kbB stepB rem accB).ubOf
  | 0, accB, acc, hacc, hok => by
    rw [erfDiscUniformAux_zero_eq] at hok ⊢
    simp only [uniformPanels, List.map_nil, List.sum_nil, add_zero]
    exact hacc hok
  | k + 1, accB, acc, hacc, hok => by
    rw [erfDiscUniformAux_succ_eq] at hok ⊢
    refine withStrict_le_ubOf (fun termB hterm_eq hok => ?_) hok
    refine withStrict_le_ubOf (fun acc'B hacc'_eq hok => ?_) hok
    have hk_mem : Bmem (B.ofInt (Int.ofNat k)) (k : ℝ) := by
      have h := Bmem_ofInt (Int.ofNat k)
      rw [show ((Int.ofNat k : ℤ) : ℝ) = (k : ℝ) by simp] at h; exact h
    have hk1_mem : Bmem (B.ofInt (Int.ofNat (Nat.add k 1))) (((k + 1 : ℕ) : ℝ)) := by
      have h := Bmem_ofInt (Int.ofNat (Nat.add k 1))
      rw [show ((Int.ofNat (Nat.add k 1) : ℤ) : ℝ) = ((k + 1 : ℕ) : ℝ) by simp] at h; exact h
    have hwa : Bmem (B.mul (B.ofInt (Int.ofNat k)) stepB) ((k : ℝ) * step) := Bmem_mul hk_mem hstep
    have hwb : Bmem (B.mul (B.ofInt (Int.ofNat (Nat.add k 1))) stepB) (((k + 1 : ℕ) : ℝ) * step) :=
      Bmem_mul hk1_mem hstep
    have hpos_iff : Nat.blt 0 k = true ↔ 0 < (k : ℝ) * step := by
      rw [Nat.blt_eq]
      constructor
      · intro hk; exact mul_pos (Nat.cast_pos.mpr hk) hstep_pos
      · intro hmul
        by_contra h0
        have hk0 : k = 0 := by omega
        subst hk0; simp at hmul
    have hwb_ge : (k : ℝ) * step ≤ ((k + 1 : ℕ) : ℝ) * step := by push_cast; nlinarith
    have hterm_le : termB.ok = true →
        erfPanelTerm β₀ ω_min V_lo V_hi α cA4_max KA KB ((k : ℝ) * step) (((k + 1 : ℕ) : ℝ) * step) ≤
        termB.ubOf := fun hk => by
      rw [hterm_eq] at hk ⊢
      exact erfPanelTermBall_le_ubOf hβ hω hVlo hVhi hα hcA4 hKA hKB hwa hwb hpos_iff hwb_ge hk
    have hacc' : acc'B.ok = true →
        acc + erfPanelTerm β₀ ω_min V_lo V_hi α cA4_max KA KB ((k : ℝ) * step) (((k + 1 : ℕ) : ℝ) * step) ≤
        acc'B.ubOf := fun hk => by
      rw [hacc'_eq] at hk ⊢
      exact le_ubOf_add hacc hterm_le hk
    have hih := erfDiscUniformAux_le_ubOf hβ hω hVlo hVhi hα hcA4 hKA hKB hstep hstep_pos
      k acc'B (acc + erfPanelTerm β₀ ω_min V_lo V_hi α cA4_max KA KB ((k : ℝ) * step) (((k + 1 : ℕ) : ℝ) * step)) hacc' hok
    have hsum_eq : acc + ((uniformPanels step (k + 1)).map fun p =>
        erfPanelTerm β₀ ω_min V_lo V_hi α cA4_max KA KB p.1 p.2).sum =
      (acc + erfPanelTerm β₀ ω_min V_lo V_hi α cA4_max KA KB ((k : ℝ) * step) (((k + 1 : ℕ) : ℝ) * step)) +
      ((uniformPanels step k).map fun p =>
        erfPanelTerm β₀ ω_min V_lo V_hi α cA4_max KA KB p.1 p.2).sum := by
      simp only [uniformPanels, List.map_append, List.sum_append, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero]
      ring
    rw [hsum_eq]; exact hih

private lemma erfDiscUniformBall_eq
    (beta0B omMinB vLoB vHiB alphaB cA4MaxB kaB kbB w1B : B) (nPanels : ℕ) :
    erfDiscUniformBall beta0B omMinB vLoB vHiB alphaB cA4MaxB kaB kbB w1B nPanels =
    bsel (Nat.blt 0 nPanels)
      (B.withStrict (B.div w1B (B.ofInt (Int.ofNat nPanels))) fun stepB =>
       B.mul (B.div B.two B.piBall)
         (erfDiscUniformAux beta0B omMinB vLoB vHiB alphaB cA4MaxB kaB kbB stepB nPanels B.zero))
      ⟨0, 0, false⟩ := rfl

lemma erfDiscUniformBall_le_ubOf
    {beta0B omMinB vLoB vHiB alphaB cA4MaxB kaB kbB w1B : B}
    {β₀ ω_min V_lo V_hi α cA4_max KA KB w1 : ℝ} {nPanels : ℕ}
    (hβ : Bmem beta0B β₀) (hω : Bmem omMinB ω_min)
    (hVlo : Bmem vLoB V_lo) (hVhi : Bmem vHiB V_hi)
    (hα : Bmem alphaB α) (hcA4 : Bmem cA4MaxB cA4_max)
    (hKA : Bmem kaB KA) (hKB : Bmem kbB KB)
    (hw1 : Bmem w1B w1) (hw1_pos : 0 < w1)
    (hok : (erfDiscUniformBall beta0B omMinB vLoB vHiB alphaB cA4MaxB kaB kbB w1B nPanels).ok = true) :
    0 < nPanels ∧
    IsPanelCover 0 w1 (uniformPanels (w1 / (nPanels : ℝ)) nPanels) ∧
    erfDiscBound β₀ ω_min V_lo V_hi α cA4_max KA KB (uniformPanels (w1 / (nPanels : ℝ)) nPanels) ≤
      (erfDiscUniformBall beta0B omMinB vLoB vHiB alphaB cA4MaxB kaB kbB w1B nPanels).ubOf := by
  rw [erfDiscUniformBall_eq] at hok ⊢
  cases hn : Nat.blt 0 nPanels
  · rw [hn, bsel_false] at hok; cases hok
  · rw [hn, bsel_true] at hok
    rw [bsel_true]
    have hn_pos : 0 < nPanels := by simpa [Nat.blt_eq] using hn
    have hnR : (0 : ℝ) < (nPanels : ℝ) := Nat.cast_pos.mpr hn_pos
    set step : ℝ := w1 / (nPanels : ℝ)
    have hstep_pos : 0 < step := div_pos hw1_pos hnR
    have hcov : IsPanelCover 0 w1 (uniformPanels step nPanels) := by
      have h := isPanelCover_uniformPanels hstep_pos.le nPanels
      have heq : (nPanels : ℝ) * step = w1 := by dsimp [step]; field_simp [hnR.ne']
      rwa [heq] at h
    refine ⟨hn_pos, hcov, ?_⟩
    refine withStrict_le_ubOf (fun stepB hstep_eq hok => ?_) hok
    have hn_mem : Bmem (B.ofInt (Int.ofNat nPanels)) (nPanels : ℝ) := by
      have h := Bmem_ofInt (Int.ofNat nPanels)
      have heq : ((Int.ofNat nPanels : ℤ) : ℝ) = (nPanels : ℝ) := by simp
      rw [heq] at h; exact h
    have hstep_mem : Bmem stepB step := hstep_eq ▸ Bmem_div hw1 hn_mem
    have hsum_nn : 0 ≤ ((uniformPanels step nPanels).map fun p =>
        erfPanelTerm β₀ ω_min V_lo V_hi α cA4_max KA KB p.1 p.2).sum := by
      apply List.sum_nonneg
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨⟨wa, wb⟩, hmem, rfl⟩ := hx
      have hle_p : wa ≤ wb := by
        have haux : ∀ m : ℕ, ∀ p ∈ uniformPanels step m, p.1 ≤ p.2 := by
          intro m; induction m with
          | zero => simp [uniformPanels]
          | succ k ih =>
            intro p hp; simp only [uniformPanels, List.mem_append, List.mem_singleton] at hp
            rcases hp with hp | rfl
            · exact ih p hp
            · dsimp; push_cast; nlinarith
        exact haux nPanels (wa, wb) hmem
      unfold erfPanelTerm; dsimp only
      apply mul_nonneg (mul_nonneg (Real.exp_pos _).le (by linarith))
      split_ifs with hwa
      · exact le_min (by positivity) (Real.sqrt_nonneg _)
      · exact Real.sqrt_nonneg _
    have hsum_le : ∀ hk, ((uniformPanels step nPanels).map fun p =>
        erfPanelTerm β₀ ω_min V_lo V_hi α cA4_max KA KB p.1 p.2).sum ≤
        (erfDiscUniformAux beta0B omMinB vLoB vHiB alphaB cA4MaxB kaB kbB
          stepB nPanels B.zero).ubOf := fun hk => by
      have h := erfDiscUniformAux_le_ubOf hβ hω hVlo hVhi hα hcA4 hKA hKB hstep_mem hstep_pos
        nPanels B.zero 0 (fun _ => by rw [B.zero_exact.2.2]) hk
      rw [zero_add] at h
      exact h
    unfold erfDiscBound
    exact le_ubOf_mul_nonneg (by positivity) hsum_nn
      (Bmem_le_ubOf (Bmem_div Bmem_two Bmem_piBall)) hsum_le hok

/-- Abstract core of `erfLinUniformConsts_sound` (avoids expanding nested `B` expressions). -/
private lemma erfLinUniformConsts_sound_core
    {u1B r2Iv u12 poly6 yIv cA4Iv kaIv kbIv : B}
    {r u₁ : ℝ}
    (hu1B : Bmem u1B u₁) (hr2Iv : Bmem r2Iv (r ^ 2)) (hu12 : Bmem u12 (u₁ ^ 2))
    (hpoly6 : Bmem poly6 (1 + 10 * r ^ 2 + 5 * r ^ 4))
    (hyIv : Bmem yIv (((1 - r ^ 2) / 2) * u₁ ^ 2))
    (hcA4Iv : Bmem cA4Iv ((1 - r ^ 2) * (3 * r ^ 2 - 1) / 6))
    (hkaIv : Bmem kaIv ((1 - r ^ 2) * (u₁ ^ 2 / 315 - 2 / 45) + (1 - r ^ 2) ^ 2 / 3 -
      (1 - r ^ 2) ^ 3 / 3 * (1 - u₁ ^ 2 / 3) ^ 3))
    (hkbIv : Bmem kbIv (let ω := 1 - r ^ 2; let a2 := ω / 2; let a4 := ω * (1 + 3 * r ^ 2) / 24
      let a6 := ω * (1 + 10 * r ^ 2 + 5 * r ^ 4) / 720
      a6 - a2 * a4 + (a4 ^ 2 + 2 * a2 * a6) / 2 * u₁ ^ 2 + a6 ^ 2 / 2 * u₁ ^ 6 +
        a2 ^ 3 / (3 * (1 - a2 * u₁ ^ 2))))
    (hok :
      band (band (B.pos u1B) (B.pos (B.sub B.one (B.div u12 B.three))))
        (band (B.le (B.mul poly6 u12) (B.mul (B.ofInt 30) (B.add B.one (B.mul B.three r2Iv))))
          (band (B.lt yIv B.one)
            (band cA4Iv.absMax.ok
              (band (B.max B.zero kaIv.upperBall).ok (B.max B.zero kbIv.upperBall).ok)))) = true) :
    0 < u₁ ∧ 0 < 1 - u₁ ^ 2 / 3 ∧
    30 * (1 + 3 * r ^ 2) ≥ (1 + 10 * r ^ 2 + 5 * r ^ 4) * u₁ ^ 2 ∧
    ((1 - r ^ 2) / 2) * u₁ ^ 2 < 1 ∧
    ∃ cA4_max KA KB : ℝ,
      Bmem cA4Iv.absMax cA4_max ∧
      Bmem (B.max B.zero kaIv.upperBall) KA ∧
      Bmem (B.max B.zero kbIv.upperBall) KB ∧
      |(1 - r ^ 2) * (3 * r ^ 2 - 1) / 6| ≤ cA4_max ∧
      0 ≤ KA ∧
      (1 - r ^ 2) * (u₁ ^ 2 / 315 - 2 / 45) + (1 - r ^ 2) ^ 2 / 3 -
        (1 - r ^ 2) ^ 3 / 3 * (1 - u₁ ^ 2 / 3) ^ 3 ≤ KA ∧
      0 ≤ KB ∧
      (let ω := 1 - r ^ 2; let a2 := ω / 2; let a4 := ω * (1 + 3 * r ^ 2) / 24
       let a6 := ω * (1 + 10 * r ^ 2 + 5 * r ^ 4) / 720
       a6 - a2 * a4 + (a4 ^ 2 + 2 * a2 * a6) / 2 * u₁ ^ 2 + a6 ^ 2 / 2 * u₁ ^ 6 +
         a2 ^ 3 / (3 * (1 - a2 * u₁ ^ 2)) ≤ KB) := by
  obtain ⟨hokU1, h2⟩ := band_eq_true_iff.mp hok
  obtain ⟨hokA46, h3⟩ := band_eq_true_iff.mp h2
  obtain ⟨hokY, h4⟩ := band_eq_true_iff.mp h3
  obtain ⟨hcA4_ok, h5⟩ := band_eq_true_iff.mp h4
  obtain ⟨hka_ok, hkb_ok⟩ := band_eq_true_iff.mp h5
  obtain ⟨hu1_pos_b, hu1_c_b⟩ := band_eq_true_iff.mp hokU1
  have hu1_pos : 0 < u₁ := B.pos_sound hu1_pos_b hu1B
  have hu1_cond : 0 < 1 - u₁ ^ 2 / 3 := B.pos_sound hu1_c_b (Bmem_sub Bmem_one (Bmem_div hu12 Bmem_three))
  have h30 : Bmem (B.ofInt 30) (30 : ℝ) := by
    have h := Bmem_ofInt 30; rw [show ((30 : ℤ) : ℝ) = 30 by norm_num] at h; exact h
  have ha46 : (1 + 10 * r ^ 2 + 5 * r ^ 4) * u₁ ^ 2 ≤ 30 * (1 + 3 * r ^ 2) :=
    B.le_sound hokA46 (Bmem_mul hpoly6 hu12) (Bmem_mul h30 (Bmem_add Bmem_one (Bmem_mul Bmem_three hr2Iv)))
  have hy_lt1 : ((1 - r ^ 2) / 2) * u₁ ^ 2 < 1 := B.lt_sound hokY hyIv Bmem_one
  have hcA4_iv_ok : cA4Iv.ok = true := by rwa [absMax_ok] at hcA4_ok
  have hcA4_spec := B.absMax_spec (hcA4Iv hcA4_iv_ok)
  have hcA4_mid_ub : cA4Iv.absMax.mid ≤ cA4Iv.absMax.ubOf := by
    unfold B.ubOf
    have hrad : 0 ≤ cA4Iv.absMax.rad := div_nonneg (Nat.cast_nonneg _) (by positivity)
    linarith
  have hka_iv_ok : kaIv.ok = true := by
    have h := ((max_ok_iff B.zero kaIv.upperBall).mp hka_ok).2
    rwa [(B.upperBall_spec kaIv).1] at h
  have hkb_iv_ok : kbIv.ok = true := by
    have h := ((max_ok_iff B.zero kbIv.upperBall).mp hkb_ok).2
    rwa [(B.upperBall_spec kbIv).1] at h
  refine ⟨hu1_pos, hu1_cond, ha46, hy_lt1, cA4Iv.absMax.ubOf, max 0 kaIv.ubOf, max 0 kbIv.ubOf,
    Bmem_of_Bin (Bin_ubOf _), Bmem_max Bmem_zero (Bmem_upperBall_ubOf kaIv),
    Bmem_max Bmem_zero (Bmem_upperBall_ubOf kbIv),
    hcA4_spec.2.2.2.trans hcA4_mid_ub, le_max_left _ _, le_trans (Bmem_le_ubOf hkaIv hka_iv_ok) (le_max_right _ _),
    le_max_left _ _, le_trans (Bmem_le_ubOf hkbIv hkb_iv_ok) (le_max_right _ _)⟩

/-- Soundness of `erfLinUniformConsts`: when `erfLinUniformConsts rLoB rHiB u1B = (true, cA4MaxB, kaB, kbB)`,
its `(cA4MaxB, kaB, kbB)` enclose real constants satisfying ALL uniform `r ∈ [r_lo, r_hi]` hypotheses
of `YuQ9.Tails.erf_lin_bound`! -/
lemma erfLinUniformConsts_sound {rLoB rHiB u1B : B} {r_lo r r_hi u₁ : ℝ}
    {okC : Bool} {cA4MaxB kaB kbB : B}
    (hres : erfLinUniformConsts rLoB rHiB u1B = (okC, cA4MaxB, kaB, kbB))
    (hrloB : Bmem rLoB r_lo) (hrhiB : Bmem rHiB r_hi) (hu1B : Bmem u1B u₁)
    (hrlo : r_lo ≤ r) (hrhi : r ≤ r_hi)
    (hok : okC = true) :
    0 < u₁ ∧ 0 < 1 - u₁ ^ 2 / 3 ∧
    30 * (1 + 3 * r ^ 2) ≥ (1 + 10 * r ^ 2 + 5 * r ^ 4) * u₁ ^ 2 ∧
    ((1 - r ^ 2) / 2) * u₁ ^ 2 < 1 ∧
    ∃ cA4_max KA KB : ℝ,
      Bmem cA4MaxB cA4_max ∧ Bmem kaB KA ∧ Bmem kbB KB ∧
      |(1 - r ^ 2) * (3 * r ^ 2 - 1) / 6| ≤ cA4_max ∧
      0 ≤ KA ∧
      (1 - r ^ 2) * (u₁ ^ 2 / 315 - 2 / 45) + (1 - r ^ 2) ^ 2 / 3 -
        (1 - r ^ 2) ^ 3 / 3 * (1 - u₁ ^ 2 / 3) ^ 3 ≤ KA ∧
      0 ≤ KB ∧
      (let ω := 1 - r ^ 2; let a2 := ω / 2; let a4 := ω * (1 + 3 * r ^ 2) / 24
       let a6 := ω * (1 + 10 * r ^ 2 + 5 * r ^ 4) / 720
       a6 - a2 * a4 + (a4 ^ 2 + 2 * a2 * a6) / 2 * u₁ ^ 2 + a6 ^ 2 / 2 * u₁ ^ 6 +
         a2 ^ 3 / (3 * (1 - a2 * u₁ ^ 2)) ≤ KB) := by
  have hstep :
      ∀ (rIv : B), rIv = B.hull rLoB rHiB →
      ∀ (r2Iv : B), r2Iv = B.sq rIv →
      ∀ (omIv : B), omIv = B.sub B.one r2Iv →
      ∀ (u12 : B), u12 = B.sq u1B →
      ∀ (poly6 : B), poly6 = B.add B.one (B.add (B.mul (B.ofInt 10) r2Iv) (B.mul B.five (B.sq r2Iv))) →
      ∀ (a2Iv : B), a2Iv = B.scalePow2 omIv (-1) →
      ∀ (yIv : B), yIv = B.mul a2Iv u12 →
      ∀ (cA4Iv : B), cA4Iv = B.div (B.mul omIv (B.sub (B.mul B.three r2Iv) B.one)) B.six →
      ∀ (kaIv : B), kaIv = B.sub
        (B.add (B.mul omIv (B.sub (B.div u12 (B.ofInt 315)) (B.ofRat 2 45)))
               (B.div (B.sq omIv) B.three))
        (B.mul (B.div (B.powNat omIv 3) B.three) (B.powNat (B.sub B.one (B.div u12 B.three)) 3)) →
      ∀ (a4Iv : B), a4Iv = B.div (B.mul omIv (B.add B.one (B.mul B.three r2Iv))) (B.ofInt 24) →
      ∀ (a6Iv : B), a6Iv = B.div (B.mul omIv poly6) (B.ofInt 720) →
      ∀ (kbIv : B), kbIv = B.add
        (B.add
          (B.add (B.sub a6Iv (B.mul a2Iv a4Iv))
                 (B.mul (B.scalePow2 (B.add (B.sq a4Iv) (B.scalePow2 (B.mul a2Iv a6Iv) 1)) (-1)) u12))
          (B.mul (B.scalePow2 (B.sq a6Iv) (-1)) (B.powNat u12 3)))
        (B.div (B.powNat a2Iv 3) (B.mul B.three (B.sub B.one yIv))) →
      (band (band (B.pos u1B) (B.pos (B.sub B.one (B.div u12 B.three))))
        (band (B.le (B.mul poly6 u12) (B.mul (B.ofInt 30) (B.add B.one (B.mul B.three r2Iv))))
          (band (B.lt yIv B.one)
            (band cA4Iv.absMax.ok
              (band (B.max B.zero kaIv.upperBall).ok (B.max B.zero kbIv.upperBall).ok)))),
       cA4Iv.absMax, B.max B.zero kaIv.upperBall, B.max B.zero kbIv.upperBall) =
      (okC, cA4MaxB, kaB, kbB) →
      0 < u₁ ∧ 0 < 1 - u₁ ^ 2 / 3 ∧
      30 * (1 + 3 * r ^ 2) ≥ (1 + 10 * r ^ 2 + 5 * r ^ 4) * u₁ ^ 2 ∧
      ((1 - r ^ 2) / 2) * u₁ ^ 2 < 1 ∧
      ∃ cA4_max KA KB : ℝ,
        Bmem cA4MaxB cA4_max ∧ Bmem kaB KA ∧ Bmem kbB KB ∧
        |(1 - r ^ 2) * (3 * r ^ 2 - 1) / 6| ≤ cA4_max ∧
        0 ≤ KA ∧
        (1 - r ^ 2) * (u₁ ^ 2 / 315 - 2 / 45) + (1 - r ^ 2) ^ 2 / 3 -
          (1 - r ^ 2) ^ 3 / 3 * (1 - u₁ ^ 2 / 3) ^ 3 ≤ KA ∧
        0 ≤ KB ∧
        (let ω := 1 - r ^ 2; let a2 := ω / 2; let a4 := ω * (1 + 3 * r ^ 2) / 24
         let a6 := ω * (1 + 10 * r ^ 2 + 5 * r ^ 4) / 720
         a6 - a2 * a4 + (a4 ^ 2 + 2 * a2 * a6) / 2 * u₁ ^ 2 + a6 ^ 2 / 2 * u₁ ^ 6 +
           a2 ^ 3 / (3 * (1 - a2 * u₁ ^ 2)) ≤ KB) := by
    intro rIv hrIv_eq r2Iv hr2Iv_eq omIv homIv_eq u12 hu12_eq poly6 hpoly6_eq
      a2Iv ha2Iv_eq yIv hyIv_eq cA4Iv hcA4Iv_eq kaIv hkaIv_eq
      a4Iv ha4Iv_eq a6Iv ha6Iv_eq kbIv hkbIv_eq htuple
    injection htuple with h1 h2
    injection h2 with h2 h3
    injection h3 with h3 h4
    subst h1 h2 h3 h4
    have hrIv : Bmem rIv r :=
      hrIv_eq ▸ Bmem_hull hrloB hrhiB ⟨le_trans (min_le_left _ _) hrlo, le_trans hrhi (le_max_right _ _)⟩
    have hr2Iv : Bmem r2Iv (r ^ 2) := hr2Iv_eq ▸ Bmem_sq hrIv
    have homIv : Bmem omIv (1 - r ^ 2) := homIv_eq ▸ Bmem_sub Bmem_one hr2Iv
    have hu12 : Bmem u12 (u₁ ^ 2) := hu12_eq ▸ Bmem_sq hu1B
    have h10 : Bmem (B.ofInt 10) (10 : ℝ) := by
      have h := Bmem_ofInt 10; rw [show ((10 : ℤ) : ℝ) = 10 by norm_num] at h; exact h
    have hpoly6 : Bmem poly6 (1 + 10 * r ^ 2 + 5 * r ^ 4) := by
      have h := Bmem_add Bmem_one (Bmem_add (Bmem_mul h10 hr2Iv) (Bmem_mul Bmem_five (Bmem_sq hr2Iv)))
      rw [show (1 : ℝ) + ((10 : ℝ) * r ^ 2 + 5 * (r ^ 2) ^ 2) = 1 + 10 * r ^ 2 + 5 * r ^ 4 by ring] at h
      exact hpoly6_eq ▸ h
    have ha2Iv : Bmem a2Iv ((1 - r ^ 2) / 2) := by
      have h := Bmem_scalePow2 homIv (-1)
      rw [show (1 - r ^ 2) * (2 : ℝ) ^ (-1 : Int) = (1 - r ^ 2) / 2 by simp only [zpow_neg_one]; ring] at h
      exact ha2Iv_eq ▸ h
    have hyIv : Bmem yIv (((1 - r ^ 2) / 2) * u₁ ^ 2) := hyIv_eq ▸ Bmem_mul ha2Iv hu12
    have hcA4Iv : Bmem cA4Iv ((1 - r ^ 2) * (3 * r ^ 2 - 1) / 6) :=
      hcA4Iv_eq ▸ Bmem_div (Bmem_mul homIv (Bmem_sub (Bmem_mul Bmem_three hr2Iv) Bmem_one)) Bmem_six
    have h315 : Bmem (B.ofInt 315) (315 : ℝ) := by
      have h := Bmem_ofInt 315; rw [show ((315 : ℤ) : ℝ) = 315 by norm_num] at h; exact h
    have h245 : Bmem (B.ofRat 2 45) (2 / 45 : ℝ) := by
      have h := Bmem_ofRat 2 45; rw [show ((2 : ℤ) : ℝ) / ((45 : ℕ) : ℝ) = 2 / 45 by norm_num] at h; exact h
    have hkaIv : Bmem kaIv ((1 - r ^ 2) * (u₁ ^ 2 / 315 - 2 / 45) + (1 - r ^ 2) ^ 2 / 3 -
        (1 - r ^ 2) ^ 3 / 3 * (1 - u₁ ^ 2 / 3) ^ 3) :=
      hkaIv_eq ▸ Bmem_sub
        (Bmem_add (Bmem_mul homIv (Bmem_sub (Bmem_div hu12 h315) h245)) (Bmem_div (Bmem_sq homIv) Bmem_three))
        (Bmem_mul (Bmem_div (Bmem_powNat homIv 3) Bmem_three) (Bmem_powNat (Bmem_sub Bmem_one (Bmem_div hu12 Bmem_three)) 3))
    have h24 : Bmem (B.ofInt 24) (24 : ℝ) := by
      have h := Bmem_ofInt 24; rw [show ((24 : ℤ) : ℝ) = 24 by norm_num] at h; exact h
    have h720 : Bmem (B.ofInt 720) (720 : ℝ) := by
      have h := Bmem_ofInt 720; rw [show ((720 : ℤ) : ℝ) = 720 by norm_num] at h; exact h
    have ha4Iv : Bmem a4Iv ((1 - r ^ 2) * (1 + 3 * r ^ 2) / 24) :=
      ha4Iv_eq ▸ Bmem_div (Bmem_mul homIv (Bmem_add Bmem_one (Bmem_mul Bmem_three hr2Iv))) h24
    have ha6Iv : Bmem a6Iv ((1 - r ^ 2) * (1 + 10 * r ^ 2 + 5 * r ^ 4) / 720) :=
      ha6Iv_eq ▸ Bmem_div (Bmem_mul homIv hpoly6) h720
    have hkbIv : Bmem kbIv (let ω := 1 - r ^ 2; let a2 := ω / 2; let a4 := ω * (1 + 3 * r ^ 2) / 24
        let a6 := ω * (1 + 10 * r ^ 2 + 5 * r ^ 4) / 720
        a6 - a2 * a4 + (a4 ^ 2 + 2 * a2 * a6) / 2 * u₁ ^ 2 + a6 ^ 2 / 2 * u₁ ^ 6 +
          a2 ^ 3 / (3 * (1 - a2 * u₁ ^ 2))) := by
      have h := Bmem_add
        (Bmem_add
          (Bmem_add (Bmem_sub ha6Iv (Bmem_mul ha2Iv ha4Iv))
            (Bmem_mul (Bmem_scalePow2 (Bmem_add (Bmem_sq ha4Iv) (Bmem_scalePow2 (Bmem_mul ha2Iv ha6Iv) 1)) (-1)) hu12))
          (Bmem_mul (Bmem_scalePow2 (Bmem_sq ha6Iv) (-1)) (Bmem_powNat hu12 3)))
        (Bmem_div (Bmem_powNat ha2Iv 3) (Bmem_mul Bmem_three (Bmem_sub Bmem_one hyIv)))
      rw [show (1 - r ^ 2) * (1 + 10 * r ^ 2 + 5 * r ^ 4) / 720 - (1 - r ^ 2) / 2 * ((1 - r ^ 2) * (1 + 3 * r ^ 2) / 24) +
          (((1 - r ^ 2) * (1 + 3 * r ^ 2) / 24) ^ 2 +
            (1 - r ^ 2) / 2 * ((1 - r ^ 2) * (1 + 10 * r ^ 2 + 5 * r ^ 4) / 720) * (2 : ℝ) ^ (1 : Int)) *
            (2 : ℝ) ^ (-1 : Int) * u₁ ^ 2 +
          ((1 - r ^ 2) * (1 + 10 * r ^ 2 + 5 * r ^ 4) / 720) ^ 2 * (2 : ℝ) ^ (-1 : Int) * (u₁ ^ 2) ^ 3 +
          ((1 - r ^ 2) / 2) ^ 3 / (3 * (1 - (1 - r ^ 2) / 2 * u₁ ^ 2)) =
        (let ω := 1 - r ^ 2; let a2 := ω / 2; let a4 := ω * (1 + 3 * r ^ 2) / 24
         let a6 := ω * (1 + 10 * r ^ 2 + 5 * r ^ 4) / 720
         a6 - a2 * a4 + (a4 ^ 2 + 2 * a2 * a6) / 2 * u₁ ^ 2 + a6 ^ 2 / 2 * u₁ ^ 6 +
           a2 ^ 3 / (3 * (1 - a2 * u₁ ^ 2))) by simp only [zpow_one, zpow_neg_one]; ring] at h
      exact hkbIv_eq ▸ h
    exact erfLinUniformConsts_sound_core hu1B hr2Iv hu12 hpoly6 hyIv hcA4Iv hkaIv hkbIv hok
  exact hstep _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl _ rfl hres

private lemma erfLinErrBall_eq
    (beta0B rLoB rHiB bLoB alphaB vLoB vHiB u1B : B) (nPanels : ℕ) :
    erfLinErrBall beta0B rLoB rHiB bLoB alphaB vLoB vHiB u1B nPanels =
    bsel (band (B.pos beta0B)
      (band (B.pos rLoB)
        (band (B.le rLoB rHiB)
          (band (B.lt rHiB B.one)
            (band (B.le bLoB B.one)
              (band (B.nonneg vLoB) (B.le vLoB vHiB)))))))
      (B.withStrict (B.sqrtNonneg (B.sub B.one bLoB)) fun cNorm =>
        bsel (B.exactEq alphaB B.zero)
          (B.mul cNorm (B.mul (B.inv B.sqrt2Ball) (erfShiftPlainBall beta0B rLoB rHiB vLoB vHiB)))
          (bsel (B.pos alphaB)
            (match erfLinUniformConsts rLoB rHiB u1B with
             | (okC, cA4MaxB, kaB, kbB) =>
               bsel okC
                 (B.withStrict (B.div u1B alphaB) fun w1B =>
                  B.withStrict (B.sub B.one (B.sq rHiB)) fun omMinB =>
                  B.withStrict (erfShiftBall beta0B rLoB rHiB vLoB vHiB alphaB) fun eShift =>
                  B.withStrict (erfDiscUniformBall beta0B omMinB vLoB vHiB alphaB cA4MaxB kaB kbB w1B nPanels) fun eDisc =>
                  B.withStrict (erfTailBall beta0B w1B) fun eTail =>
                  B.mul cNorm (B.add (B.add eShift eDisc) eTail))
                 ⟨0, 0, false⟩)
            ⟨0, 0, false⟩))
      ⟨0, 0, false⟩ := rfl

private lemma erfLinErrBall_branch_eq
    (beta0B rLoB rHiB alphaB vLoB vHiB u1B cNormB cA4MaxB kaB kbB : B) (nPanels : ℕ)
    (w1B omMinB eShiftB eDiscB eTailB : B)
    (hw1 : w1B = B.div u1B alphaB)
    (hom : omMinB = B.sub B.one (B.sq rHiB))
    (hsh : eShiftB = erfShiftBall beta0B rLoB rHiB vLoB vHiB alphaB)
    (hdi : eDiscB = erfDiscUniformBall beta0B omMinB vLoB vHiB alphaB cA4MaxB kaB kbB w1B nPanels)
    (htl : eTailB = erfTailBall beta0B w1B) :
    (B.withStrict (B.div u1B alphaB) fun w1B =>
     B.withStrict (B.sub B.one (B.sq rHiB)) fun omMinB =>
     B.withStrict (erfShiftBall beta0B rLoB rHiB vLoB vHiB alphaB) fun eShift =>
     B.withStrict (erfDiscUniformBall beta0B omMinB vLoB vHiB alphaB cA4MaxB kaB kbB w1B nPanels) fun eDisc =>
     B.withStrict (erfTailBall beta0B w1B) fun eTail =>
     B.mul cNormB (B.add (B.add eShift eDisc) eTail)) =
    B.mul cNormB (B.add (B.add eShiftB eDiscB) eTailB) := by
  rw [← hw1, B.withStrict_eq, ← hom, B.withStrict_eq, ← hsh, B.withStrict_eq,
      ← hdi, B.withStrict_eq, ← htl, B.withStrict_eq]

/-- **Soundness of `erfLinErrBall`** against `YuQ9.Tails.{erf_lin_bound, erf_lin_bound_zero_alpha}`! -/
theorem erfLinErrBall_sound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : (ι → Bool) → ℝ) (wt : ι → ℝ)
    {beta0B rLoB rHiB bLoB alphaB vLoB vHiB u1B : B} {nPanels : ℕ}
    {β₀ r_lo r r_hi B_lo α V_lo V_hi u₁ : ℝ}
    (hβ : Bmem beta0B β₀) (hrloB : Bmem rLoB r_lo) (hrhiB : Bmem rHiB r_hi)
    (hBloB : Bmem bLoB B_lo) (hαB : Bmem alphaB α)
    (hVloB : Bmem vLoB V_lo) (hVhiB : Bmem vHiB V_hi) (hu1B : Bmem u1B u₁)
    (hrlo : r_lo ≤ r) (hrhi : r ≤ r_hi)
    (hc2 : E (fun x => c x ^ 2) ≤ 1 - B_lo)
    (hVlo : V_lo ≤ pow_sum wt 2) (hVhi : pow_sum wt 2 ≤ V_hi)
    (hwt_le : ∀ j, |wt j| ≤ α)
    (hok : (erfLinErrBall beta0B rLoB rHiB bLoB alphaB vLoB vHiB u1B nPanels).ok = true) :
    let Y := radSum wt
    let β_st := betaStar β₀ r_lo r_hi V_lo V_hi
    |E (fun x => T r c x * erf (β₀ * Y x) - c x * erf (β_st * Y x))| ≤
      (erfLinErrBall beta0B rLoB rHiB bLoB alphaB vLoB vHiB u1B nPanels).ubOf := by
  intro Y β_st
  rw [erfLinErrBall_eq] at hok ⊢
  refine bsel_le_ubOf ?_ (fun _ hk => by cases hk) hok
  intro hbase hok
  obtain ⟨hβp_b, h1⟩ := band_eq_true_iff.mp hbase
  obtain ⟨hrlp_b, h2⟩ := band_eq_true_iff.mp h1
  obtain ⟨_, h3⟩ := band_eq_true_iff.mp h2
  obtain ⟨hrh1_b, h4⟩ := band_eq_true_iff.mp h3
  obtain ⟨_, h5⟩ := band_eq_true_iff.mp h4
  obtain ⟨hv0_b, _⟩ := band_eq_true_iff.mp h5
  have hβ₀ : 0 < β₀ := B.pos_sound hβp_b hβ
  have hrlo0 : 0 < r_lo := B.pos_sound hrlp_b hrloB
  have hrhi1 : r_hi < 1 := B.lt_sound hrh1_b hrhiB Bmem_one
  have hVlo0 : 0 ≤ V_lo := B.nonneg_sound hv0_b hVloB
  refine withStrict_le_ubOf (fun cNormB hcNorm_eq hok => ?_) hok
  have hcNorm_mem : Bmem cNormB (Real.sqrt (1 - B_lo)) :=
    hcNorm_eq ▸ Bmem_sqrtNonneg (Bmem_sub Bmem_one hBloB)
  refine bsel_le_ubOf ?_ ?_ hok
  · intro hα0 hok
    have hαeq : α = 0 := Bmem_of_exactEq_zero hα0 hαB
    rw [hαeq] at hwt_le
    have hbd := erf_lin_bound_zero_alpha c wt (B_lo := B_lo) hβ₀ hrlo0 hrlo hrhi hrhi1 hVlo0 hVlo hVhi hwt_le
    have hinvS2 : Bmem (B.inv B.sqrt2Ball) (1 / Real.sqrt 2) := by
      have h := Bmem_inv Bmem_sqrt2Ball
      rwa [← one_div] at h
    have hmem := Bmem_mul hcNorm_mem
      (Bmem_mul hinvS2 (Bmem_erfShiftPlainBall hβ hrloB hrhiB hVloB hVhiB))
    exact hbd.trans (Bmem_le_ubOf hmem hok)
  · intro _ hok
    refine bsel_le_ubOf ?_ (fun _ hk => by cases hk) hok
    intro hαp hok
    have hα : 0 < α := B.pos_sound hαp hαB
    rcases hres_eq : erfLinUniformConsts rLoB rHiB u1B with ⟨okC, cA4MaxB, kaB, kbB⟩
    rw [hres_eq] at hok
    have hmatch :
        (match (okC, cA4MaxB, kaB, kbB) with
         | (okC, cA4MaxB, kaB, kbB) =>
           bsel okC
             (B.withStrict (B.div u1B alphaB) fun w1B =>
              B.withStrict (B.sub B.one (B.sq rHiB)) fun omMinB =>
              B.withStrict (erfShiftBall beta0B rLoB rHiB vLoB vHiB alphaB) fun eShift =>
              B.withStrict (erfDiscUniformBall beta0B omMinB vLoB vHiB alphaB cA4MaxB kaB kbB w1B nPanels) fun eDisc =>
              B.withStrict (erfTailBall beta0B w1B) fun eTail =>
              B.mul cNormB (B.add (B.add eShift eDisc) eTail))
             ⟨0, 0, false⟩) =
        bsel okC
          (B.withStrict (B.div u1B alphaB) fun w1B =>
           B.withStrict (B.sub B.one (B.sq rHiB)) fun omMinB =>
           B.withStrict (erfShiftBall beta0B rLoB rHiB vLoB vHiB alphaB) fun eShift =>
           B.withStrict (erfDiscUniformBall beta0B omMinB vLoB vHiB alphaB cA4MaxB kaB kbB w1B nPanels) fun eDisc =>
           B.withStrict (erfTailBall beta0B w1B) fun eTail =>
           B.mul cNormB (B.add (B.add eShift eDisc) eTail))
          ⟨0, 0, false⟩ := rfl
    rw [hmatch] at hok ⊢
    refine bsel_le_ubOf ?_ (fun _ hk => by cases hk) hok
    intro hokC hok
    have hconsts := erfLinUniformConsts_sound hres_eq hrloB hrhiB hu1B hrlo hrhi hokC
    obtain ⟨hu1_pos, hu1_cond, ha46, hy_lt1, cA4_max, KA, KB,
      hcA4_mem, hka_mem, hkb_mem, hcA4, hKA0, hKA, hKB0, hKB⟩ := hconsts
    have hbranch :
        ∀ (w1B : B), w1B = B.div u1B alphaB →
        ∀ (omMinB : B), omMinB = B.sub B.one (B.sq rHiB) →
        ∀ (eShiftB : B), eShiftB = erfShiftBall beta0B rLoB rHiB vLoB vHiB alphaB →
        ∀ (eDiscB : B), eDiscB = erfDiscUniformBall beta0B omMinB vLoB vHiB alphaB cA4MaxB kaB kbB w1B nPanels →
        ∀ (eTailB : B), eTailB = erfTailBall beta0B w1B →
        |E (fun x => T r c x * erf (β₀ * Y x) - c x * erf (β_st * Y x))| ≤
          (B.withStrict (B.div u1B alphaB) fun w1B =>
           B.withStrict (B.sub B.one (B.sq rHiB)) fun omMinB =>
           B.withStrict (erfShiftBall beta0B rLoB rHiB vLoB vHiB alphaB) fun eShift =>
           B.withStrict (erfDiscUniformBall beta0B omMinB vLoB vHiB alphaB cA4MaxB kaB kbB w1B nPanels) fun eDisc =>
           B.withStrict (erfTailBall beta0B w1B) fun eTail =>
           B.mul cNormB (B.add (B.add eShift eDisc) eTail)).ubOf := by
      intro w1B hw1_eq omMinB homMin_eq eShiftB heShift_eq eDiscB heDisc_eq eTailB heTail_eq
      have hbeq := erfLinErrBall_branch_eq beta0B rLoB rHiB alphaB vLoB vHiB u1B cNormB cA4MaxB kaB kbB nPanels
        w1B omMinB eShiftB eDiscB eTailB hw1_eq homMin_eq heShift_eq heDisc_eq heTail_eq
      rw [hbeq] at hok ⊢
      have hdisc_ok : eDiscB.ok = true := by
        have hsum_ok := (mul_ok_iff _ _).mp hok
        have hsd_ok := (add_ok_iff _ _).mp hsum_ok.2
        exact (add_ok_iff _ _).mp hsd_ok.1 |>.2
      have hdisc_ok' : (erfDiscUniformBall beta0B omMinB vLoB vHiB alphaB cA4MaxB kaB kbB w1B nPanels).ok = true :=
        heDisc_eq ▸ hdisc_ok
      have hw1_mem : Bmem w1B (u₁ / α) := hw1_eq ▸ Bmem_div hu1B hαB
      have homMin_mem : Bmem omMinB (1 - r_hi ^ 2) := homMin_eq ▸ Bmem_sub Bmem_one (Bmem_sq hrhiB)
      obtain ⟨_, hcov, hdisc_le'⟩ := erfDiscUniformBall_le_ubOf hβ homMin_mem hVloB hVhiB hαB
        hcA4_mem hka_mem hkb_mem hw1_mem (div_pos hu1_pos hα) hdisc_ok'
      have hdisc_le : erfDiscBound β₀ (1 - r_hi ^ 2) V_lo V_hi α cA4_max KA KB
          (uniformPanels (u₁ / α / (nPanels : ℝ)) nPanels) ≤ eDiscB.ubOf :=
        heDisc_eq ▸ hdisc_le'
      have hbd := erf_lin_bound c wt hβ₀ hrlo0 hrlo hrhi hrhi1 hc2 hVlo0 hVlo hVhi hα hwt_le
        hu1_pos hu1_cond ha46 hy_lt1 hcA4 hKA0 hKA hKB0 hKB hcov
      have hsh_mem : Bmem eShiftB (erfShiftBound β₀ r_lo r_hi V_lo V_hi α) :=
        heShift_eq ▸ Bmem_erfShiftBall hβ hrloB hrhiB hVloB hVhiB hαB
      have htl_mem : Bmem eTailB (erfTailBound β₀ (u₁ / α)) :=
        heTail_eq ▸ Bmem_erfTailBall hβ hw1_mem
      have htot_nn : 0 ≤ erfShiftBound β₀ r_lo r_hi V_lo V_hi α +
          erfDiscBound β₀ (1 - r_hi ^ 2) V_lo V_hi α cA4_max KA KB
            (uniformPanels (u₁ / α / (nPanels : ℝ)) nPanels) +
          erfTailBound β₀ (u₁ / α) := by
        have hsh_nn : 0 ≤ erfShiftBound β₀ r_lo r_hi V_lo V_hi α :=
          le_trans (Real.sqrt_nonneg _) (erf_shift_norm_le wt hβ₀ hrlo0 hrlo hrhi hrhi1 hVlo0 hVlo hVhi hα hwt_le)
        have htl_nn : 0 ≤ erfTailBound β₀ (u₁ / α) := by unfold erfTailBound; positivity
        have hdisc_nn : 0 ≤ erfDiscBound β₀ (1 - r_hi ^ 2) V_lo V_hi α cA4_max KA KB
            (uniformPanels (u₁ / α / (nPanels : ℝ)) nPanels) :=
          le_trans (Real.sqrt_nonneg _)
            (erf_disc_norm_le wt hβ₀ (hrlo0.trans_le hrlo) hrhi hrhi1 hVlo0 hVlo hVhi hα hwt_le
              hu1_pos hu1_cond ha46 hy_lt1 hcA4 hKA0 hKA hKB0 hKB hcov)
        linarith
      have htot_ub : (B.add (B.add eShiftB eDiscB) eTailB).ok = true →
          erfShiftBound β₀ r_lo r_hi V_lo V_hi α +
          erfDiscBound β₀ (1 - r_hi ^ 2) V_lo V_hi α cA4_max KA KB
            (uniformPanels (u₁ / α / (nPanels : ℝ)) nPanels) +
          erfTailBound β₀ (u₁ / α) ≤ (B.add (B.add eShiftB eDiscB) eTailB).ubOf :=
        le_ubOf_add (le_ubOf_add (Bmem_le_ubOf hsh_mem) (fun _ => hdisc_le)) (Bmem_le_ubOf htl_mem)
      exact hbd.trans (le_ubOf_mul_nonneg (Real.sqrt_nonneg _) htot_nn
        (Bmem_le_ubOf hcNorm_mem) htot_ub hok)
    exact hbranch _ rfl _ rfl _ rfl _ rfl _ rfl

end YuQ9.Cert.Base97Sound


