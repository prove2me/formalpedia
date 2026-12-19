-- Prove2me | Definitions.hex_d9.hex_a1.Def_XQ9H10V
-- name    : XQ9H10V
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-19T10:13:29.211324+00:00
-- url     : https://prove2.me/theorems/d9a14c89-e4ed-510e-8e3b-c85e89a61b4b

import Mathlib
import Definitions.hex_cf.hex_2e.Def_YuHalf_C2001
import Definitions.hex_0e.hex_ed.Def_YuHalf_C2002
import Definitions.hex_d9.hex_84.Def_YuQ9_E702
import Definitions.hex_b0.hex_da.Def_XQ9L_RatShim2
/-!
# XQ9H10V: a reduced port, cut from the published body of the source module.
#
# ATG mechanism (Arithmetic Tensor Geometry, transplanted to the Lean import graph):
#   * restriction to a face   -- only the declarations the consumer actually
#     uses are carried, plus the private helpers their bodies need;
#   * construct-don-t-store   -- the carried declarations are copied verbatim;
#     the source module is never re-stored wholesale;
#   * local map / renaming    -- every public declaration carries the suffix
#     V, so the port cannot collide with the published original
#     held by the platform base environment;
#   * two-error certificate   -- the statements are identical up to the rename
#     map (exactness), and the dropped declarations are enumerated together
#     with the no-leak check (one-sided error).  The certificate is
#     run/port_certificate_XQ9H10V.json.
#
# Price: the import hull of this port is a subset of the hull of the source, so
# the price pi = |hull| * log2(q) cannot increase (ATG: a local linear map cannot
# raise the price; a restriction to a face can only lower it).
-/


/-! upstream: YuQ9.Cert.Base97SoundTails -/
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

open YuHalf.Cert YuQ9.Cert.Base97Eval QStab

/-! ## 1. Exact `RatPair` & Ball96 Helper Soundness -/

/-- Exact real value of a `RatPair`. -/
noncomputable def ratRealV (q : RatPair) : ℝ := (q.1 : ℝ) / (q.2 : ℝ)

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

lemma intBeq_iffV (a b : Int) : intBeq a b = true ↔ a = b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n => simp [intBeq]
    | negSucc n => simp [intBeq]
  | negSucc m =>
    cases b with
    | ofNat n => simp [intBeq]
    | negSucc n => simp [intBeq]

lemma qValid_iffV (q : RatPair) : qValid q = true ↔ 0 < q.2 := by
  unfold qValid; simp [Nat.blt_eq]

lemma qValid_pos_realV {q : RatPair} (h : qValid q = true) : (0 : ℝ) < (q.2 : ℝ) :=
  Nat.cast_pos.mpr ((qValid_iffV q).mp h)

lemma qLe_soundV {x y : RatPair} (h : qLe x y = true) :
    qValid x = true ∧ qValid y = true ∧ ratRealV x ≤ ratRealV y := by
  unfold qLe at h
  obtain ⟨hx, hyz⟩ := band_eq_true_iff.mp h
  obtain ⟨hy, hle⟩ := band_eq_true_iff.mp hyz
  refine ⟨hx, hy, ?_⟩
  have hZ : x.1 * Int.ofNat y.2 ≤ y.1 * Int.ofNat x.2 := (intBle_iff _ _).mp hle
  have hR : (x.1 : ℝ) * (y.2 : ℝ) ≤ (y.1 : ℝ) * (x.2 : ℝ) := by exact_mod_cast hZ
  unfold ratRealV
  exact (div_le_div_iff₀ (qValid_pos_realV hx) (qValid_pos_realV hy)).mpr hR

lemma qLt_soundV {x y : RatPair} (h : qLt x y = true) :
    qValid x = true ∧ qValid y = true ∧ ratRealV x < ratRealV y := by
  unfold qLt at h
  obtain ⟨hx, hyz⟩ := band_eq_true_iff.mp h
  obtain ⟨hy, hlt⟩ := band_eq_true_iff.mp hyz
  refine ⟨hx, hy, ?_⟩
  have hZ : x.1 * Int.ofNat y.2 < y.1 * Int.ofNat x.2 := (intBlt_iff _ _).mp hlt
  have hR : (x.1 : ℝ) * (y.2 : ℝ) < (y.1 : ℝ) * (x.2 : ℝ) := by exact_mod_cast hZ
  unfold ratRealV
  exact (div_lt_div_iff₀ (qValid_pos_realV hx) (qValid_pos_realV hy)).mpr hR

lemma qEq_iffV {x y : RatPair} (hx : qValid x = true) (hy : qValid y = true) :
    qEq x y = true ↔ ratRealV x = ratRealV y := by
  unfold qEq
  unfold YuQ9.Cert.Base97Eval.qEq
  rw [band_eq_true_iff, band_eq_true_iff, intBeq_iffV]
  constructor
  · rintro ⟨_, _, heq⟩
    have hR : (x.1 : ℝ) * (y.2 : ℝ) = (y.1 : ℝ) * (x.2 : ℝ) := by exact_mod_cast heq
    unfold ratRealV
    exact (div_eq_div_iff (qValid_pos_realV hx).ne' (qValid_pos_realV hy).ne').mpr hR
  · intro heq
    refine ⟨hx, hy, ?_⟩
    unfold ratRealV at heq
    have hR : (x.1 : ℝ) * (y.2 : ℝ) = (y.1 : ℝ) * (x.2 : ℝ) :=
      (div_eq_div_iff (qValid_pos_realV hx).ne' (qValid_pos_realV hy).ne').mp heq
    exact_mod_cast hR

lemma ratReal_qAddV {x y : RatPair} (hx : qValid x = true) (hy : qValid y = true) :
    ratRealV (qAdd x y) = ratRealV x + ratRealV y := by
  have hx0 : (x.2 : ℝ) ≠ 0 := (qValid_pos_realV hx).ne'
  have hy0 : (y.2 : ℝ) ≠ 0 := (qValid_pos_realV hy).ne'
  show ((x.1 * (y.2 : ℤ) + y.1 * (x.2 : ℤ) : ℤ) : ℝ) / ((x.2 * y.2 : ℕ) : ℝ) =
    (x.1 : ℝ) / (x.2 : ℝ) + (y.1 : ℝ) / (y.2 : ℝ)
  push_cast; field_simp [hx0, hy0]

lemma qMul_validV {x y : RatPair} (hx : qValid x = true) (hy : qValid y = true) :
    qValid (qMul x y) = true := by
  rw [qValid_iffV] at hx hy ⊢; exact Nat.mul_pos hx hy

lemma ratReal_qMulV (x y : RatPair) : ratRealV (qMul x y) = ratRealV x * ratRealV y := by
  show ((x.1 * y.1 : ℤ) : ℝ) / ((x.2 * y.2 : ℕ) : ℝ) =
    ((x.1 : ℝ) / (x.2 : ℝ)) * ((y.1 : ℝ) / (y.2 : ℝ))
  push_cast; ring

lemma Bmem_qToBV (q : RatPair) : Bmem (qToB q) (ratRealV q) := by
  unfold qToB
  cases hq : qValid q
  · rw [bsel_false]; intro h; cases h
  · rw [bsel_true]; exact Bmem_ofRat q.1 q.2

lemma Bmem_gateBV {cond : Bool} {a : B} {x : ℝ} (ha : Bmem a x) :
    Bmem (gateB cond a) x := by
  unfold gateB
  cases cond
  · rw [bsel_false]; intro h; cases h
  · rw [bsel_true]; exact ha

lemma gateB_ok_iffV {cond : Bool} {a : B} :
    (gateB cond a).ok = true ↔ cond = true ∧ a.ok = true := by
  unfold gateB; cases cond <;> simp [bsel_true, bsel_false]

lemma Bmem_kappaBV : Bmem kappaB YuQ9.Base97.Stein.kappa := by
  unfold kappaB YuQ9.Base97.Stein.kappa
  simpa using Bmem_ofRat 399 500

lemma Bmem_of_exactEq_zeroV {a : B} {x : ℝ} (heq : B.exactEq a B.zero = true) (ha : Bmem a x) :
    x = 0 :=
  B.exactEq_sound heq ha Bmem_zero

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

lemma mul_ok_iffV (a b : B) : (B.mul a b).ok = true ↔ a.ok = true ∧ b.ok = true := by
  have hok : (B.mul a b).ok = band a.ok b.ok :=
    bsel_ok_same _ _ _ _ (mulNonnegR_ok a b _) (mulR_ok a b _)
  rw [hok]
  exact band_eq_true_iff

end YuQ9.Cert.Base97Sound


