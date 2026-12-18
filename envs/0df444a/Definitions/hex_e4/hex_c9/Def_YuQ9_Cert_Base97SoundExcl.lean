-- Prove2me | Definitions.hex_e4.hex_c9.Def_YuQ9_Cert_Base97SoundExcl
-- name    : YuQ9_Cert_Base97SoundExcl
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-18T06:16:56.753466+00:00
-- url     : https://prove2.me/theorems/e4c98fc6-ad7f-53ad-bbdf-f7d7e7eef7ca
-- title:
--   YuQ9.Cert.Base97SoundExcl: verbatim lift of upstream YuQ9/Cert/Base97SoundExcl.lean
-- statement:
--   Verbatim lift of upstream browse/YuQ9/Cert/Base97SoundExcl.lean (0 bytes) into its own platform card. The upstream import list is mapped one-for-one onto platform cards (Definitions.Def_*) and Mathlib module imports are kept as they are; the body is otherwise byte-identical to upstream: 92 public constants, 21 private. Absolute-value bars are left exactly as upstream wrote them, because no module in this card's import closure defines its own abs - the notation resolves to Mathlib's abs on a linear ordered additive commutative group, as it does upstream. Verified against the 1936-card live universe: zero constant-vs-constant collisions. Part of the YuQ9/Headline downstream lane.

import Mathlib
import Definitions.hex_19.hex_cb.Def_YuHalf_Cert_Ball96Sound
import Definitions.hex_25.hex_06.Def_YuHalf_Cert_Data_C2_B4_Base
import Definitions.hex_2b.hex_1f.Def_YuHalf_Probe_ThmImport
import Definitions.hex_9d.hex_21.Def_YuQ9_Base97_CoreRows
import Definitions.hex_9d.hex_f6.Def_YuQ9_Base97_Equalities
import Definitions.hex_03.hex_27.Def_YuQ9_Base97_Rows
import Definitions.hex_cd.hex_7e.Def_YuQ9_Base97_Stein
import Definitions.hex_8e.hex_c8.Def_YuQ9_Base97_SteinCert
import Definitions.hex_5e.hex_f2.Def_YuQ9_Base97_SteinCertSound
import Definitions.hex_a6.hex_7e.Def_YuQ9_Cert_Ball96ExtSound
import Definitions.hex_51.hex_fc.Def_YuQ9_Cert_Base97EvalRows
import Definitions.hex_7b.hex_1e.Def_YuQ9_Cert_Base97EvalTails
import Definitions.hex_8d.hex_ee.Def_YuQ9_Cert_Base97SoundTails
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
# `YuQ9.Cert.Base97SoundExcl`: Soundness of Box Parameters, Exclusions & Polynomial Building Blocks

Proves real-number soundness of the foundational pieces of `YuQ9.Cert.Base97EvalRows`:
1. `BoxParams.Sound`, rational ordering extraction, `tsB`, `steinMinorantLBB`, `steinBootIB`,
   `boxWMinB`, `rowWMinB`, `khintchineC0B`, `khintchineRefCapB`, `khintchineSteinCapB`.
2. **All 6 Non-Fourier Box Exclusions**: `exclW1RangeOK_sound`, `exclW1Gt25OK_sound`,
   `exclSourceParsevalOK_sound`, `exclIslandKhintchineOK_sound`, `exclRefinedOK_sound`,
   `exclStein97OK_sound` against `YuQ9.Base97.Rows`.
3. `SrcState`, `SepRowPoly`, binomial expansions (`binomOnePlusB`, `hcUVPolyF`, `hcFPolyF`),
   secants (`secPowB`, `secLinB`), and box auxiliary constants (`cap3..rhcExp`).
-/

set_option autoImplicit false

namespace YuQ9.Cert.Base97Sound

open YuHalf.Cert YuQ9.Cert.Base97Eval QStab YuQ9.Base97 YuQ9.Base97.Rows YuQ9.Base97.Stein

/-! ## 1. Ball96 Helper Lemmas & `BoxParams.Sound` -/

lemma bnot_eq_true (x : Bool) : bnot x = true ↔ x = false := by
  cases x <;> simp [bnot, bsel_true, bsel_false]

lemma bnot_eq_false (x : Bool) : bnot x = false ↔ x = true := by
  cases x <;> simp [bnot, bsel_true, bsel_false]

lemma Bmem_ofNat_real (n : ℕ) : Bmem (B.ofInt (Int.ofNat n)) (n : ℝ) := by
  have h := Bmem_ofInt (Int.ofNat n)
  rw [show ((Int.ofNat n : ℤ) : ℝ) = (n : ℝ) by simp] at h
  exact h

lemma Bmem_scalePow2_half {a : B} {x : ℝ} (ha : Bmem a x) :
    Bmem (B.scalePow2 a (-1)) (x / 2) := by
  have h := Bmem_scalePow2 ha (-1)
  rw [show x * (2 : ℝ) ^ (-1 : Int) = x / 2 by simp only [zpow_neg_one]; ring] at h
  exact h

lemma Bmem_scalePow2_two {a : B} {x : ℝ} (ha : Bmem a x) :
    Bmem (B.scalePow2 a 1) (2 * x) := by
  have h := Bmem_scalePow2 ha 1
  rw [show x * (2 : ℝ) ^ (1 : Int) = 2 * x by simp only [zpow_one]; ring] at h
  exact h

lemma Bmem_scalePow2_qtr {a : B} {x : ℝ} (ha : Bmem a x) :
    Bmem (B.scalePow2 a (-2)) (x / 4) := by
  have h := Bmem_scalePow2 ha (-2)
  rw [show x * (2 : ℝ) ^ (-2 : Int) = x / 4 by norm_num; ring] at h
  exact h

private lemma mk_ok' (M R : ℕ) (k : Bool) : (B.mk M R k).ok = k := rfl
private lemma fromShifted_ok' (lo hi sh : ℕ) (k : Bool) : (B.fromShifted lo hi sh k).ok = k := rfl
private lemma subR_ok (a b : B) (k : Bool) : (B.subR a b k).ok = k := rfl
private lemma negR_ok (a : B) (k : Bool) : (B.negR a k).ok = k := rfl

lemma sub_ok_iff (a b : B) : (B.sub a b).ok = true ↔ a.ok = true ∧ b.ok = true := by
  have h : (B.sub a b).ok = band a.ok b.ok := subR_ok a b _
  rw [h]; exact band_eq_true_iff

lemma neg_ok (a : B) : (B.neg a).ok = a.ok := negR_ok a a.ok

lemma min_ok_iff (a b : B) : (B.min a b).ok = true ↔ a.ok = true ∧ b.ok = true := by
  have h : (B.min a b).ok = band a.ok b.ok := fromShifted_ok' _ _ _ _
  rw [h]; exact band_eq_true_iff

private lemma scalePow2_ofNat_eq (a : B) (n : ℕ) :
    B.scalePow2 a (Int.ofNat n) =
      B.mk (Nat.sub (Nat.add B.cO (Nat.shiftLeft (Nat.sub a.M B.cO) n))
                    (Nat.shiftLeft (Nat.sub B.cO a.M) n))
           (Nat.add (Nat.shiftLeft a.R n)
                    (Nat.sub (Nat.shiftLeft (Nat.sub B.cO a.M) n)
                             (Nat.add B.cO (Nat.shiftLeft (Nat.sub a.M B.cO) n))))
           a.ok := rfl

private lemma scalePow2_negSucc_eq (a : B) (n : ℕ) :
    B.scalePow2 a (Int.negSucc n) =
      let s := Nat.add n 1
      let pS := Nat.shiftRight (Nat.sub a.M B.cO) s
      let nS := Nat.shiftRight (Nat.sub B.cO a.M) s
      B.mk (Nat.sub (Nat.add B.cO pS) nS)
           (Nat.add (Nat.add (Nat.shiftRight a.R s) 2)
                    (Nat.sub nS (Nat.add B.cO pS)))
           a.ok := rfl

lemma scalePow2_ok (a : B) (k : Int) : (B.scalePow2 a k).ok = a.ok := by
  cases k with
  | ofNat n => exact (congrArg B.ok (scalePow2_ofNat_eq a n)).trans (mk_ok' _ _ _)
  | negSucc n => exact (congrArg B.ok (scalePow2_negSucc_eq a n)).trans (mk_ok' _ _ _)

/-- Soundness predicate tying a pure-`Init` `BoxParams` to real parameters `(r, β, v)`. -/
structure _root_.YuQ9.Cert.Base97Eval.BoxParams.Sound (bp : BoxParams) (r β v : ℝ) : Prop where
  valid   : bp.valid = true
  rLoB_ok : Bmem bp.rLoB (ratReal bp.rLo)
  rHiB_ok : Bmem bp.rHiB (ratReal bp.rHi)
  r0B_ok  : Bmem bp.r0B  (ratReal bp.r0)
  bLoB_ok : Bmem bp.bLoB (ratReal bp.bLo)
  bHiB_ok : Bmem bp.bHiB (ratReal bp.bHi)
  vLoB_ok : Bmem bp.vLoB (ratReal bp.vLo)
  vHiB_ok : Bmem bp.vHiB (ratReal bp.vHi)
  hr_lo   : ratReal bp.rLo ≤ r
  hr_hi   : r ≤ ratReal bp.rHi
  hb_lo   : ratReal bp.bLo ≤ β
  hb_hi   : β ≤ ratReal bp.bHi
  hv_lo   : ratReal bp.vLo ≤ v
  hv_hi   : v ≤ ratReal bp.vHi
  hW1_hi  : bp.allowW1Range = true → β ^ 2 + v ≤ 29 / 32
  hW1_lo  : bp.allowW1Ge25 = true → 2 / 5 ≤ β ^ 2 + v

/-- Constructor for `BoxParams.mkExact` (all 7 `Bmem` enclosures come automatically from `Bmem_qToB`). -/
lemma _root_.YuQ9.Cert.Base97Eval.BoxParams.mkExact_sound {rLo rHi r0 bLo bHi vLo vHi : RatPair}
    {allowW1Range allowW1Ge25 : Bool} {r β v : ℝ}
    (hvalid : (BoxParams.mkExact rLo rHi r0 bLo bHi vLo vHi allowW1Range allowW1Ge25).valid = true)
    (hr_lo : ratReal rLo ≤ r) (hr_hi : r ≤ ratReal rHi)
    (hb_lo : ratReal bLo ≤ β) (hb_hi : β ≤ ratReal bHi)
    (hv_lo : ratReal vLo ≤ v) (hv_hi : v ≤ ratReal vHi)
    (hW1_hi : allowW1Range = true → β ^ 2 + v ≤ 29 / 32)
    (hW1_lo : allowW1Ge25 = true → 2 / 5 ≤ β ^ 2 + v) :
    (BoxParams.mkExact rLo rHi r0 bLo bHi vLo vHi allowW1Range allowW1Ge25).Sound r β v :=
  ⟨hvalid, Bmem_qToB _, Bmem_qToB _, Bmem_qToB _, Bmem_qToB _, Bmem_qToB _, Bmem_qToB _,
   Bmem_qToB _, hr_lo, hr_hi, hb_lo, hb_hi, hv_lo, hv_hi, hW1_hi, hW1_lo⟩

/-- Unpack all rational ordering inequalities and `qValid` flags from `bp.valid = true`. -/
lemma _root_.YuQ9.Cert.Base97Eval.BoxParams.valid_order {bp : BoxParams} (hv : bp.valid = true) :
    (0 ≤ ratReal bp.rLo ∧ ratReal bp.rLo ≤ ratReal bp.rHi ∧
     ratReal bp.rHi ≤ ratReal bp.r0 ∧ ratReal bp.r0 ≤ 1) ∧
    (0 ≤ ratReal bp.bLo ∧ ratReal bp.bLo ≤ ratReal bp.bHi ∧ ratReal bp.bHi ≤ 1) ∧
    (0 ≤ ratReal bp.vLo ∧ ratReal bp.vLo ≤ ratReal bp.vHi ∧ ratReal bp.vHi ≤ 1) ∧
    (qValid bp.rLo = true ∧ qValid bp.rHi = true ∧ qValid bp.r0 = true ∧
     qValid bp.bLo = true ∧ qValid bp.bHi = true ∧
     qValid bp.vLo = true ∧ qValid bp.vHi = true) := by
  unfold BoxParams.valid at hv
  obtain ⟨h1, hv⟩ := band_eq_true_iff.mp hv
  obtain ⟨h2, hv⟩ := band_eq_true_iff.mp hv
  obtain ⟨h3, hv⟩ := band_eq_true_iff.mp hv
  obtain ⟨h4, hv⟩ := band_eq_true_iff.mp hv
  obtain ⟨h5, hv⟩ := band_eq_true_iff.mp hv
  obtain ⟨h6, hv⟩ := band_eq_true_iff.mp hv
  obtain ⟨h7, hv⟩ := band_eq_true_iff.mp hv
  obtain ⟨h8, hv⟩ := band_eq_true_iff.mp hv
  obtain ⟨h9, hv⟩ := band_eq_true_iff.mp hv
  obtain ⟨h10, _⟩ := band_eq_true_iff.mp hv
  have s1 := qLe_sound h1; have s2 := qLe_sound h2; have s3 := qLe_sound h3; have s4 := qLe_sound h4
  have s5 := qLe_sound h5; have s6 := qLe_sound h6; have s7 := qLe_sound h7
  have s8 := qLe_sound h8; have s9 := qLe_sound h9; have s10 := qLe_sound h10
  have hz : ratReal (0, 1) = 0 := by unfold ratReal; norm_num
  have ho : ratReal (1, 1) = 1 := by unfold ratReal; norm_num
  refine ⟨⟨by linarith [s1.2.2], s2.2.2, s3.2.2, by linarith [s4.2.2]⟩,
    ⟨by linarith [s5.2.2], s6.2.2, by linarith [s7.2.2]⟩,
    ⟨by linarith [s8.2.2], s9.2.2, by linarith [s10.2.2]⟩,
    ⟨s1.2.1, s2.2.1, s3.2.1, s5.2.1, s6.2.1, s8.2.1, s9.2.1⟩⟩

lemma _root_.YuQ9.Cert.Base97Eval.BoxParams.Sound.rIvB_mem {bp : BoxParams} {r β v : ℝ} (h : bp.Sound r β v) :
    Bmem bp.rIvB r :=
  Bmem_hull h.rLoB_ok h.rHiB_ok ⟨le_trans (min_le_left _ _) h.hr_lo, le_trans h.hr_hi (le_max_right _ _)⟩

/-! ## 2. Canonical Tangents, Stein Minorants & All 6 Non-Fourier Box Exclusions -/

noncomputable def tsReal (j : ℕ) : ℝ := ratReal (tsRat j)

lemma tsReal_eq_TS_val (j : Fin 7) : tsReal j.1 = TS_val j := by
  fin_cases j <;> simp [tsReal, tsRat, ratReal, TS_val]

lemma tsReal_nonneg (j : ℕ) : 0 ≤ tsReal j := by
  rcases j with _ | _ | _ | _ | _ | _ | _ <;> simp [tsReal, tsRat, ratReal] <;> norm_num

lemma Bmem_tsB (j : ℕ) : Bmem (tsB j) (tsReal j) := Bmem_qToB (tsRat j)

lemma Bmem_steinMinorantLBB (j : Fin 5) {mB dbar2B : B} {M δbar2 : ℝ}
    (hm : Bmem mB M) (hd : Bmem dbar2B δbar2) :
    Bmem (steinMinorantLBB j.1 mB dbar2B) (minorantMomentLB j M δbar2) := by
  unfold steinMinorantLBB minorantMomentLB
  fin_cases j <;>
  · dsimp only [steinMinorant, steinS12, YuQ9.Base97.Stein.minorantOfFin,
      YuQ9.Base97.SteinCert.minorant0, YuQ9.Base97.SteinCert.minorant1,
      YuQ9.Base97.SteinCert.minorant2, YuQ9.Base97.SteinCert.minorant3,
      YuQ9.Base97.SteinCert.minorant4, YuQ9.Base97.SteinCert.S12]
    refine Bmem_div
      (Bmem_sub
        (Bmem_add (Bmem_sub (Bmem_ofNat_real _) (Bmem_mul (Bmem_ofNat_real _) hm))
                  (Bmem_mul (Bmem_ofNat_real _) (Bmem_sub Bmem_one hd)))
        (Bmem_mul Bmem_three (Bmem_ofNat_real _)))
      (Bmem_ofNat_real _)

lemma Bmem_steinBootIB {mB dbar2B : B} {M δbar2 : ℝ}
    (hm : Bmem mB M) (hd : Bmem dbar2B δbar2) :
    Bmem (steinBootIB mB dbar2B) (steinBootI M δbar2) := by
  unfold steinBootIB steinBootI
  have h34 : Bmem (B.ofRat 3 4) (3 / 4 : ℝ) := by
    have h := Bmem_ofRat 3 4; rw [show ((3 : ℤ) : ℝ) / ((4 : ℕ) : ℝ) = 3 / 4 by norm_num] at h; exact h
  have h38 : Bmem (B.ofRat 3 8) (3 / 8 : ℝ) := by
    have h := Bmem_ofRat 3 8; rw [show ((3 : ℤ) : ℝ) / ((8 : ℕ) : ℝ) = 3 / 8 by norm_num] at h; exact h
  exact Bmem_min h34
    (Bmem_max h38
      (Bmem_max (Bmem_steinMinorantLBB 0 hm hd)
        (Bmem_max (Bmem_steinMinorantLBB 1 hm hd)
          (Bmem_max (Bmem_steinMinorantLBB 2 hm hd)
            (Bmem_max (Bmem_steinMinorantLBB 3 hm hd) (Bmem_steinMinorantLBB 4 hm hd))))))

noncomputable def boxWMinReal (bp : BoxParams) : ℝ :=
  if bp.allowW1Ge25 then max (2 / 5 : ℝ) (ratReal bp.bLo ^ 2 + ratReal bp.vLo)
  else ratReal bp.bLo ^ 2 + ratReal bp.vLo

noncomputable def rowWMinReal (bp : BoxParams) : ℝ :=
  max (2 / 5 : ℝ) (ratReal bp.bLo ^ 2 + ratReal bp.vLo)

lemma Bmem_boxWMinB {bp : BoxParams} {r β v : ℝ} (h : bp.Sound r β v) :
    Bmem (boxWMinB bp) (boxWMinReal bp) := by
  unfold boxWMinB boxWMinReal
  have hw := Bmem_add (Bmem_sq h.bLoB_ok) h.vLoB_ok
  have h25 : Bmem (B.ofRat 2 5) (2 / 5 : ℝ) := by
    have h' := Bmem_ofRat 2 5; rw [show ((2 : ℤ) : ℝ) / ((5 : ℕ) : ℝ) = 2 / 5 by norm_num] at h'; exact h'
  cases bp.allowW1Ge25
  · rw [bsel_false, if_neg (by decide)]; exact hw
  · rw [bsel_true, if_pos rfl]; exact Bmem_max h25 hw

lemma boxWMinReal_le {bp : BoxParams} {r β v : ℝ} (h : bp.Sound r β v) :
    boxWMinReal bp ≤ β ^ 2 + v := by
  have hord := BoxParams.valid_order h.valid
  have hwlo : ratReal bp.bLo ^ 2 + ratReal bp.vLo ≤ β ^ 2 + v := by
    nlinarith [hord.2.1.1, h.hb_lo, h.hv_lo]
  unfold boxWMinReal
  split_ifs with hf
  · exact max_le (h.hW1_lo hf) hwlo
  · exact hwlo

lemma Bmem_rowWMinB {bp : BoxParams} {r β v : ℝ} (h : bp.Sound r β v) :
    Bmem (rowWMinB bp) (rowWMinReal bp) := by
  unfold rowWMinB rowWMinReal
  have h25 : Bmem (B.ofRat 2 5) (2 / 5 : ℝ) := by
    have h' := Bmem_ofRat 2 5; rw [show ((2 : ℤ) : ℝ) / ((5 : ℕ) : ℝ) = 2 / 5 by norm_num] at h'; exact h'
  exact Bmem_max h25 (Bmem_add (Bmem_sq h.bLoB_ok) h.vLoB_ok)

lemma Bmem_khintchineC0B {bHi2B wMinB : B} {bHi2 wMin : ℝ}
    (hb : Bmem bHi2B bHi2) (hw : Bmem wMinB wMin) :
    Bmem (khintchineC0B bHi2B wMinB) (1 / Real.sqrt (1 - bHi2 / wMin)) := by
  unfold khintchineC0B
  have h := Bmem_inv (Bmem_sqrt (Bmem_sub Bmem_one (Bmem_div hb hw)))
  rw [← one_div] at h
  exact Bmem_gateB h

lemma khintchineC0B_dom_of_ok {bHi2B wMinB : B} {bHi2 wMin : ℝ}
    (hb : Bmem bHi2B bHi2) (hw : Bmem wMinB wMin)
    (hok : (khintchineC0B bHi2B wMinB).ok = true) : bHi2 < wMin :=
  B.lt_sound ((gateB_ok_iff.mp hok).1) hb hw

lemma Bmem_khintchineRefCapB {c0B : B} {C0 : ℝ} (hc0 : Bmem c0B C0) :
    Bmem (khintchineRefCapB c0B) (kappa * (C0 / 2 - 1 / 8)) := by
  unfold khintchineRefCapB
  have h18 : Bmem (B.ofRat 1 8) (1 / 8 : ℝ) := by
    have h := Bmem_ofRat 1 8; rw [show ((1 : ℤ) : ℝ) / ((8 : ℕ) : ℝ) = 1 / 8 by norm_num] at h; exact h
  exact Bmem_mul Bmem_kappaB (Bmem_sub (Bmem_scalePow2_half hc0) h18)

private lemma khintchineRefCapB_eq (c0B : B) :
    khintchineRefCapB c0B = B.mul kappaB (B.sub (B.scalePow2 c0B (-1)) (B.ofRat 1 8)) := rfl

lemma khintchineRefCapB_c0_ok {c0B : B} (hok : (khintchineRefCapB c0B).ok = true) :
    c0B.ok = true := by
  rw [khintchineRefCapB_eq] at hok
  have h1 := ((sub_ok_iff _ _).mp ((mul_ok_iff _ _).mp hok).2).1
  rwa [scalePow2_ok] at h1

private lemma khintchineSteinCapB_eq (bHi2B wMinB c0B : B)
    (dbar2 mB iB : B)
    (hd : dbar2 = B.div bHi2B wMinB)
    (hm : mB = B.min B.one (B.mul kappaB (B.add B.one (B.mul (B.sub (B.scalePow2 c0B (-1)) (B.ofRat 1 8)) dbar2))))
    (hi : iB = steinBootIB mB dbar2) :
    khintchineSteinCapB bHi2B wMinB c0B =
      B.mul kappaB (B.sub (B.scalePow2 c0B (-1)) (B.div iB B.three)) := by
  unfold khintchineSteinCapB
  rw [← hd, B.withStrict_eq, ← hm, B.withStrict_eq, ← hi, B.withStrict_eq]

lemma Bmem_khintchineSteinCapB {bHi2B wMinB c0B : B} {bHi2 wMin C0 : ℝ}
    (hb : Bmem bHi2B bHi2) (hw : Bmem wMinB wMin) (hc0 : Bmem c0B C0) :
    Bmem (khintchineSteinCapB bHi2B wMinB c0B)
      (let δbar2 := bHi2 / wMin
       let M := min 1 (kappa * (1 + (C0 / 2 - 1 / 8) * δbar2))
       let I := steinBootI M δbar2
       kappa * (C0 / 2 - I / 3)) := by
  have hstep :
      ∀ (dbar2 : B), dbar2 = B.div bHi2B wMinB →
      ∀ (mB : B), mB = B.min B.one (B.mul kappaB (B.add B.one (B.mul (B.sub (B.scalePow2 c0B (-1)) (B.ofRat 1 8)) dbar2))) →
      ∀ (iB : B), iB = steinBootIB mB dbar2 →
      Bmem (khintchineSteinCapB bHi2B wMinB c0B)
        (let δbar2 := bHi2 / wMin
         let M := min 1 (kappa * (1 + (C0 / 2 - 1 / 8) * δbar2))
         let I := steinBootI M δbar2
         kappa * (C0 / 2 - I / 3)) := by
    intro dbar2 hd mB hm iB hi
    rw [khintchineSteinCapB_eq bHi2B wMinB c0B dbar2 mB iB hd hm hi]
    have h18 : Bmem (B.ofRat 1 8) (1 / 8 : ℝ) := by
      have h := Bmem_ofRat 1 8; rw [show ((1 : ℤ) : ℝ) / ((8 : ℕ) : ℝ) = 1 / 8 by norm_num] at h; exact h
    have hd_m : Bmem dbar2 (bHi2 / wMin) := hd ▸ Bmem_div hb hw
    have hm_m : Bmem mB (min 1 (kappa * (1 + (C0 / 2 - 1 / 8) * (bHi2 / wMin)))) :=
      hm ▸ Bmem_min Bmem_one (Bmem_mul Bmem_kappaB (Bmem_add Bmem_one (Bmem_mul (Bmem_sub (Bmem_scalePow2_half hc0) h18) hd_m)))
    have hi_m : Bmem iB (steinBootI (min 1 (kappa * (1 + (C0 / 2 - 1 / 8) * (bHi2 / wMin)))) (bHi2 / wMin)) :=
      hi ▸ Bmem_steinBootIB hm_m hd_m
    exact Bmem_mul Bmem_kappaB (Bmem_sub (Bmem_scalePow2_half hc0) (Bmem_div hi_m Bmem_three))
  exact hstep _ rfl _ rfl _ rfl

lemma khintchineSteinCapB_c0_ok {bHi2B wMinB c0B : B}
    (hok : (khintchineSteinCapB bHi2B wMinB c0B).ok = true) : c0B.ok = true := by
  have hstep :
      ∀ (dbar2 : B), dbar2 = B.div bHi2B wMinB →
      ∀ (mB : B), mB = B.min B.one (B.mul kappaB (B.add B.one (B.mul (B.sub (B.scalePow2 c0B (-1)) (B.ofRat 1 8)) dbar2))) →
      ∀ (iB : B), iB = steinBootIB mB dbar2 →
      c0B.ok = true := by
    intro dbar2 hd mB hm iB hi
    rw [khintchineSteinCapB_eq bHi2B wMinB c0B dbar2 mB iB hd hm hi] at hok
    have h1 := ((mul_ok_iff _ _).mp hok).2
    have h2 := ((sub_ok_iff _ _).mp h1).1
    rwa [scalePow2_ok] at h2
  exact hstep _ rfl _ rfl _ rfl

/-- Exclusion (1) `w1_range` soundness. -/
theorem exclW1RangeOK_sound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : SectionLaw ι) {bp : BoxParams} {r : ℝ}
    (hbp : bp.Sound r S.β S.v) (hexcl : exclW1RangeOK bp = true) : False := by
  unfold exclW1RangeOK at hexcl
  have hord := BoxParams.valid_order hbp.valid
  have hor := (band_eq_true_iff.mp hexcl).2
  rcases bor_eq_true_iff.mp hor with hhi | hlo
  · obtain ⟨hflag, hlt⟩ := band_eq_true_iff.mp hhi
    have hreal := (qLt_sound hlt).2.2
    rw [ratReal_qAdd (qMul_valid hord.2.2.2.2.2.2.1 hord.2.2.2.2.2.2.1) hord.2.2.2.2.2.2.2.2.1,
        ratReal_qMul] at hreal
    have h29 : ratReal (29, 32) = 29 / 32 := by unfold ratReal; norm_num
    rw [h29] at hreal
    have hW1 := hbp.hW1_hi hflag
    nlinarith [hord.2.1.1, hbp.hb_lo, hbp.hv_lo, S.β_nonneg]
  · obtain ⟨hflag, hlt⟩ := band_eq_true_iff.mp hlo
    have hreal := (qLt_sound hlt).2.2
    rw [ratReal_qAdd (qMul_valid hord.2.2.2.2.2.2.2.1 hord.2.2.2.2.2.2.2.1) hord.2.2.2.2.2.2.2.2.2,
        ratReal_qMul] at hreal
    have h25 : ratReal (2, 5) = 2 / 5 := by unfold ratReal; norm_num
    rw [h25] at hreal
    have hW1 := hbp.hW1_lo hflag
    nlinarith [hord.2.1.1, hbp.hb_hi, hbp.hv_hi, S.β_nonneg]

/-- Exclusion (1b) `w1_gt_2_5` soundness (for Claim 4 mid subcover where `W₁ ≤ 2/5`). -/
theorem exclW1Gt25OK_sound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : SectionLaw ι) {bp : BoxParams} {r : ℝ}
    (hbp : bp.Sound r S.β S.v) (hW1 : S.β ^ 2 + S.v ≤ 2 / 5)
    (hexcl : exclW1Gt25OK bp = true) : False := by
  unfold exclW1Gt25OK at hexcl
  have hord := BoxParams.valid_order hbp.valid
  have hreal := (qLt_sound (band_eq_true_iff.mp hexcl).2).2.2
  rw [ratReal_qAdd (qMul_valid hord.2.2.2.2.2.2.1 hord.2.2.2.2.2.2.1) hord.2.2.2.2.2.2.2.2.1,
      ratReal_qMul] at hreal
  have h25 : ratReal (2, 5) = 2 / 5 := by unfold ratReal; norm_num
  rw [h25] at hreal
  nlinarith [hord.2.1.1, hbp.hb_lo, hbp.hv_lo, S.β_nonneg]

/-- Exclusion (2) `source_parseval` soundness against `Rows.excl_source_parseval`. -/
theorem exclSourceParsevalOK_sound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : SectionLaw ι) {bp : BoxParams} {r : ℝ}
    (hbp : bp.Sound r S.β S.v) (hexcl : exclSourceParsevalOK bp = true) : False := by
  unfold exclSourceParsevalOK at hexcl
  have hord := BoxParams.valid_order hbp.valid
  have hreal := (qLt_sound (band_eq_true_iff.mp hexcl).2).2.2
  rw [ratReal_qAdd hord.2.2.2.2.2.2.1 hord.2.2.2.2.2.2.2.2.1] at hreal
  have h1 : ratReal (1, 1) = 1 := by unfold ratReal; norm_num
  rw [h1] at hreal
  exact Rows.excl_source_parseval S hbp.hb_lo hbp.hv_lo hreal

/-- Exclusion (3) `island_khintchine` soundness against `Rows.excl_island_khintchine`. -/
theorem exclIslandKhintchineOK_sound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : SectionLaw ι) {bp : BoxParams} {r : ℝ}
    (hbp : bp.Sound r S.β S.v) (hexcl : exclIslandKhintchineOK bp = true) : False := by
  unfold exclIslandKhintchineOK at hexcl
  have hord := BoxParams.valid_order hbp.valid
  have hbody := (band_eq_true_iff.mp hexcl).2
  rw [B.withStrict_eq, B.withStrict_eq] at hbody
  obtain ⟨hdom_b, hrest⟩ := band_eq_true_iff.mp hbody
  rw [B.withStrict_eq, B.withStrict_eq] at hrest
  obtain ⟨hden_b, hgap_b⟩ := band_eq_true_iff.mp hrest
  have hwLo := Bmem_add (Bmem_sq hbp.bLoB_ok) hbp.vLoB_ok
  have hbHi2 := Bmem_sq hbp.bHiB_ok
  have hdom : ratReal bp.bHi ^ 2 < ratReal bp.bLo ^ 2 + ratReal bp.vLo :=
    B.lt_sound hdom_b hbHi2 hwLo
  have hs_mem := Bmem_sqrt hwLo
  have hden_mem := Bmem_sqrt (Bmem_mul hwLo (Bmem_sub hwLo hbHi2))
  have hden_pos : 0 < Real.sqrt ((ratReal bp.bLo ^ 2 + ratReal bp.vLo) *
      (ratReal bp.bLo ^ 2 + ratReal bp.vLo - ratReal bp.bHi ^ 2)) :=
    B.pos_sound hden_b hden_mem
  have hgap : kappa * (1 + ratReal bp.bHi ^ 2 /
      Real.sqrt ((ratReal bp.bLo ^ 2 + ratReal bp.vLo) *
        (ratReal bp.bLo ^ 2 + ratReal bp.vLo - ratReal bp.bHi ^ 2))) <
      Real.sqrt (ratReal bp.bLo ^ 2 + ratReal bp.vLo) :=
    B.lt_sound hgap_b (Bmem_mul Bmem_kappaB (Bmem_add Bmem_one (Bmem_div hbHi2 hden_mem))) hs_mem
  exact Rows.excl_island_khintchine S hord.2.1.1 hbp.hb_lo hbp.hb_hi hbp.hv_lo hdom
    le_rfl hden_pos le_rfl hgap

/-- Helper: soundness of `exclTangentAtOK`. -/
lemma exclTangentAtOK_sound {bLo2B bHi2B vLoB capB sB : B} {B_lo B_hi V_lo cap s : ℝ}
    (hbLo2 : Bmem bLo2B (B_lo ^ 2)) (hbHi2 : Bmem bHi2B (B_hi ^ 2))
    (hvLo : Bmem vLoB V_lo) (hcap : Bmem capB cap) (hs : Bmem sB s)
    (hok : exclTangentAtOK bLo2B bHi2B vLoB capB sB = true) :
    0 ≤ s ∧ 0 ≤ (3 / 2 : ℝ) * s - kappa ∧
    s ^ 3 / 2 < ((3 / 2 : ℝ) * s - kappa) * V_lo +
      ((3 / 2 : ℝ) * s - kappa - cap) *
        (if 0 ≤ (3 / 2 : ℝ) * s - kappa - cap then B_lo ^ 2 else B_hi ^ 2) := by
  unfold exclTangentAtOK at hok
  rw [B.withStrict_eq, B.withStrict_eq] at hok
  obtain ⟨hs_b, hrest⟩ := band_eq_true_iff.mp hok
  obtain ⟨ha_b, hlt_b⟩ := band_eq_true_iff.mp hrest
  have h32 : Bmem (B.ofRat 3 2) (3 / 2 : ℝ) := by
    have h := Bmem_ofRat 3 2; rw [show ((3 : ℤ) : ℝ) / ((2 : ℕ) : ℝ) = 3 / 2 by norm_num] at h; exact h
  have ha_mem := Bmem_sub (Bmem_mul h32 hs) Bmem_kappaB
  have hd_mem := Bmem_sub ha_mem hcap
  have hs0 : 0 ≤ s := B.nonneg_sound hs_b hs
  have ha0 : 0 ≤ (3 / 2 : ℝ) * s - kappa := B.nonneg_sound ha_b ha_mem
  have hlt := B.lt_sound hlt_b (Bmem_scalePow2_half (Bmem_powNat hs 3))
    (Bmem_add (Bmem_mul ha_mem hvLo) (Bmem_min (Bmem_mul hd_mem hbLo2) (Bmem_mul hd_mem hbHi2)))
  refine ⟨hs0, ha0, ?_⟩
  split_ifs with hD
  · linarith [min_le_left (((3 / 2 : ℝ) * s - kappa - cap) * B_lo ^ 2) (((3 / 2 : ℝ) * s - kappa - cap) * B_hi ^ 2)]
  · linarith [min_le_right (((3 / 2 : ℝ) * s - kappa - cap) * B_lo ^ 2) (((3 / 2 : ℝ) * s - kappa - cap) * B_hi ^ 2)]

/-- Helper: soundness of `exclTangentTSOK` yields an explicit `s ∈ TS` satisfying the tangent gap. -/
lemma exclTangentTSOK_sound {bLo2B bHi2B vLoB capB : B} {B_lo B_hi V_lo cap : ℝ}
    (hbLo2 : Bmem bLo2B (B_lo ^ 2)) (hbHi2 : Bmem bHi2B (B_hi ^ 2))
    (hvLo : Bmem vLoB V_lo) (hcap : Bmem capB cap)
    (hok : exclTangentTSOK bLo2B bHi2B vLoB capB = true) :
    ∃ s : ℝ, 0 ≤ s ∧ 0 ≤ (3 / 2 : ℝ) * s - kappa ∧
      s ^ 3 / 2 < ((3 / 2 : ℝ) * s - kappa) * V_lo +
        ((3 / 2 : ℝ) * s - kappa - cap) *
          (if 0 ≤ (3 / 2 : ℝ) * s - kappa - cap then B_lo ^ 2 else B_hi ^ 2) := by
  unfold exclTangentTSOK at hok
  rcases bor_eq_true_iff.mp hok with h | h
  · exact ⟨tsReal 0, exclTangentAtOK_sound hbLo2 hbHi2 hvLo hcap (Bmem_tsB 0) h⟩
  rcases bor_eq_true_iff.mp h with h | h
  · exact ⟨tsReal 1, exclTangentAtOK_sound hbLo2 hbHi2 hvLo hcap (Bmem_tsB 1) h⟩
  rcases bor_eq_true_iff.mp h with h | h
  · exact ⟨tsReal 2, exclTangentAtOK_sound hbLo2 hbHi2 hvLo hcap (Bmem_tsB 2) h⟩
  rcases bor_eq_true_iff.mp h with h | h
  · exact ⟨tsReal 3, exclTangentAtOK_sound hbLo2 hbHi2 hvLo hcap (Bmem_tsB 3) h⟩
  rcases bor_eq_true_iff.mp h with h | h
  · exact ⟨tsReal 4, exclTangentAtOK_sound hbLo2 hbHi2 hvLo hcap (Bmem_tsB 4) h⟩
  rcases bor_eq_true_iff.mp h with h | h
  · exact ⟨tsReal 5, exclTangentAtOK_sound hbLo2 hbHi2 hvLo hcap (Bmem_tsB 5) h⟩
  exact ⟨tsReal 6, exclTangentAtOK_sound hbLo2 hbHi2 hvLo hcap (Bmem_tsB 6) h⟩

/-- Exclusion (4) `refined` soundness against `Rows.excl_refined`. -/
theorem exclRefinedOK_sound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : SectionLaw ι) {bp : BoxParams} {r : ℝ}
    (hbp : bp.Sound r S.β S.v) (hexcl : exclRefinedOK bp = true) : False := by
  unfold exclRefinedOK at hexcl
  have hord := BoxParams.valid_order hbp.valid
  have hbody := (band_eq_true_iff.mp hexcl).2
  rw [B.withStrict_eq, B.withStrict_eq] at hbody
  obtain ⟨hdom_b, hrest⟩ := band_eq_true_iff.mp hbody
  rw [B.withStrict_eq, B.withStrict_eq] at hrest
  have hwMin := Bmem_boxWMinB hbp
  have hbHi2 := Bmem_sq hbp.bHiB_ok
  have hdom : ratReal bp.bHi ^ 2 < boxWMinReal bp := B.lt_sound hdom_b hbHi2 hwMin
  have hc0 := Bmem_khintchineC0B hbHi2 hwMin
  have hcap := Bmem_khintchineRefCapB hc0
  obtain ⟨s, hs0, ha0, hgap⟩ := exclTangentTSOK_sound (Bmem_sq hbp.bLoB_ok) hbHi2 hbp.vLoB_ok hcap hrest
  exact Rows.excl_refined S hord.2.1.1 hbp.hb_lo hbp.hb_hi hbp.hv_lo (boxWMinReal_le hbp) hdom le_rfl hs0 ha0 hgap

/-- Exclusion (5) `stein97` soundness against `Rows.excl_stein97`. -/
theorem exclStein97OK_sound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : SectionLaw ι) {bp : BoxParams} {r : ℝ}
    (hbp : bp.Sound r S.β S.v) (hexcl : exclStein97OK bp = true) : False := by
  unfold exclStein97OK at hexcl
  have hord := BoxParams.valid_order hbp.valid
  have hbody := (band_eq_true_iff.mp hexcl).2
  rw [B.withStrict_eq, B.withStrict_eq] at hbody
  obtain ⟨hdom_b, hrest⟩ := band_eq_true_iff.mp hbody
  rw [B.withStrict_eq, B.withStrict_eq] at hrest
  have hwMin := Bmem_boxWMinB hbp
  have hbHi2 := Bmem_sq hbp.bHiB_ok
  have hdom : ratReal bp.bHi ^ 2 < boxWMinReal bp := B.lt_sound hdom_b hbHi2 hwMin
  have hc0 := Bmem_khintchineC0B hbHi2 hwMin
  have hcap := Bmem_khintchineSteinCapB hbHi2 hwMin hc0
  obtain ⟨s, hs0, ha0, hgap⟩ := exclTangentTSOK_sound (Bmem_sq hbp.bLoB_ok) hbHi2 hbp.vLoB_ok hcap hrest
  exact Rows.excl_stein97 S hord.2.1.1 hbp.hb_lo hbp.hb_hi hbp.hv_lo (boxWMinReal_le hbp) hdom le_rfl hs0 ha0 hgap

/-! ## 3. `SrcState`, `SepRowPoly`, Secants & Binomial Expansion Soundness -/

def _root_.YuQ9.Cert.Base97Eval.SrcState.cReal : SrcState → ℝ
  | .neg1 => -1
  | .zero => 0
  | .pos1 => 1

def _root_.YuQ9.Cert.Base97Eval.SrcState.dReal : SrcState → ℝ
  | .neg1 => 0
  | .zero => 1
  | .pos1 => 0

lemma _root_.YuQ9.Cert.Base97Eval.SrcState.Bmem_cB (st : SrcState) : Bmem st.cB st.cReal := by
  cases st
  · exact Bmem_negOne
  · exact Bmem_zero
  · exact Bmem_one

lemma _root_.YuQ9.Cert.Base97Eval.SrcState.Bmem_dB (st : SrcState) : Bmem st.dB st.dReal := by
  cases st
  · exact Bmem_zero
  · exact Bmem_one
  · exact Bmem_zero

lemma _root_.YuQ9.Cert.Base97Eval.SrcState.exists_of_cd {c d : ℝ}
    (hc : c = -1 ∨ c = 0 ∨ c = 1) (hd : d = 0 ∨ d = 1) (hcd : c ^ 2 + d = 1) :
    ∃ st : SrcState, st.cReal = c ∧ st.dReal = d := by
  rcases hc with rfl | rfl | rfl <;> rcases hd with rfl | rfl
  · exact ⟨.neg1, rfl, rfl⟩
  · norm_num at hcd
  · norm_num at hcd
  · exact ⟨.zero, rfl, rfl⟩
  · exact ⟨.pos1, rfl, rfl⟩
  · norm_num at hcd

/-- Real Horner evaluation matching `SepRowPoly.evalUniB`. -/
def evalUniReal : List ℝ → ℝ → ℝ
  | [], _ => 0
  | c :: cs, y => c + y * evalUniReal cs y

lemma Bmem_evalUniB : ∀ {csB : List B} {cs : List ℝ} {yB : B} {y : ℝ},
    List.Forall₂ Bmem csB cs → Bmem yB y →
    Bmem (SepRowPoly.evalUniB csB yB) (evalUniReal cs y)
  | [], [], _, _, .nil, _ => Bmem_zero
  | _ :: _, _ :: _, _, _, .cons h0 hrest, hy =>
    Bmem_add h0 (Bmem_mul hy (Bmem_evalUniB hrest hy))

/-- Real bivariate monomial list evaluation matching `SepRowPoly.evalBiB`. -/
def evalBiReal : List (ℕ × ℕ × ℝ) → ℝ → ℝ → ℝ
  | [], _, _ => 0
  | (i, j, c) :: rest, a, b => c * (a ^ i * b ^ j) + evalBiReal rest a b

lemma Bmem_evalBiB : ∀ {tsB : List (ℕ × ℕ × B)} {ts : List (ℕ × ℕ × ℝ)} {aB bB : B} {a b : ℝ},
    List.Forall₂ (fun x y => x.1 = y.1 ∧ x.2.1 = y.2.1 ∧ Bmem x.2.2 y.2.2) tsB ts →
    Bmem aB a → Bmem bB b →
    Bmem (SepRowPoly.evalBiB tsB aB bB) (evalBiReal ts a b)
  | [], [], _, _, _, _, .nil, _, _ => Bmem_zero
  | (_, _, _) :: _, (_, _, _) :: _, _, _, _, _, .cons ⟨h1, h2, h3⟩ hrest, ha, hb => by
    subst h1; subst h2
    exact Bmem_add (Bmem_mul h3 (Bmem_mul (Bmem_powNat ha _) (Bmem_powNat hb _)))
      (Bmem_evalBiB hrest ha hb)

lemma evalBiReal_append (l1 l2 : List (ℕ × ℕ × ℝ)) (a b : ℝ) :
    evalBiReal (l1 ++ l2) a b = evalBiReal l1 a b + evalBiReal l2 a b := by
  induction l1 with
  | nil => simp [evalBiReal]
  | cons t rest ih => rcases t with ⟨i, j, c⟩; simp [evalBiReal, ih, add_assoc]

lemma forall₂_append {α β : Type*} {R : α → β → Prop} {l1 l2 : List α} {r1 r2 : List β}
    (h1 : List.Forall₂ R l1 r1) (h2 : List.Forall₂ R l2 r2) :
    List.Forall₂ R (l1 ++ l2) (r1 ++ r2) := by
  induction h1 with
  | nil => exact h2
  | cons ha _ ih => exact .cons ha ih

lemma Bmem_evalUniB_nil {yB : B} : Bmem (SepRowPoly.evalUniB [] yB) 0 := Bmem_zero

lemma Bmem_evalBiB_nil {aB bB : B} : Bmem (SepRowPoly.evalBiB [] aB bB) 0 := Bmem_zero

lemma Bmem_evalB_polyOnly {p : SepRowPoly} {aB bB yB : B} {a b pf pa pb pc : ℝ}
    (hwU : p.wU = B.zero) (hwB : p.wB = B.zero) (hwOB : p.wOB = B.zero) (hwV : p.wV = B.zero)
    (ha : Bmem aB a) (hb : Bmem bB b)
    (hF : Bmem (SepRowPoly.evalBiB p.polyF aB bB) pf)
    (hA : Bmem (SepRowPoly.evalUniB p.polyA yB) pa)
    (hB : Bmem (SepRowPoly.evalUniB p.polyB yB) pb)
    (hC : Bmem (SepRowPoly.evalUniB p.polyC yB) pc) :
    Bmem (p.evalB aB bB yB) (pf + a * pa + (b * pb + pc)) := by
  unfold SepRowPoly.evalB
  rw [hwU, hwB, hwOB, hwV]
  have hz : B.exactEq B.zero B.zero = true := by decide +kernel
  rw [hz, bsel_true]
  have h1 := Bmem_sub (Bmem_add (Bmem_add hF (Bmem_mul ha hA)) (Bmem_add (Bmem_mul hb hB) hC))
    (Bmem_add (Bmem_add Bmem_zero Bmem_zero) (Bmem_add Bmem_zero Bmem_zero))
  rw [show pf + a * pa + (b * pb + pc) - (0 + 0 + (0 + 0)) = pf + a * pa + (b * pb + pc) by ring] at h1
  exact h1

lemma Bmem_evalB_mk {polyF : List (ℕ × ℕ × B)} {polyA polyB polyC : List B}
    {aB bB yB : B} {a b pf pa pb pc : ℝ}
    (ha : Bmem aB a) (hb : Bmem bB b)
    (hF : Bmem (SepRowPoly.evalBiB polyF aB bB) pf)
    (hA : Bmem (SepRowPoly.evalUniB polyA yB) pa)
    (hB : Bmem (SepRowPoly.evalUniB polyB yB) pb)
    (hC : Bmem (SepRowPoly.evalUniB polyC yB) pc) :
    Bmem (SepRowPoly.evalB ⟨polyF, polyA, polyB, polyC, B.zero, B.zero, B.zero, B.zero⟩ aB bB yB)
      (pf + a * pa + (b * pb + pc)) :=
  Bmem_evalB_polyOnly rfl rfl rfl rfl ha hb hF hA hB hC

lemma Bmem_evalB_full {p : SepRowPoly} {aB bB yB : B} {a b pf pa pb pc wU wB wOB wV : ℝ}
    (ha : Bmem aB a) (hb : Bmem bB b)
    (hF : Bmem (SepRowPoly.evalBiB p.polyF aB bB) pf)
    (hA : Bmem (SepRowPoly.evalUniB p.polyA yB) pa)
    (hB : Bmem (SepRowPoly.evalUniB p.polyB yB) pb)
    (hC : Bmem (SepRowPoly.evalUniB p.polyC yB) pc)
    (hwU : Bmem p.wU wU) (hwB : Bmem p.wB wB) (hwOB : Bmem p.wOB wOB) (hwV : Bmem p.wV wV) :
    Bmem (p.evalB aB bB yB)
      (pf + a * pa + (b * pb + pc) -
        (wU * (Real.sqrt ((1 - b + a) / 2) + Real.sqrt ((1 - b - a) / 2)) / 2 +
         wB * Real.sqrt b +
         (wOB * Real.sqrt (1 - b) +
          wV * (Real.sqrt ((1 + b + a) / 2) + Real.sqrt ((1 + b - a) / 2)) / 2))) := by
  unfold SepRowPoly.evalB
  have hradU : Bmem (bsel (B.exactEq p.wU B.zero) B.zero
      (B.mul p.wU (B.scalePow2 (B.add (B.sqrtNonneg (B.scalePow2 (B.add (B.sub B.one bB) aB) (-1)))
                                      (B.sqrtNonneg (B.scalePow2 (B.sub (B.sub B.one bB) aB) (-1)))) (-1))))
      (wU * (Real.sqrt ((1 - b + a) / 2) + Real.sqrt ((1 - b - a) / 2)) / 2) := by
    cases h : B.exactEq p.wU B.zero
    · rw [bsel_false]
      have hm := Bmem_mul hwU (Bmem_scalePow2_half (Bmem_add
        (Bmem_sqrtNonneg (Bmem_scalePow2_half (Bmem_add (Bmem_sub Bmem_one hb) ha)))
        (Bmem_sqrtNonneg (Bmem_scalePow2_half (Bmem_sub (Bmem_sub Bmem_one hb) ha)))))
      rw [show wU * ((Real.sqrt ((1 - b + a) / 2) + Real.sqrt ((1 - b - a) / 2)) / 2) =
          wU * (Real.sqrt ((1 - b + a) / 2) + Real.sqrt ((1 - b - a) / 2)) / 2 by ring] at hm
      exact hm
    · rw [bsel_true, Bmem_of_exactEq_zero h hwU, zero_mul, zero_div]; exact Bmem_zero
  have hradB : Bmem (bsel (B.exactEq p.wB B.zero) B.zero (B.mul p.wB (B.sqrtNonneg bB)))
      (wB * Real.sqrt b) := by
    cases h : B.exactEq p.wB B.zero
    · rw [bsel_false]; exact Bmem_mul hwB (Bmem_sqrtNonneg hb)
    · rw [bsel_true, Bmem_of_exactEq_zero h hwB, zero_mul]; exact Bmem_zero
  have hradOB : Bmem (bsel (B.exactEq p.wOB B.zero) B.zero (B.mul p.wOB (B.sqrtNonneg (B.sub B.one bB))))
      (wOB * Real.sqrt (1 - b)) := by
    cases h : B.exactEq p.wOB B.zero
    · rw [bsel_false]; exact Bmem_mul hwOB (Bmem_sqrtNonneg (Bmem_sub Bmem_one hb))
    · rw [bsel_true, Bmem_of_exactEq_zero h hwOB, zero_mul]; exact Bmem_zero
  have hradV : Bmem (bsel (B.exactEq p.wV B.zero) B.zero
      (B.mul p.wV (B.scalePow2 (B.add (B.sqrtNonneg (B.scalePow2 (B.add (B.add B.one bB) aB) (-1)))
                                      (B.sqrtNonneg (B.scalePow2 (B.sub (B.add B.one bB) aB) (-1)))) (-1))))
      (wV * (Real.sqrt ((1 + b + a) / 2) + Real.sqrt ((1 + b - a) / 2)) / 2) := by
    cases h : B.exactEq p.wV B.zero
    · rw [bsel_false]
      have hm := Bmem_mul hwV (Bmem_scalePow2_half (Bmem_add
        (Bmem_sqrtNonneg (Bmem_scalePow2_half (Bmem_add (Bmem_add Bmem_one hb) ha)))
        (Bmem_sqrtNonneg (Bmem_scalePow2_half (Bmem_sub (Bmem_add Bmem_one hb) ha)))))
      rw [show wV * ((Real.sqrt ((1 + b + a) / 2) + Real.sqrt ((1 + b - a) / 2)) / 2) =
          wV * (Real.sqrt ((1 + b + a) / 2) + Real.sqrt ((1 + b - a) / 2)) / 2 by ring] at hm
      exact hm
    · rw [bsel_true, Bmem_of_exactEq_zero h hwV, zero_mul, zero_div]; exact Bmem_zero
  exact Bmem_sub (Bmem_add (Bmem_add hF (Bmem_mul ha hA)) (Bmem_add (Bmem_mul hb hB) hC))
    (Bmem_add (Bmem_add hradU hradB) (Bmem_add hradOB hradV))

lemma Bmem_evalB_mk_full {polyF : List (ℕ × ℕ × B)} {polyA polyB polyC : List B}
    {wU wB wOB wV aB bB yB : B} {a b pf pa pb pc rU rB rOB rV : ℝ}
    (ha : Bmem aB a) (hb : Bmem bB b)
    (hF : Bmem (SepRowPoly.evalBiB polyF aB bB) pf)
    (hA : Bmem (SepRowPoly.evalUniB polyA yB) pa)
    (hB : Bmem (SepRowPoly.evalUniB polyB yB) pb)
    (hC : Bmem (SepRowPoly.evalUniB polyC yB) pc)
    (hwU : Bmem wU rU) (hwB : Bmem wB rB) (hwOB : Bmem wOB rOB) (hwV : Bmem wV rV) :
    Bmem (SepRowPoly.evalB ⟨polyF, polyA, polyB, polyC, wU, wB, wOB, wV⟩ aB bB yB)
      (pf + a * pa + (b * pb + pc) -
        (rU * (Real.sqrt ((1 - b + a) / 2) + Real.sqrt ((1 - b - a) / 2)) / 2 +
         rB * Real.sqrt b +
         (rOB * Real.sqrt (1 - b) +
          rV * (Real.sqrt ((1 + b + a) / 2) + Real.sqrt ((1 + b - a) / 2)) / 2))) :=
  Bmem_evalB_full ha hb hF hA hB hC hwU hwB hwOB hwV

lemma dfactOddNat_eq_dfactOdd (j : ℕ) (hj : j ≤ 6) :
    (dfactOddNat j : ℝ) = Rows.dfactOdd j := by
  unfold Rows.dfactOdd
  interval_cases j <;> simp [dfactOddNat, Nat.doubleFactorial]

lemma chooseNat_eq_choose : ∀ n k : ℕ, chooseNat n k = Nat.choose n k
  | n, 0 => by simp [chooseNat]
  | 0, _ + 1 => rfl
  | n + 1, k + 1 => by
    simp only [chooseNat, Nat.choose_succ_succ, chooseNat_eq_choose n k, chooseNat_eq_choose n (k + 1), Nat.add_eq]

/-- Real counterpart of `binomOnePlusB`. -/
def binomOnePlusR (m : ℕ) (negSign : Bool) : List (ℕ × ℕ × ℝ) :=
  let rec go (l : ℕ) : List (ℕ × ℕ × ℝ) :=
    let cNat := chooseNat m l
    let cInt : ℤ := bsel (band negSign (Nat.beq (Nat.mod l 2) 1))
                         (Int.neg (Int.ofNat cNat)) (Int.ofNat cNat)
    let term : ℕ × ℕ × ℝ := (0, l, (cInt : ℝ))
    match l with
    | 0 => [term]
    | l' + 1 => term :: go l'
  go m

lemma Bmem_binomOnePlusB (m : ℕ) (negSign : Bool) {aB bB : B} {a b : ℝ}
    (ha : Bmem aB a) (hb : Bmem bB b) :
    Bmem (SepRowPoly.evalBiB (binomOnePlusB m negSign) aB bB)
      (evalBiReal (binomOnePlusR m negSign) a b) := by
  unfold binomOnePlusB binomOnePlusR
  refine Bmem_evalBiB ?_ ha hb
  suffices ∀ l, List.Forall₂ (fun x y => x.1 = y.1 ∧ x.2.1 = y.2.1 ∧ Bmem x.2.2 y.2.2)
      (binomOnePlusB.go m negSign l) (binomOnePlusR.go m negSign l) from this m
  intro l
  induction l with
  | zero => exact List.Forall₂.cons ⟨rfl, rfl, Bmem_ofInt _⟩ .nil
  | succ l' ih => exact List.Forall₂.cons ⟨rfl, rfl, Bmem_ofInt _⟩ ih

private lemma nat_div_eq (a b : ℕ) : Nat.div a b = a / b := rfl
private lemma nat_mod_eq (a b : ℕ) : Nat.mod a b = a % b := rfl
private lemma nat_sub_eq (a b : ℕ) : Nat.sub a b = a - b := rfl
private lemma nat_mul_eq (a b : ℕ) : Nat.mul a b = a * b := rfl
private lemma nat_pow_eq (a b : ℕ) : Nat.pow a b = a ^ b := rfl
private lemma int_neg_eq (a : ℤ) : Int.neg a = -a := rfl
private lemma int_ofNat_eq (a : ℕ) : Int.ofNat a = (a : ℤ) := rfl
private lemma nat_beq_eq_decide (a b : ℕ) : Nat.beq a b = decide (a = b) := by
  by_cases h : a = b
  · subst h; simp [Nat.beq_refl]
  · simp only [h, decide_false]
    cases hb : Nat.beq a b
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true hb) h

lemma evalBiReal_binomOnePlusR_sub (k : ℕ) (hk : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 6) (a b : ℝ) :
    evalBiReal (binomOnePlusR k true) a b = (1 - b) ^ k := by
  rcases hk with rfl | rfl | rfl | rfl <;>
  · simp only [binomOnePlusR, binomOnePlusR.go, evalBiReal, chooseNat, bsel, band,
      nat_mod_eq, int_neg_eq, int_ofNat_eq, nat_beq_eq_decide]
    norm_num; ring

/-- Real counterpart of `hcUVPolyF`. -/
noncomputable def hcUVPolyFR (k : ℕ) (negB : Bool) : List (ℕ × ℕ × ℝ) :=
  let den := Nat.pow 2 k
  let rec goJ (j : ℕ) : List (ℕ × ℕ × ℝ) :=
    let twoJ := Nat.mul 2 j
    let rem := Nat.sub k twoJ
    let cJ := chooseNat k twoJ
    let rec goL (l : ℕ) : List (ℕ × ℕ × ℝ) :=
      let cNat := Nat.mul cJ (chooseNat rem l)
      let cInt : ℤ := bsel (band negB (Nat.beq (Nat.mod l 2) 1))
                           (Int.neg (Int.ofNat cNat)) (Int.ofNat cNat)
      let term : ℕ × ℕ × ℝ := (twoJ, l, (cInt : ℝ) / (den : ℝ))
      match l with
      | 0 => [term]
      | l' + 1 => term :: goL l'
    let cur := goL rem
    match j with
    | 0 => cur
    | j' + 1 => List.append cur (goJ j')
  goJ (Nat.div k 2)

lemma Bmem_hcUVPolyF (k : ℕ) (negB : Bool) {aB bB : B} {a b : ℝ}
    (ha : Bmem aB a) (hb : Bmem bB b) :
    Bmem (SepRowPoly.evalBiB (hcUVPolyF k negB) aB bB)
      (evalBiReal (hcUVPolyFR k negB) a b) := by
  unfold hcUVPolyF hcUVPolyFR
  refine Bmem_evalBiB ?_ ha hb
  have hgoL : ∀ j l, List.Forall₂ (fun x y => x.1 = y.1 ∧ x.2.1 = y.2.1 ∧ Bmem x.2.2 y.2.2)
      (hcUVPolyF.goJ.goL negB (Nat.pow 2 k) (Nat.mul 2 j) (Nat.sub k (Nat.mul 2 j)) (chooseNat k (Nat.mul 2 j)) l)
      (hcUVPolyFR.goJ.goL negB (Nat.pow 2 k) (Nat.mul 2 j) (Nat.sub k (Nat.mul 2 j)) (chooseNat k (Nat.mul 2 j)) l) := by
    intro j l
    induction l with
    | zero => exact List.Forall₂.cons ⟨rfl, rfl, Bmem_ofRat _ _⟩ .nil
    | succ l' ih => exact List.Forall₂.cons ⟨rfl, rfl, Bmem_ofRat _ _⟩ ih
  suffices ∀ j, List.Forall₂ (fun x y => x.1 = y.1 ∧ x.2.1 = y.2.1 ∧ Bmem x.2.2 y.2.2)
      (hcUVPolyF.goJ k negB (Nat.pow 2 k) j) (hcUVPolyFR.goJ k negB (Nat.pow 2 k) j) from this _
  intro j
  induction j with
  | zero => exact hgoL 0 _
  | succ j' ih => exact forall₂_append (hgoL (j' + 1) _) ih

lemma evalBiReal_hcUVPolyFR_u (k : ℕ) (hk : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 6 ∨ k = 8) (a b : ℝ) :
    evalBiReal (hcUVPolyFR k true) a b = (((1 - b + a) / 2) ^ k + ((1 - b - a) / 2) ^ k) / 2 := by
  rcases hk with rfl | rfl | rfl | rfl | rfl <;>
  · simp only [hcUVPolyFR, hcUVPolyFR.goJ, hcUVPolyFR.goJ.goL, evalBiReal, chooseNat, bsel, band, List.append,
      nat_div_eq, nat_mod_eq, nat_sub_eq, nat_mul_eq, nat_pow_eq, int_neg_eq, int_ofNat_eq, nat_beq_eq_decide]
    norm_num; ring

lemma evalBiReal_hcUVPolyFR_v (k : ℕ) (hk : k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 6) (a b : ℝ) :
    evalBiReal (hcUVPolyFR k false) a b = (((1 + b + a) / 2) ^ k + ((1 + b - a) / 2) ^ k) / 2 := by
  rcases hk with rfl | rfl | rfl | rfl <;>
  · simp only [hcUVPolyFR, hcUVPolyFR.goJ, hcUVPolyFR.goJ.goL, evalBiReal, chooseNat, bsel, band, List.append,
      nat_div_eq, nat_sub_eq, nat_mul_eq, nat_pow_eq, int_neg_eq, int_ofNat_eq]
    norm_num; ring

/-- Real counterpart of `hcFPolyF`. -/
noncomputable def hcFPolyFR (k : ℕ) (r0 : ℝ) : List (ℕ × ℕ × ℝ) :=
  let den := Nat.pow 2 k
  let r02 := r0 ^ 2
  let rec goM (m : ℕ) : List (ℕ × ℕ × ℝ) :=
    let twoM := Nat.mul 2 m
    let cM := chooseNat k twoM
    let rec goL (l : ℕ) : List (ℕ × ℕ × ℝ) :=
      let twoL := Nat.mul 2 l
      let cNat := Nat.mul cM (chooseNat twoM twoL)
      let coeff : ℝ := ((Int.ofNat cNat : ℤ) : ℝ) / (den : ℝ) * r02 ^ l
      let term : ℕ × ℕ × ℝ := (Nat.sub twoM twoL, twoL, coeff)
      match l with
      | 0 => [term]
      | l' + 1 => term :: goL l'
    let cur := goL m
    match m with
    | 0 => cur
    | m' + 1 => List.append cur (goM m')
  goM (Nat.div k 2)

private lemma hcFPolyF_goL_zero (den : ℕ) (r02 : B) (twoM cM : ℕ) :
    hcFPolyF.goM.goL den r02 twoM cM 0 =
      [(Nat.sub twoM (Nat.mul 2 0), Nat.mul 2 0,
        B.mul (B.ofRat (Int.ofNat (Nat.mul cM (chooseNat twoM (Nat.mul 2 0)))) den) (B.powNat r02 0))] := rfl

private lemma hcFPolyF_goL_succ (den : ℕ) (r02 : B) (twoM cM l' : ℕ) :
    hcFPolyF.goM.goL den r02 twoM cM (l' + 1) =
      (Nat.sub twoM (Nat.mul 2 (l' + 1)), Nat.mul 2 (l' + 1),
        B.mul (B.ofRat (Int.ofNat (Nat.mul cM (chooseNat twoM (Nat.mul 2 (l' + 1))))) den) (B.powNat r02 (l' + 1))) ::
      hcFPolyF.goM.goL den r02 twoM cM l' := rfl

private lemma hcFPolyFR_goL_zero (den : ℕ) (r02 : ℝ) (twoM cM : ℕ) :
    hcFPolyFR.goM.goL den r02 twoM cM 0 =
      [(Nat.sub twoM (Nat.mul 2 0), Nat.mul 2 0,
        ((Int.ofNat (Nat.mul cM (chooseNat twoM (Nat.mul 2 0))) : ℤ) : ℝ) / (den : ℝ) * r02 ^ 0)] := rfl

private lemma hcFPolyFR_goL_succ (den : ℕ) (r02 : ℝ) (twoM cM l' : ℕ) :
    hcFPolyFR.goM.goL den r02 twoM cM (l' + 1) =
      (Nat.sub twoM (Nat.mul 2 (l' + 1)), Nat.mul 2 (l' + 1),
        ((Int.ofNat (Nat.mul cM (chooseNat twoM (Nat.mul 2 (l' + 1)))) : ℤ) : ℝ) / (den : ℝ) * r02 ^ (l' + 1)) ::
      hcFPolyFR.goM.goL den r02 twoM cM l' := rfl

private lemma forall₂_cons_triple {i1 i2 j1 j2 : ℕ} {cB : B} {cR : ℝ}
    {tB : List (ℕ × ℕ × B)} {tR : List (ℕ × ℕ × ℝ)}
    (hi : i1 = i2) (hj : j1 = j2) (hc : Bmem cB cR)
    (ht : List.Forall₂ (fun x y => x.1 = y.1 ∧ x.2.1 = y.2.1 ∧ Bmem x.2.2 y.2.2) tB tR) :
    List.Forall₂ (fun x y => x.1 = y.1 ∧ x.2.1 = y.2.1 ∧ Bmem x.2.2 y.2.2)
      ((i1, j1, cB) :: tB) ((i2, j2, cR) :: tR) :=
  .cons ⟨hi, hj, hc⟩ ht

lemma Bmem_hcFPolyF (k : ℕ) {r0B aB bB : B} {r0 a b : ℝ}
    (hr0 : Bmem r0B r0) (ha : Bmem aB a) (hb : Bmem bB b) :
    Bmem (SepRowPoly.evalBiB (hcFPolyF k r0B) aB bB)
      (evalBiReal (hcFPolyFR k r0) a b) := by
  unfold hcFPolyF hcFPolyFR
  refine Bmem_evalBiB ?_ ha hb
  have hr02 := Bmem_sq hr0
  have hgoL : ∀ (twoM cM l : ℕ), List.Forall₂ (fun x y => x.1 = y.1 ∧ x.2.1 = y.2.1 ∧ Bmem x.2.2 y.2.2)
      (hcFPolyF.goM.goL (Nat.pow 2 k) (B.sq r0B) twoM cM l)
      (hcFPolyFR.goM.goL (Nat.pow 2 k) (r0 ^ 2) twoM cM l) := by
    intro twoM cM l
    induction l with
    | zero =>
      rw [hcFPolyF_goL_zero, hcFPolyFR_goL_zero]
      exact forall₂_cons_triple rfl rfl
        (Bmem_mul (Bmem_ofRat (Int.ofNat (Nat.mul cM (chooseNat twoM (Nat.mul 2 0)))) (Nat.pow 2 k))
                  (Bmem_powNat hr02 0)) .nil
    | succ l' ih =>
      rw [hcFPolyF_goL_succ, hcFPolyFR_goL_succ]
      exact forall₂_cons_triple rfl rfl
        (Bmem_mul (Bmem_ofRat (Int.ofNat (Nat.mul cM (chooseNat twoM (Nat.mul 2 (l' + 1))))) (Nat.pow 2 k))
                  (Bmem_powNat hr02 (l' + 1))) ih
  suffices ∀ m, List.Forall₂ (fun x y => x.1 = y.1 ∧ x.2.1 = y.2.1 ∧ Bmem x.2.2 y.2.2)
      (hcFPolyF.goM k (Nat.pow 2 k) (B.sq r0B) m) (hcFPolyFR.goM k (Nat.pow 2 k) (r0 ^ 2) m) from this _
  intro m
  induction m with
  | zero => exact hgoL _ _ 0
  | succ m' ih => exact forall₂_append (hgoL _ _ (m' + 1)) ih

lemma evalBiReal_hcFPolyFR (k : ℕ) (hk : k = 3 ∨ k = 4 ∨ k = 6 ∨ k = 8) (r0 a b : ℝ) :
    evalBiReal (hcFPolyFR k r0) a b =
      let f1 := (1 + a + r0 * b) / 2
      let f2 := (1 + a - r0 * b) / 2
      (f1 ^ k + (1 - f1) ^ k + f2 ^ k + (1 - f2) ^ k) / 4 := by
  rcases hk with rfl | rfl | rfl | rfl <;>
  · simp only [hcFPolyFR, hcFPolyFR.goM, hcFPolyFR.goM.goL, evalBiReal, chooseNat, List.append,
      nat_div_eq, nat_sub_eq, nat_mul_eq, nat_pow_eq, int_ofNat_eq]
    norm_num; ring

/-- Soundness of `secPowB` against `CoreRows.{secSlope, secInt}`. -/
lemma secPowB_sound {bp : BoxParams} {r β v : ℝ} (hbp : bp.Sound r β v) (j : ℕ) :
    Bmem (secPowB bp j).1 (secSlope (ratReal bp.vLo) (ratReal bp.vHi) j) ∧
    Bmem (secPowB bp j).2 (secInt (ratReal bp.vLo) (ratReal bp.vHi) j) := by
  have hord := BoxParams.valid_order hbp.valid
  unfold secPowB secSlope secInt
  cases hq : qEq bp.vLo bp.vHi
  · rw [bsel_false, B.withStrict_eq, B.withStrict_eq]
    have hne : ratReal bp.vLo ≠ ratReal bp.vHi := fun heq => by
      have := (qEq_iff hord.2.2.2.2.2.2.2.2.1 hord.2.2.2.2.2.2.2.2.2).mpr heq
      rw [hq] at this; cases this
    rw [if_neg hne, if_neg hne]
    have hvloJ := Bmem_powNat hbp.vLoB_ok j
    have hs := Bmem_div (Bmem_sub (Bmem_powNat hbp.vHiB_ok j) hvloJ) (Bmem_sub hbp.vHiB_ok hbp.vLoB_ok)
    exact ⟨hs, Bmem_sub hvloJ (Bmem_mul hs hbp.vLoB_ok)⟩
  · rw [bsel_true]
    have heq : ratReal bp.vLo = ratReal bp.vHi :=
      (qEq_iff hord.2.2.2.2.2.2.2.2.1 hord.2.2.2.2.2.2.2.2.2).mp hq
    rw [if_pos heq, if_pos heq]
    have h1j : Bmem (B.ofInt (Int.sub 1 (Int.ofNat j))) (1 - (j : ℝ)) := by
      have h := Bmem_ofInt (Int.sub 1 (Int.ofNat j))
      rw [show ((Int.sub 1 (Int.ofNat j) : ℤ) : ℝ) = 1 - (j : ℝ) by
        change ((1 - (j : ℤ) : ℤ) : ℝ) = 1 - (j : ℝ); push_cast; ring] at h
      exact h
    have hp1 : Bmem (B.powNat bp.vLoB (Nat.sub j 1)) (ratReal bp.vLo ^ (j - 1)) :=
      Bmem_powNat hbp.vLoB_ok (Nat.sub j 1)
    have hm1 := Bmem_mul (Bmem_ofNat_real j) hp1
    have hm2 := Bmem_mul h1j (Bmem_powNat hbp.vLoB_ok j)
    simp only []
    exact ⟨hm1, hm2⟩

/-- Real linear secant slope & intercept through `(B_lo, v_lo)` and `(B_hi, v_hi)`. -/
noncomputable def secLinSlope (B_lo B_hi v_lo v_hi : ℝ) : ℝ :=
  if B_lo = B_hi then 0 else (v_hi - v_lo) / (B_hi - B_lo)

noncomputable def secLinInt (B_lo B_hi v_lo v_hi : ℝ) : ℝ :=
  if B_lo = B_hi then v_lo else v_lo - ((v_hi - v_lo) / (B_hi - B_lo)) * B_lo

lemma secLinB_sound {bp : BoxParams} {r β v : ℝ} (hbp : bp.Sound r β v)
    {vLoB vHiB : B} {v_lo v_hi : ℝ} (hvLo : Bmem vLoB v_lo) (hvHi : Bmem vHiB v_hi) :
    Bmem (secLinB bp vLoB vHiB).1 (secLinSlope (ratReal bp.bLo) (ratReal bp.bHi) v_lo v_hi) ∧
    Bmem (secLinB bp vLoB vHiB).2 (secLinInt (ratReal bp.bLo) (ratReal bp.bHi) v_lo v_hi) := by
  have hord := BoxParams.valid_order hbp.valid
  unfold secLinB secLinSlope secLinInt
  cases hq : qEq bp.bLo bp.bHi
  · rw [bsel_false, B.withStrict_eq]
    have hne : ratReal bp.bLo ≠ ratReal bp.bHi := fun heq => by
      have := (qEq_iff hord.2.2.2.2.2.2.1 hord.2.2.2.2.2.2.2.1).mpr heq
      rw [hq] at this; cases this
    rw [if_neg hne, if_neg hne]
    have hm := Bmem_div (Bmem_sub hvHi hvLo) (Bmem_sub hbp.bHiB_ok hbp.bLoB_ok)
    exact ⟨hm, Bmem_sub hvLo (Bmem_mul hm hbp.bLoB_ok)⟩
  · rw [bsel_true]
    have heq : ratReal bp.bLo = ratReal bp.bHi :=
      (qEq_iff hord.2.2.2.2.2.2.1 hord.2.2.2.2.2.2.2.1).mp hq
    rw [if_pos heq, if_pos heq]
    refine ⟨fun _ => ?_, hvLo⟩
    exact Bin_zero

/-! ### Exact Box Auxiliary Constants (`cap3, d2cap, d4cap, cap5, err3, ea, eb, ebeta, hcExp, rhcExp`) -/

noncomputable def cap3Real (bp : BoxParams) : ℝ := Real.sqrt (3 * ratReal bp.vHi ^ 3)
noncomputable def d2capReal (bp : BoxParams) : ℝ := ratReal bp.vHi * min 1 (Real.sqrt (3 * ratReal bp.bHi))
noncomputable def d4capReal (bp : BoxParams) : ℝ := ratReal bp.vHi ^ 2 * min 3 (Real.sqrt (105 * ratReal bp.bHi))
noncomputable def cap5Real (bp : BoxParams) : ℝ := Real.sqrt (45 * ratReal bp.vHi ^ 5)
noncomputable def err3Real (bp : BoxParams) : ℝ :=
  Real.sqrt (6 * max 0 (1 - ratReal bp.bLo - ratReal bp.vLo) * ratReal bp.vHi ^ 3)

noncomputable def eaReal (bp : BoxParams) : ℝ :=
  let dv := (ratReal bp.vHi - ratReal bp.vLo) / 2
  20 * ratReal bp.bHi ^ 2 * cap3Real bp + dv * (10 * cap3Real bp + (15 / 2 : ℝ) * ratReal bp.vHi ^ 2)

noncomputable def ebReal (bp : BoxParams) : ℝ :=
  let dv := (ratReal bp.vHi - ratReal bp.vLo) / 2
  8 * ratReal bp.bHi ^ 2 * d2capReal bp + 6 * dv * d2capReal bp

noncomputable def ebetaReal (bp : BoxParams) : ℝ :=
  let db := (ratReal bp.bHi - ratReal bp.bLo) / 2
  3 * db * ratReal bp.vHi ^ 2

noncomputable def hcExpReal (bp : BoxParams) (k : ℕ) : ℝ :=
  (k : ℝ) / (1 + ((k : ℝ) - 1) * ratReal bp.r0 ^ 2)

noncomputable def rhcExpReal (bp : BoxParams) : ℝ :=
  1 / (2 - ratReal bp.r0 ^ 2)

lemma Bmem_cap3B {bp : BoxParams} {r β v : ℝ} (hbp : bp.Sound r β v) :
    Bmem (cap3B bp) (cap3Real bp) :=
  Bmem_sqrtNonneg (Bmem_mul Bmem_three (Bmem_powNat hbp.vHiB_ok 3))

lemma Bmem_d2capB {bp : BoxParams} {r β v : ℝ} (hbp : bp.Sound r β v) :
    Bmem (d2capB bp) (d2capReal bp) :=
  Bmem_mul hbp.vHiB_ok (Bmem_min Bmem_one (Bmem_sqrtNonneg (Bmem_mul Bmem_three hbp.bHiB_ok)))

lemma Bmem_d4capB {bp : BoxParams} {r β v : ℝ} (hbp : bp.Sound r β v) :
    Bmem (d4capB bp) (d4capReal bp) := by
  unfold d4capB d4capReal
  have h105 : Bmem (B.ofInt 105) (105 : ℝ) := by
    have h := Bmem_ofInt 105; rw [show ((105 : ℤ) : ℝ) = 105 by norm_num] at h; exact h
  exact Bmem_mul (Bmem_sq hbp.vHiB_ok) (Bmem_min Bmem_three (Bmem_sqrtNonneg (Bmem_mul h105 hbp.bHiB_ok)))

lemma Bmem_cap5B {bp : BoxParams} {r β v : ℝ} (hbp : bp.Sound r β v) :
    Bmem (cap5B bp) (cap5Real bp) := by
  unfold cap5B cap5Real
  have h45 : Bmem (B.ofInt 45) (45 : ℝ) := by
    have h := Bmem_ofInt 45; rw [show ((45 : ℤ) : ℝ) = 45 by norm_num] at h; exact h
  exact Bmem_sqrtNonneg (Bmem_mul h45 (Bmem_powNat hbp.vHiB_ok 5))

lemma Bmem_err3B {bp : BoxParams} {r β v : ℝ} (hbp : bp.Sound r β v) :
    Bmem (err3B bp) (err3Real bp) :=
  Bmem_sqrtNonneg (Bmem_mul (Bmem_mul Bmem_six
    (Bmem_max Bmem_zero (Bmem_sub (Bmem_sub Bmem_one hbp.bLoB_ok) hbp.vLoB_ok)))
    (Bmem_powNat hbp.vHiB_ok 3))

lemma Bmem_eaB {bp : BoxParams} {r β v : ℝ} (hbp : bp.Sound r β v) :
    Bmem (eaB bp) (eaReal bp) := by
  unfold eaB eaReal
  rw [B.withStrict_eq, B.withStrict_eq]
  have h20 : Bmem (B.ofInt 20) (20 : ℝ) := by
    have h := Bmem_ofInt 20; rw [show ((20 : ℤ) : ℝ) = 20 by norm_num] at h; exact h
  have h10 : Bmem (B.ofInt 10) (10 : ℝ) := by
    have h := Bmem_ofInt 10; rw [show ((10 : ℤ) : ℝ) = 10 by norm_num] at h; exact h
  have h152 : Bmem (B.ofRat 15 2) (15 / 2 : ℝ) := by
    have h := Bmem_ofRat 15 2; rw [show ((15 : ℤ) : ℝ) / ((2 : ℕ) : ℝ) = 15 / 2 by norm_num] at h; exact h
  exact Bmem_add (Bmem_mul (Bmem_mul h20 (Bmem_sq hbp.bHiB_ok)) (Bmem_cap3B hbp))
    (Bmem_mul (Bmem_scalePow2_half (Bmem_sub hbp.vHiB_ok hbp.vLoB_ok))
      (Bmem_add (Bmem_mul h10 (Bmem_cap3B hbp)) (Bmem_mul h152 (Bmem_sq hbp.vHiB_ok))))

lemma Bmem_ebB {bp : BoxParams} {r β v : ℝ} (hbp : bp.Sound r β v) :
    Bmem (ebB bp) (ebReal bp) := by
  unfold ebB ebReal
  rw [B.withStrict_eq, B.withStrict_eq]
  have h := Bmem_mul
    (Bmem_add (Bmem_mul Bmem_eight (Bmem_sq hbp.bHiB_ok))
              (Bmem_mul Bmem_six (Bmem_scalePow2_half (Bmem_sub hbp.vHiB_ok hbp.vLoB_ok))))
    (Bmem_d2capB hbp)
  rw [show (8 * ratReal bp.bHi ^ 2 + 6 * ((ratReal bp.vHi - ratReal bp.vLo) / 2)) * d2capReal bp =
      8 * ratReal bp.bHi ^ 2 * d2capReal bp + 6 * ((ratReal bp.vHi - ratReal bp.vLo) / 2) * d2capReal bp by ring] at h
  exact h

lemma Bmem_ebetaB {bp : BoxParams} {r β v : ℝ} (hbp : bp.Sound r β v) :
    Bmem (ebetaB bp) (ebetaReal bp) :=
  Bmem_mul (Bmem_mul Bmem_three (Bmem_scalePow2_half (Bmem_sub hbp.bHiB_ok hbp.bLoB_ok)))
    (Bmem_sq hbp.vHiB_ok)

lemma Bmem_hcExpB {bp : BoxParams} {r β v : ℝ} (hbp : bp.Sound r β v) {k : ℕ} (hk : 1 ≤ k) :
    Bmem (hcExpB bp k) (hcExpReal bp k) := by
  unfold hcExpB hcExpReal
  have hk1 : Bmem (B.ofInt (Int.ofNat (Nat.sub k 1))) ((k : ℝ) - 1) := by
    have h := Bmem_ofNat_real (Nat.sub k 1)
    rw [show ((Nat.sub k 1 : ℕ) : ℝ) = (k : ℝ) - 1 by rw [Nat.sub_eq, Nat.cast_sub hk]; simp] at h
    exact h
  exact Bmem_div (Bmem_ofNat_real k) (Bmem_add Bmem_one (Bmem_mul hk1 (Bmem_sq hbp.r0B_ok)))

lemma Bmem_rhcExpB {bp : BoxParams} {r β v : ℝ} (hbp : bp.Sound r β v) :
    Bmem (rhcExpB bp) (rhcExpReal bp) := by
  unfold rhcExpB rhcExpReal
  have h := Bmem_inv (Bmem_sub Bmem_two (Bmem_sq hbp.r0B_ok))
  rwa [← one_div] at h


end YuQ9.Cert.Base97Sound


