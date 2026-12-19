-- Prove2me | Definitions.hex_32.hex_aa.Def_XQ9H12
-- name    : XQ9H12
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-19T10:25:57.313126+00:00
-- url     : https://prove2.me/theorems/32aab450-e313-5c24-8288-544667a40bb8

import Mathlib
import Definitions.hex_c6.hex_d3.Def_XQ9H11S
import Definitions.hex_30.hex_e0.Def_XQ9E801W
import Definitions.hex_6d.hex_08.Def_XQ9H08Y
import Definitions.hex_5c.hex_0c.Def_XQ9H10W
/-! upstream: YuQ9.Cert.Base97SoundExcl -/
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

/-! ## 0. `Base97Eval`-qualified rational-arithmetic restatements.

The namespace `YuQ9.Cert.Base97Sound` shadows the rational-arithmetic names with
wrapper definitions (`def YuQ9.Cert.Base97Eval.qAdd := YuQ9.Cert.Base97Eval.qAdd`, and likewise for
`YuQ9.Cert.Base97Eval.qMul`, `YuQ9.Cert.Base97Eval.qEq`, ...).  Consequently the `ratReal_qAddW` / `ratReal_qMulW` / `qMul_validW`
lemmas of `XQ9H10W` have a *shim* head, and `rw` cannot match them against a
target that mentions `YuQ9.Cert.Base97Eval.qAdd`: `rw` compares the head
constants up to instances only, so a semireducible wrapper never matches the
wrapped definition.  We restate the three lemmas here with the `Base97Eval`
head; the proofs are `exact`, because the two heads are definitionally equal. -/

lemma qMul_valid_base {x y : RatPair} (hx : qValid x = true) (hy : qValid y = true) :
    qValid (YuQ9.Cert.Base97Eval.qMul x y) = true := by
  exact qMul_validW hx hy

lemma ratReal_qAdd_base {x y : RatPair} (hx : qValid x = true) (hy : qValid y = true) :
    ratRealW (YuQ9.Cert.Base97Eval.qAdd x y) = ratRealW x + ratRealW y := by
  exact ratReal_qAddW hx hy

lemma ratReal_qMul_base {x y : RatPair} :
    ratRealW (YuQ9.Cert.Base97Eval.qMul x y) = ratRealW x * ratRealW y := by
  exact ratReal_qMulW x y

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
  rLoB_ok : Bmem bp.rLoB (ratRealW bp.rLo)
  rHiB_ok : Bmem bp.rHiB (ratRealW bp.rHi)
  r0B_ok  : Bmem bp.r0B  (ratRealW bp.r0)
  bLoB_ok : Bmem bp.bLoB (ratRealW bp.bLo)
  bHiB_ok : Bmem bp.bHiB (ratRealW bp.bHi)
  vLoB_ok : Bmem bp.vLoB (ratRealW bp.vLo)
  vHiB_ok : Bmem bp.vHiB (ratRealW bp.vHi)
  hr_lo   : ratRealW bp.rLo ≤ r
  hr_hi   : r ≤ ratRealW bp.rHi
  hb_lo   : ratRealW bp.bLo ≤ β
  hb_hi   : β ≤ ratRealW bp.bHi
  hv_lo   : ratRealW bp.vLo ≤ v
  hv_hi   : v ≤ ratRealW bp.vHi
  hW1_hi  : bp.allowW1Range = true → β ^ 2 + v ≤ 29 / 32
  hW1_lo  : bp.allowW1Ge25 = true → 2 / 5 ≤ β ^ 2 + v

/-- Constructor for `BoxParams.mkExact` (all 7 `Bmem` enclosures come automatically from `Bmem_qToBW`). -/
lemma _root_.YuQ9.Cert.Base97Eval.BoxParams.mkExact_sound {rLo rHi r0 bLo bHi vLo vHi : RatPair}
    {allowW1Range allowW1Ge25 : Bool} {r β v : ℝ}
    (hvalid : (BoxParams.mkExact rLo rHi r0 bLo bHi vLo vHi allowW1Range allowW1Ge25).valid = true)
    (hr_lo : ratRealW rLo ≤ r) (hr_hi : r ≤ ratRealW rHi)
    (hb_lo : ratRealW bLo ≤ β) (hb_hi : β ≤ ratRealW bHi)
    (hv_lo : ratRealW vLo ≤ v) (hv_hi : v ≤ ratRealW vHi)
    (hW1_hi : allowW1Range = true → β ^ 2 + v ≤ 29 / 32)
    (hW1_lo : allowW1Ge25 = true → 2 / 5 ≤ β ^ 2 + v) :
    (BoxParams.mkExact rLo rHi r0 bLo bHi vLo vHi allowW1Range allowW1Ge25).Sound r β v :=
  ⟨hvalid, Bmem_qToBW _, Bmem_qToBW _, Bmem_qToBW _, Bmem_qToBW _, Bmem_qToBW _, Bmem_qToBW _,
   Bmem_qToBW _, hr_lo, hr_hi, hb_lo, hb_hi, hv_lo, hv_hi, hW1_hi, hW1_lo⟩

/-- Unpack all rational ordering inequalities and `qValid` flags from `bp.valid = true`. -/
lemma _root_.YuQ9.Cert.Base97Eval.BoxParams.valid_order {bp : BoxParams} (hv : bp.valid = true) :
    (0 ≤ ratRealW bp.rLo ∧ ratRealW bp.rLo ≤ ratRealW bp.rHi ∧
     ratRealW bp.rHi ≤ ratRealW bp.r0 ∧ ratRealW bp.r0 ≤ 1) ∧
    (0 ≤ ratRealW bp.bLo ∧ ratRealW bp.bLo ≤ ratRealW bp.bHi ∧ ratRealW bp.bHi ≤ 1) ∧
    (0 ≤ ratRealW bp.vLo ∧ ratRealW bp.vLo ≤ ratRealW bp.vHi ∧ ratRealW bp.vHi ≤ 1) ∧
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
  have s1 := qLe_soundW h1; have s2 := qLe_soundW h2; have s3 := qLe_soundW h3; have s4 := qLe_soundW h4
  have s5 := qLe_soundW h5; have s6 := qLe_soundW h6; have s7 := qLe_soundW h7
  have s8 := qLe_soundW h8; have s9 := qLe_soundW h9; have s10 := qLe_soundW h10
  have hz : ratRealW (0, 1) = 0 := by unfold ratRealW; norm_num
  have ho : ratRealW (1, 1) = 1 := by unfold ratRealW; norm_num
  refine ⟨⟨by linarith [s1.2.2], s2.2.2, s3.2.2, by linarith [s4.2.2]⟩,
    ⟨by linarith [s5.2.2], s6.2.2, by linarith [s7.2.2]⟩,
    ⟨by linarith [s8.2.2], s9.2.2, by linarith [s10.2.2]⟩,
    ⟨s1.2.1, s2.2.1, s3.2.1, s5.2.1, s6.2.1, s8.2.1, s9.2.1⟩⟩

lemma _root_.YuQ9.Cert.Base97Eval.BoxParams.Sound.rIvB_mem {bp : BoxParams} {r β v : ℝ} (h : bp.Sound r β v) :
    Bmem bp.rIvB r :=
  Bmem_hull h.rLoB_ok h.rHiB_ok ⟨le_trans (min_le_left _ _) h.hr_lo, le_trans h.hr_hi (le_max_right _ _)⟩

/-! ## 2. Canonical Tangents, Stein Minorants & All 6 Non-Fourier Box Exclusions -/

noncomputable def tsReal (j : ℕ) : ℝ := ratRealW (tsRat j)

lemma tsReal_eq_TS_val (j : Fin 7) : tsReal j.1 = TS_val j := by
  fin_cases j <;> simp [tsReal, tsRat, ratRealW, TS_val]

lemma tsReal_nonneg (j : ℕ) : 0 ≤ tsReal j := by
  rcases j with _ | _ | _ | _ | _ | _ | _ <;> simp [tsReal, tsRat, ratRealW] <;> norm_num

lemma Bmem_tsB (j : ℕ) : Bmem (tsB j) (tsReal j) := Bmem_qToBW (tsRat j)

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
  if bp.allowW1Ge25 then max (2 / 5 : ℝ) (ratRealW bp.bLo ^ 2 + ratRealW bp.vLo)
  else ratRealW bp.bLo ^ 2 + ratRealW bp.vLo

noncomputable def rowWMinReal (bp : BoxParams) : ℝ :=
  max (2 / 5 : ℝ) (ratRealW bp.bLo ^ 2 + ratRealW bp.vLo)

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
  have hwlo : ratRealW bp.bLo ^ 2 + ratRealW bp.vLo ≤ β ^ 2 + v := by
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
  exact Bmem_gateBW h

lemma khintchineC0B_dom_of_ok {bHi2B wMinB : B} {bHi2 wMin : ℝ}
    (hb : Bmem bHi2B bHi2) (hw : Bmem wMinB wMin)
    (hok : (khintchineC0B bHi2B wMinB).ok = true) : bHi2 < wMin :=
  B.lt_sound ((gateB_ok_iffW.mp hok).1) hb hw

lemma Bmem_khintchineRefCapB {c0B : B} {C0 : ℝ} (hc0 : Bmem c0B C0) :
    Bmem (khintchineRefCapB c0B) (kappa * (C0 / 2 - 1 / 8)) := by
  unfold khintchineRefCapB
  have h18 : Bmem (B.ofRat 1 8) (1 / 8 : ℝ) := by
    have h := Bmem_ofRat 1 8; rw [show ((1 : ℤ) : ℝ) / ((8 : ℕ) : ℝ) = 1 / 8 by norm_num] at h; exact h
  exact Bmem_mul Bmem_kappaBW (Bmem_sub (Bmem_scalePow2_half hc0) h18)

private lemma khintchineRefCapB_eq (c0B : B) :
    khintchineRefCapB c0B = B.mul kappaB (B.sub (B.scalePow2 c0B (-1)) (B.ofRat 1 8)) := rfl

lemma khintchineRefCapB_c0_ok {c0B : B} (hok : (khintchineRefCapB c0B).ok = true) :
    c0B.ok = true := by
  rw [khintchineRefCapB_eq] at hok
  have h1 := ((sub_ok_iff _ _).mp ((mul_ok_iffW _ _).mp hok).2).1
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
      hm ▸ Bmem_min Bmem_one (Bmem_mul Bmem_kappaBW (Bmem_add Bmem_one (Bmem_mul (Bmem_sub (Bmem_scalePow2_half hc0) h18) hd_m)))
    have hi_m : Bmem iB (steinBootI (min 1 (kappa * (1 + (C0 / 2 - 1 / 8) * (bHi2 / wMin)))) (bHi2 / wMin)) :=
      hi ▸ Bmem_steinBootIB hm_m hd_m
    exact Bmem_mul Bmem_kappaBW (Bmem_sub (Bmem_scalePow2_half hc0) (Bmem_div hi_m Bmem_three))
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
    have h1 := ((mul_ok_iffW _ _).mp hok).2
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
    have hreal := (qLt_soundW hlt).2.2
    rw [ratReal_qAdd_base (qMul_valid_base hord.2.2.2.2.2.2.1 hord.2.2.2.2.2.2.1) hord.2.2.2.2.2.2.2.2.1,
        ratReal_qMul_base] at hreal
    have h29 : ratRealW (29, 32) = 29 / 32 := by unfold ratRealW; norm_num
    rw [h29] at hreal
    have hW1 := hbp.hW1_hi hflag
    nlinarith [hord.2.1.1, hbp.hb_lo, hbp.hv_lo, S.β_nonneg]
  · obtain ⟨hflag, hlt⟩ := band_eq_true_iff.mp hlo
    have hreal := (qLt_soundW hlt).2.2
    rw [ratReal_qAdd_base (qMul_valid_base hord.2.2.2.2.2.2.2.1 hord.2.2.2.2.2.2.2.1) hord.2.2.2.2.2.2.2.2.2,
        ratReal_qMul_base] at hreal
    have h25 : ratRealW (2, 5) = 2 / 5 := by unfold ratRealW; norm_num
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
  have hreal := (qLt_soundW (band_eq_true_iff.mp hexcl).2).2.2
  rw [ratReal_qAdd_base (qMul_valid_base hord.2.2.2.2.2.2.1 hord.2.2.2.2.2.2.1) hord.2.2.2.2.2.2.2.2.1,
      ratReal_qMul_base] at hreal
  have h25 : ratRealW (2, 5) = 2 / 5 := by unfold ratRealW; norm_num
  rw [h25] at hreal
  nlinarith [hord.2.1.1, hbp.hb_lo, hbp.hv_lo, S.β_nonneg]

/-- Exclusion (2) `source_parseval` soundness against `Rows.excl_source_parsevalRW`. -/
theorem exclSourceParsevalOK_sound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : SectionLaw ι) {bp : BoxParams} {r : ℝ}
    (hbp : bp.Sound r S.β S.v) (hexcl : exclSourceParsevalOK bp = true) : False := by
  unfold exclSourceParsevalOK at hexcl
  have hord := BoxParams.valid_order hbp.valid
  have hreal := (qLt_soundW (band_eq_true_iff.mp hexcl).2).2.2
  rw [ratReal_qAdd_base hord.2.2.2.2.2.2.1 hord.2.2.2.2.2.2.2.2.1] at hreal
  have h1 : ratRealW (1, 1) = 1 := by unfold ratRealW; norm_num
  rw [h1] at hreal
  exact Rows.excl_source_parsevalRW S hbp.hb_lo hbp.hv_lo hreal

/-- Exclusion (3) `island_khintchine` soundness against `Rows.excl_island_khintchineRW`. -/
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
  have hdom : ratRealW bp.bHi ^ 2 < ratRealW bp.bLo ^ 2 + ratRealW bp.vLo :=
    B.lt_sound hdom_b hbHi2 hwLo
  have hs_mem := Bmem_sqrt hwLo
  have hden_mem := Bmem_sqrt (Bmem_mul hwLo (Bmem_sub hwLo hbHi2))
  have hden_pos : 0 < Real.sqrt ((ratRealW bp.bLo ^ 2 + ratRealW bp.vLo) *
      (ratRealW bp.bLo ^ 2 + ratRealW bp.vLo - ratRealW bp.bHi ^ 2)) :=
    B.pos_sound hden_b hden_mem
  have hgap : kappa * (1 + ratRealW bp.bHi ^ 2 /
      Real.sqrt ((ratRealW bp.bLo ^ 2 + ratRealW bp.vLo) *
        (ratRealW bp.bLo ^ 2 + ratRealW bp.vLo - ratRealW bp.bHi ^ 2))) <
      Real.sqrt (ratRealW bp.bLo ^ 2 + ratRealW bp.vLo) :=
    B.lt_sound hgap_b (Bmem_mul Bmem_kappaBW (Bmem_add Bmem_one (Bmem_div hbHi2 hden_mem))) hs_mem
  exact Rows.excl_island_khintchineRW S hord.2.1.1 hbp.hb_lo hbp.hb_hi hbp.hv_lo hdom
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
  have ha_mem := Bmem_sub (Bmem_mul h32 hs) Bmem_kappaBW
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

/-- Exclusion (4) `refined` soundness against `Rows.excl_refinedRW`. -/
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
  have hdom : ratRealW bp.bHi ^ 2 < boxWMinReal bp := B.lt_sound hdom_b hbHi2 hwMin
  have hc0 := Bmem_khintchineC0B hbHi2 hwMin
  have hcap := Bmem_khintchineRefCapB hc0
  obtain ⟨s, hs0, ha0, hgap⟩ := exclTangentTSOK_sound (Bmem_sq hbp.bLoB_ok) hbHi2 hbp.vLoB_ok hcap hrest
  exact Rows.excl_refinedRW S hord.2.1.1 hbp.hb_lo hbp.hb_hi hbp.hv_lo (boxWMinReal_le hbp) hdom le_rfl hs0 ha0 hgap

/-- Exclusion (5) `stein97` soundness against `Rows.excl_stein97RW`. -/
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
  have hdom : ratRealW bp.bHi ^ 2 < boxWMinReal bp := B.lt_sound hdom_b hbHi2 hwMin
  have hc0 := Bmem_khintchineC0B hbHi2 hwMin
  have hcap := Bmem_khintchineSteinCapB hbHi2 hwMin hc0
  obtain ⟨s, hs0, ha0, hgap⟩ := exclTangentTSOK_sound (Bmem_sq hbp.bLoB_ok) hbHi2 hbp.vLoB_ok hcap hrest
  exact Rows.excl_stein97RW S hord.2.1.1 hbp.hb_lo hbp.hb_hi hbp.hv_lo (boxWMinReal_le hbp) hdom le_rfl hs0 ha0 hgap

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
    · rw [bsel_true, Bmem_of_exactEq_zeroW h hwU, zero_mul, zero_div]; exact Bmem_zero
  have hradB : Bmem (bsel (B.exactEq p.wB B.zero) B.zero (B.mul p.wB (B.sqrtNonneg bB)))
      (wB * Real.sqrt b) := by
    cases h : B.exactEq p.wB B.zero
    · rw [bsel_false]; exact Bmem_mul hwB (Bmem_sqrtNonneg hb)
    · rw [bsel_true, Bmem_of_exactEq_zeroW h hwB, zero_mul]; exact Bmem_zero
  have hradOB : Bmem (bsel (B.exactEq p.wOB B.zero) B.zero (B.mul p.wOB (B.sqrtNonneg (B.sub B.one bB))))
      (wOB * Real.sqrt (1 - b)) := by
    cases h : B.exactEq p.wOB B.zero
    · rw [bsel_false]; exact Bmem_mul hwOB (Bmem_sqrtNonneg (Bmem_sub Bmem_one hb))
    · rw [bsel_true, Bmem_of_exactEq_zeroW h hwOB, zero_mul]; exact Bmem_zero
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
    · rw [bsel_true, Bmem_of_exactEq_zeroW h hwV, zero_mul, zero_div]; exact Bmem_zero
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
    Bmem (secPowB bp j).1 (secSlope (ratRealW bp.vLo) (ratRealW bp.vHi) j) ∧
    Bmem (secPowB bp j).2 (secInt (ratRealW bp.vLo) (ratRealW bp.vHi) j) := by
  have hord := BoxParams.valid_order hbp.valid
  unfold secPowB secSlope secInt
  cases hq : qEq bp.vLo bp.vHi
  · rw [bsel_false, B.withStrict_eq, B.withStrict_eq]
    have hne : ratRealW bp.vLo ≠ ratRealW bp.vHi := fun heq => by
      have := (qEq_iffW hord.2.2.2.2.2.2.2.2.1 hord.2.2.2.2.2.2.2.2.2).mpr heq
      rw [hq] at this; cases this
    rw [if_neg hne, if_neg hne]
    have hvloJ := Bmem_powNat hbp.vLoB_ok j
    have hs := Bmem_div (Bmem_sub (Bmem_powNat hbp.vHiB_ok j) hvloJ) (Bmem_sub hbp.vHiB_ok hbp.vLoB_ok)
    exact ⟨hs, Bmem_sub hvloJ (Bmem_mul hs hbp.vLoB_ok)⟩
  · rw [bsel_true]
    have heq : ratRealW bp.vLo = ratRealW bp.vHi :=
      (qEq_iffW hord.2.2.2.2.2.2.2.2.1 hord.2.2.2.2.2.2.2.2.2).mp hq
    rw [if_pos heq, if_pos heq]
    have h1j : Bmem (B.ofInt (Int.sub 1 (Int.ofNat j))) (1 - (j : ℝ)) := by
      have h := Bmem_ofInt (Int.sub 1 (Int.ofNat j))
      rw [show ((Int.sub 1 (Int.ofNat j) : ℤ) : ℝ) = 1 - (j : ℝ) by
        change ((1 - (j : ℤ) : ℤ) : ℝ) = 1 - (j : ℝ); push_cast; ring] at h
      exact h
    have hp1 : Bmem (B.powNat bp.vLoB (Nat.sub j 1)) (ratRealW bp.vLo ^ (j - 1)) :=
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
    Bmem (secLinB bp vLoB vHiB).1 (secLinSlope (ratRealW bp.bLo) (ratRealW bp.bHi) v_lo v_hi) ∧
    Bmem (secLinB bp vLoB vHiB).2 (secLinInt (ratRealW bp.bLo) (ratRealW bp.bHi) v_lo v_hi) := by
  have hord := BoxParams.valid_order hbp.valid
  unfold secLinB secLinSlope secLinInt
  cases hq : qEq bp.bLo bp.bHi
  · rw [bsel_false, B.withStrict_eq]
    have hne : ratRealW bp.bLo ≠ ratRealW bp.bHi := fun heq => by
      have := (qEq_iffW hord.2.2.2.2.2.2.1 hord.2.2.2.2.2.2.2.1).mpr heq
      rw [hq] at this; cases this
    rw [if_neg hne, if_neg hne]
    have hm := Bmem_div (Bmem_sub hvHi hvLo) (Bmem_sub hbp.bHiB_ok hbp.bLoB_ok)
    exact ⟨hm, Bmem_sub hvLo (Bmem_mul hm hbp.bLoB_ok)⟩
  · rw [bsel_true]
    have heq : ratRealW bp.bLo = ratRealW bp.bHi :=
      (qEq_iffW hord.2.2.2.2.2.2.1 hord.2.2.2.2.2.2.2.1).mp hq
    rw [if_pos heq, if_pos heq]
    refine ⟨fun _ => ?_, hvLo⟩
    exact Bin_zero

/-! ### Exact Box Auxiliary Constants (`cap3, d2cap, d4cap, cap5, err3, ea, eb, ebeta, hcExp, rhcExp`) -/

noncomputable def cap3Real (bp : BoxParams) : ℝ := Real.sqrt (3 * ratRealW bp.vHi ^ 3)
noncomputable def d2capReal (bp : BoxParams) : ℝ := ratRealW bp.vHi * min 1 (Real.sqrt (3 * ratRealW bp.bHi))
noncomputable def d4capReal (bp : BoxParams) : ℝ := ratRealW bp.vHi ^ 2 * min 3 (Real.sqrt (105 * ratRealW bp.bHi))
noncomputable def cap5Real (bp : BoxParams) : ℝ := Real.sqrt (45 * ratRealW bp.vHi ^ 5)
noncomputable def err3Real (bp : BoxParams) : ℝ :=
  Real.sqrt (6 * max 0 (1 - ratRealW bp.bLo - ratRealW bp.vLo) * ratRealW bp.vHi ^ 3)

noncomputable def eaReal (bp : BoxParams) : ℝ :=
  let dv := (ratRealW bp.vHi - ratRealW bp.vLo) / 2
  20 * ratRealW bp.bHi ^ 2 * cap3Real bp + dv * (10 * cap3Real bp + (15 / 2 : ℝ) * ratRealW bp.vHi ^ 2)

noncomputable def ebReal (bp : BoxParams) : ℝ :=
  let dv := (ratRealW bp.vHi - ratRealW bp.vLo) / 2
  8 * ratRealW bp.bHi ^ 2 * d2capReal bp + 6 * dv * d2capReal bp

noncomputable def ebetaReal (bp : BoxParams) : ℝ :=
  let db := (ratRealW bp.bHi - ratRealW bp.bLo) / 2
  3 * db * ratRealW bp.vHi ^ 2

noncomputable def hcExpReal (bp : BoxParams) (k : ℕ) : ℝ :=
  (k : ℝ) / (1 + ((k : ℝ) - 1) * ratRealW bp.r0 ^ 2)

noncomputable def rhcExpReal (bp : BoxParams) : ℝ :=
  1 / (2 - ratRealW bp.r0 ^ 2)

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
  rw [show (8 * ratRealW bp.bHi ^ 2 + 6 * ((ratRealW bp.vHi - ratRealW bp.vLo) / 2)) * d2capReal bp =
      8 * ratRealW bp.bHi ^ 2 * d2capReal bp + 6 * ((ratRealW bp.vHi - ratRealW bp.vLo) / 2) * d2capReal bp by ring] at h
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
/-! upstream: YuQ9.Cert.FourierSoundFiber -/
/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/
/-
Copyright (c) 2026 YuQ9 Formalization. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.

Soundness of the Mode 4 (`w1d_tilt = 4`) minority-fiber `S₄`-Lagrange checker
in `YuQ9.Cert.FourierEval`:
- `checkS4FiberDeltaExcl_sound`
- `checkXtildeVPanelExcl_sound`
- `checkXtildeVExclLoop_sound`
- `checkS4FiberDeltaLinUb_sound`
- `checkXtildeVLinLoop_sound`
-/

set_option autoImplicit false

namespace YuQ9.Cert.FourierSound

open scoped BigOperators
open MeasureTheory Set Filter
open YuHalf.Cert YuQ9.Cert.FourierEval YuQ9.Fourier QStab

private lemma bsel_tf {α : Type} {c : Bool} {a b : α} (h : c = true) : bsel c a b = a := by
  rw [h]; rfl

private lemma bsel_ff {α : Type} {c : Bool} {a b : α} (h : c = false) : bsel c a b = b := by
  rw [h]; rfl

private lemma B_up_ok_f {x : B} (h : x.upperBall.ok = true) : x.ok = true := by
  rw [(B.upperBall_spec x).1] at h; exact h

private lemma B_lo_ok_f {x : B} (h : x.lowerBall.ok = true) : x.ok = true := by
  rw [(B.lowerBall_spec x).1] at h; exact h

private lemma B_up_ge_f {x : B} {v : ℝ} (h : Bmem x v) (hok : x.upperBall.ok = true) :
    v ≤ x.upperBall.ubOf := by
  rw [(B.upperBall_spec x).2.2]
  exact ((Bin_iff_Icc x v).mp (h (B_up_ok_f hok))).2

private lemma B_lo_le_f {x : B} {v : ℝ} (h : Bmem x v) (hok : x.lowerBall.ok = true) :
    x.lowerBall.lbOf ≤ v := by
  rw [(B.lowerBall_spec x).2.1]
  exact ((Bin_iff_Icc x v).mp (h (B_lo_ok_f hok))).1

private lemma bsel_ok_eq (c : Bool) (x y : B) (k : Bool) (hx : x.ok = k) (hy : y.ok = k) :
    (bsel c x y).ok = k := by cases c <;> simp [bsel, hx, hy]

private lemma B_add_ok_of {a b : B} (ha : a.ok = true) (hb : b.ok = true) :
    (B.add a b).ok = true := by
  have heq : (B.add a b).ok = band a.ok b.ok := rfl
  rw [heq, ha, hb]; rfl

private lemma B_sub_ok_of {a b : B} (ha : a.ok = true) (hb : b.ok = true) :
    (B.sub a b).ok = true := by
  have heq : (B.sub a b).ok = band a.ok b.ok := rfl
  rw [heq, ha, hb]; rfl

private lemma B_min_ok_of {a b : B} (ha : a.ok = true) (hb : b.ok = true) :
    (B.min a b).ok = true := by
  have heq : (B.min a b).ok = band a.ok b.ok := rfl
  rw [heq, ha, hb]; rfl

private lemma B_scalePow2_ok_of {a : B} (ha : a.ok = true) :
    (B.scalePow2 a 1).ok = true := ha

private lemma combineAsymPair_eMax_eq {wLoB d0B d1B dsB cP mP cM mM eMax : B}
    (hok : (combineAsymPair wLoB d0B d1B dsB cP mP cM mM eMax).ok = true) :
    (combineAsymPair wLoB d0B d1B dsB cP mP cM mM eMax).eMax = eMax := by
  unfold combineAsymPair at hok ⊢
  cases hc : band (band (B.le d0B dsB) (B.le dsB d1B))
      (band (band (B.pos mP) (B.pos mM))
        (band (fPow52ConvexOk cP (B.add wLoB d0B)) (fPow52ConvexOk cM (B.sub wLoB d1B))))
  · rw [bsel_ff hc] at hok; cases hok
  · rw [bsel_tf hc]

private lemma combineAsymPair_excluded_eq {wLoB d0B d1B dsB cP mP cM mM eMax : B} :
    (combineAsymPair wLoB d0B d1B dsB cP mP cM mM eMax).excluded = false := by
  unfold combineAsymPair
  cases hc : band (band (B.le d0B dsB) (B.le dsB d1B))
      (band (band (B.pos mP) (B.pos mM))
        (band (fPow52ConvexOk cP (B.add wLoB d0B)) (fPow52ConvexOk cM (B.sub wLoB d1B))))
  · rw [bsel_ff hc]
  · rw [bsel_tf hc]

private lemma checkS4SideExcl_amax_ok {bLoB vMinB amaxB : B} {spec : S4ModelSpec}
    (h : checkS4SideExcl bLoB vMinB amaxB spec = true) : amaxB.ok = true := by
  unfold checkS4SideExcl at h
  cases hc : band (band (B.pos vMinB) (B.pos amaxB)) (B.nonneg bLoB)
  · rw [bsel_ff hc] at h; cases h
  · exact (B_pos_ok (band_eq_true_iff.mp (band_eq_true_iff.mp hc).1).2).1

private lemma evalS4SideSecant_amax_ok {bLoB bHiB vMinB vMaxB amaxB : B} {spec : S4ModelSpec}
    {s0Q s1Q : QPair} {useCapS1 : Bool}
    (h : (evalS4SideSecant bLoB bHiB vMinB vMaxB amaxB spec s0Q s1Q useCapS1).ok = true) :
    amaxB.ok = true := by
  unfold evalS4SideSecant at h
  cases hc : band (band (B.pos vMinB) (B.le vMinB vMaxB))
      (band (band (B.pos amaxB) (B.nonneg bLoB)) (B.le bLoB bHiB))
  · rw [bsel_ff hc] at h; cases h
  · exact (B_pos_ok (band_eq_true_iff.mp (band_eq_true_iff.mp (band_eq_true_iff.mp hc).2).1).1).1

private lemma B_mul_ok_of {a b : B} (ha : a.ok = true) (hb : b.ok = true) :
    (B.mul a b).ok = true := by
  have hmk : ∀ (m r : ℕ) (k : Bool), (B.mk m r k).ok = k := fun _ _ _ => rfl
  have hf : ∀ (lo hi : ℕ) (k : Bool), (B.fromNonnegBounds lo hi k).ok = k := fun _ _ _ => rfl
  have h1 : ∀ k, (B.mulR a b k).ok = k := fun k => by unfold B.mulR; exact hmk _ _ k
  have h2 : ∀ k, (B.mulNonnegR a b k).ok = k := fun k => by
    unfold B.mulNonnegR; exact bsel_ok_eq _ _ _ k (hmk _ _ k) (hf _ _ k)
  unfold B.mul
  rw [bsel_ok_eq _ _ _ (band a.ok b.ok) (h2 _) (h1 _), ha, hb]; rfl

private lemma B_sq_ok_of {a : B} (ha : a.ok = true) :
    (B.sq a).ok = true := by
  have hmk : ∀ (m r : ℕ) (k : Bool), (B.mk m r k).ok = k := fun _ _ _ => rfl
  have hf : ∀ (lo hi : ℕ) (k : Bool), (B.fromNonnegBounds lo hi k).ok = k := fun _ _ _ => rfl
  have hsq : ∀ (x : B) (k : Bool), (B.sqR x k).ok = k := fun x k => by
    unfold B.sqR; exact bsel_ok_eq _ _ _ k (hmk _ _ k) (hf _ _ k)
  unfold B.sq; rw [hsq a a.ok]; exact ha

/-- Oriented minority-fiber pair `(aP, aM)` swapping `fibCoeffPos ↔ fibCoeffNeg` when `S.Delta < 0`
so the majority fiber `aP` always has `L²`-weight `S.v + S.W1d + |S.Delta|`. -/
private structure OrientedFiber {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : FourierSection ι) where
  aP    : ι → ℝ
  aM    : ι → ℝ
  vP    : ℝ
  vM    : ℝ
  hvP   : vP = S.v + S.W1d + |S.Delta|
  hvM   : vM = S.v + S.W1d - |S.Delta|
  hsqP  : ∑ j : ι, aP j ^ 2 = vP
  hsqM  : ∑ j : ι, aM j ^ 2 = vM
  hvP_le : vP ≤ 1 - S.β ^ 2
  hvM_le : vM ≤ 1 - S.β ^ 2
  hsum4 : pow_sum aP 4 + pow_sum aM 4 = pow_sum S.fibCoeffPos 4 + pow_sum S.fibCoeffNeg 4
  hcapP : ∀ j : ι, |aP j| ≤ min (min (2 * S.β) (S.β + Real.sqrt S.W1d)) (1 - S.β)
  hcapM : ∀ j : ι, |aM j| ≤ min (min (2 * S.β) (S.β + Real.sqrt S.W1d)) (1 - S.β)
  hnpP  : ∀ μ Δ τ : ℝ, 0 < τ → 0 < ∑ j : ι, aP j ^ 2 →
    Real.sqrt (∑ j : ι, aP j ^ 2) ≤ (1 - S.β) * μ +
      E (fun z => Phi2pt μ Δ τ (radSum aP z / Real.sqrt (∑ j : ι, aP j ^ 2)))
  hnpM  : ∀ μ Δ τ : ℝ, 0 < τ → 0 < ∑ j : ι, aM j ^ 2 →
    Real.sqrt (∑ j : ι, aM j ^ 2) ≤ (1 - S.β) * μ +
      E (fun z => Phi2pt μ Δ τ (radSum aM z / Real.sqrt (∑ j : ι, aM j ^ 2)))

private lemma fibCoeff_caps {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : FourierSection ι) (j : ι) :
    |S.fibCoeffPos j| ≤ min (min (2 * S.β) (S.β + Real.sqrt S.W1d)) (1 - S.β) ∧
    |S.fibCoeffNeg j| ≤ min (min (2 * S.β) (S.β + Real.sqrt S.W1d)) (1 - S.β) := by
  have ha_le : S.a j ≤ S.β := S.a_le_β j
  have hdh_le_a : |S.dh j| ≤ S.a j := S.hfib_mono j
  have hdh_le_rt : |S.dh j| ≤ Real.sqrt S.W1d := by
    have hsq : S.dh j ^ 2 ≤ S.W1d :=
      Finset.single_le_sum (f := fun i => S.dh i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    calc |S.dh j| = Real.sqrt (S.dh j ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt S.W1d := Real.sqrt_le_sqrt hsq
  have ha_abs : |S.a j| = S.a j := abs_of_nonneg (S.a_nonneg j)
  refine ⟨le_min (le_min ?_ ?_) (S.fibCoeffPos_le_one_sub_β j),
          le_min (le_min ?_ ?_) (S.fibCoeffNeg_le_one_sub_β j)⟩
  · unfold FourierSection.fibCoeffPos
    calc |S.a j + S.dh j| ≤ |S.a j| + |S.dh j| := abs_add_le _ _
      _ ≤ S.β + S.β := by linarith
      _ = 2 * S.β := by ring
  · unfold FourierSection.fibCoeffPos
    calc |S.a j + S.dh j| ≤ |S.a j| + |S.dh j| := abs_add_le _ _
      _ ≤ S.β + Real.sqrt S.W1d := by linarith
  · unfold FourierSection.fibCoeffNeg
    calc |S.a j - S.dh j| ≤ |S.a j| + |S.dh j| := abs_sub _ _
      _ ≤ S.β + S.β := by linarith
      _ = 2 * S.β := by ring
  · unfold FourierSection.fibCoeffNeg
    calc |S.a j - S.dh j| ≤ |S.a j| + |S.dh j| := abs_sub _ _
      _ ≤ S.β + Real.sqrt S.W1d := by linarith

private noncomputable def orientFiber {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : FourierSection ι) : OrientedFiber S :=
  if hD : 0 ≤ S.Delta then
    { aP := S.fibCoeffPos
      aM := S.fibCoeffNeg
      vP := S.vPos
      vM := S.vNeg
      hvP := by unfold FourierSection.vPos; rw [abs_of_nonneg hD]
      hvM := by unfold FourierSection.vNeg; rw [abs_of_nonneg hD]
      hsqP := S.sum_fibCoeffPos_sq
      hsqM := S.sum_fibCoeffNeg_sq
      hvP_le := by have := S.wPos_le_one; unfold FourierSection.wPos FourierSection.vPos at *; linarith
      hvM_le := by have := S.wNeg_le_one; unfold FourierSection.wNeg FourierSection.vNeg at *; linarith
      hsum4 := rfl
      hcapP := fun j => (fibCoeff_caps S j).1
      hcapM := fun j => (fibCoeff_caps S j).2
      hnpP := fun μ Δ τ _ hv => by
        have hsq : ∑ j : ι, S.fibCoeffPos j ^ 2 = S.vPos := S.sum_fibCoeffPos_sq
        rw [hsq] at hv ⊢
        exact minority_fiber_factor2_cancel_pos S hv
      hnpM := fun μ Δ τ _ hv => by
        have hsq : ∑ j : ι, S.fibCoeffNeg j ^ 2 = S.vNeg := S.sum_fibCoeffNeg_sq
        rw [hsq] at hv ⊢
        exact minority_fiber_factor2_cancel_neg S hv }
  else
    let hDn : S.Delta < 0 := lt_of_not_ge hD
    { aP := S.fibCoeffNeg
      aM := S.fibCoeffPos
      vP := S.vNeg
      vM := S.vPos
      hvP := by unfold FourierSection.vNeg; rw [abs_of_neg hDn]; ring
      hvM := by unfold FourierSection.vPos; rw [abs_of_neg hDn]; ring
      hsqP := S.sum_fibCoeffNeg_sq
      hsqM := S.sum_fibCoeffPos_sq
      hvP_le := by have := S.wNeg_le_one; unfold FourierSection.wNeg FourierSection.vNeg at *; linarith
      hvM_le := by have := S.wPos_le_one; unfold FourierSection.wPos FourierSection.vPos at *; linarith
      hsum4 := add_comm _ _
      hcapP := fun j => (fibCoeff_caps S j).2
      hcapM := fun j => (fibCoeff_caps S j).1
      hnpP := fun μ Δ τ _ hv => by
        have hsq : ∑ j : ι, S.fibCoeffNeg j ^ 2 = S.vNeg := S.sum_fibCoeffNeg_sq
        rw [hsq] at hv ⊢
        exact minority_fiber_factor2_cancel_neg S hv
      hnpM := fun μ Δ τ _ hv => by
        have hsq : ∑ j : ι, S.fibCoeffPos j ^ 2 = S.vPos := S.sum_fibCoeffPos_sq
        rw [hsq] at hv ⊢
        exact minority_fiber_factor2_cancel_pos S hv }

private lemma s4_fib_shift_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : FourierSection ι) {bHi xb : ℝ} (hBhi : S.β ≤ bHi) (hW1_xb : S.W1d ≤ xb) :
    pow_sum S.fibCoeffPos 4 + pow_sum S.fibCoeffNeg 4 ≤
      2 * S.S4c + (12 * bHi ^ 2 + 2 * min (bHi ^ 2) xb) * S.W1d := by
  rw [S.S4_fib_sum]
  have ha_le : ∀ j : ι, S.a j ^ 2 ≤ bHi ^ 2 := fun j =>
    pow_le_pow_left₀ (S.a_nonneg j) ((S.a_le_β j).trans hBhi) 2
  have hdh_le_a : ∀ j : ι, S.dh j ^ 2 ≤ bHi ^ 2 := fun j => by
    rw [← sq_abs (S.dh j)]
    exact pow_le_pow_left₀ (abs_nonneg _) ((S.hfib_mono j).trans ((S.a_le_β j).trans hBhi)) 2
  have hdh_le_W1 : ∀ j : ι, S.dh j ^ 2 ≤ S.W1d := fun j =>
    Finset.single_le_sum (f := fun i => S.dh i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  have hcross : ∑ j : ι, S.a j ^ 2 * S.dh j ^ 2 ≤ bHi ^ 2 * S.W1d := by
    unfold FourierSection.W1d pow_sum
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (ha_le j) (sq_nonneg _)
  have hdh4 : ∑ j : ι, S.dh j ^ 4 ≤ min (bHi ^ 2) xb * S.W1d := by
    unfold FourierSection.W1d pow_sum
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have hmin : S.dh j ^ 2 ≤ min (bHi ^ 2) xb := le_min (hdh_le_a j) ((hdh_le_W1 j).trans hW1_xb)
    calc S.dh j ^ 4 = S.dh j ^ 2 * S.dh j ^ 2 := by ring
      _ ≤ min (bHi ^ 2) xb * S.dh j ^ 2 := mul_le_mul_of_nonneg_right hmin (sq_nonneg _)
  linarith

private lemma BUb_s4CothB {bHiB xbB : B} {bHi xb : ℝ}
    (hb : Bmem bHiB bHi) (hxb : Bmem xbB xb) :
    BUb (s4CothB bHiB xbB) (12 * bHi ^ 2 + 2 * min (bHi ^ 2) xb) := by
  unfold s4CothB
  exact BUb_upperBall (BUb_of_Bmem
    (Bmem_add (Bmem_mul (Bmem_natCast 12) (Bmem_sq hb))
      (Bmem_double (Bmem_min (Bmem_sq hb) hxb))))

private lemma fib_amax_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : FourierSection ι) (F : OrientedFiber S)
    {bLo bHi xb : ℝ} (hBlo : bLo ≤ S.β) (hBhi : S.β ≤ bHi) (hW1_xb : S.W1d ≤ xb)
    {amaxB : B} (haUb : min (min (2 * bHi) (bHi + Real.sqrt xb)) (1 - bLo) ≤ amaxB.ubOf) :
    (∀ j : ι, |F.aP j| ≤ amaxB.ubOf) ∧ (∀ j : ι, |F.aM j| ≤ amaxB.ubOf) := by
  have hmono : min (min (2 * S.β) (S.β + Real.sqrt S.W1d)) (1 - S.β) ≤
      min (min (2 * bHi) (bHi + Real.sqrt xb)) (1 - bLo) :=
    min_le_min (min_le_min (by linarith)
      (add_le_add hBhi (Real.sqrt_le_sqrt hW1_xb))) (by linarith)
  exact ⟨fun j => (F.hcapP j).trans (hmono.trans haUb),
         fun j => (F.hcapM j).trans (hmono.trans haUb)⟩

private lemma posPartB_mul_le {aB dB : B} {a d : ℝ}
    (ha : Bmem aB a) (hd : Bmem dB d) (_hd_nn : 0 ≤ d) :
    ∀ x : ℝ, 0 ≤ x → x ≤ d → BUb (B.mul (posPartB aB) dB) (a * x) := by
  intro x hx0 hxd hok
  have ⟨hp_ok, _⟩ := B_mul_ok_parts hok
  have hp_mem : Bmem (posPartB aB) (max a 0) := Bmem_posPartB ha
  have h1 : a * x ≤ max a 0 * d := by
    calc a * x ≤ max a 0 * x := mul_le_mul_of_nonneg_right (le_max_left a 0) hx0
      _ ≤ max a 0 * d := mul_le_mul_of_nonneg_left hxd (le_max_right a 0)
  exact h1.trans ((Bin_iff_Icc _ _).mp (Bmem_mul hp_mem hd hok)).2

private lemma pow_sum_four_nonneg {ι : Type*} [Fintype ι] (a : ι → ℝ) :
    0 ≤ pow_sum a 4 :=
  Finset.sum_nonneg fun _ _ => by positivity

/-- Soundness of ONE `S4FiberDeltaWitness` for **exclusion** (`checkS4FiberDeltaExcl`). -/
theorem checkS4FiberDeltaExcl_sound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : FourierSection ι) {bLoB bHiB vLoB vCapB amaxB cOthB s4BaseB xaB xbB : B}
    {bLo bHi vLo xa xb : ℝ} {d0Q d1Q : QPair} {wit : S4FiberDeltaWitness}
    (hbLoM : Bmem bLoB bLo) (hbHiM : Bmem bHiB bHi) (hvLoM : Bmem vLoB vLo)
    (hvCapM : Bmem vCapB (1 - bLo ^ 2))
    (hxaM : Bmem xaB xa) (hxbM : Bmem xbB xb)
    (hbLo_nn : 0 ≤ bLo) (hBlo : bLo ≤ S.β) (hBhi : S.β ≤ bHi) (hVlo : vLo ≤ S.v)
    (hxa_nn : 0 ≤ xa)
    (hx_lo : xa ≤ S.W1d + (S.v - vLo)) (hx_hi : S.W1d + (S.v - vLo) ≤ xb)
    (hd0_le : ratReal d0Q ≤ |S.Delta|) (hd1_ge : |S.Delta| ≤ ratReal d1Q)
    (hamax_le : BUb amaxB (min (min (2 * bHi) (bHi + Real.sqrt xb)) (1 - bLo)))
    (hcOth_ge : 12 * bHi ^ 2 + 2 * min (bHi ^ 2) xb ≤ cOthB.ubOf)
    (hs4Base_ge : 2 * bHi ^ 2 * vLo ≤ s4BaseB.ubOf)
    (hchk : checkS4FiberDeltaExcl bLoB bHiB vLoB vCapB amaxB cOthB s4BaseB xaB xbB d0Q d1Q wit = true) :
    False := by
  unfold checkS4FiberDeltaExcl at hchk
  set ordOk := band (qNonneg d0Q) (YuQ9.Cert.FourierEval.qLe d0Q d1Q)
  cases hord : ordOk
  · rw [bsel_ff hord] at hchk; cases hchk
  · rw [bsel_tf hord] at hchk
    obtain ⟨hd0_nn_b, hd_le_b⟩ := band_eq_true_iff.mp hord
    have hd0_nn : 0 ≤ ratReal d0Q := (qNonneg_sound hd0_nn_b).2
    have hF := orientFiber S
    set x := S.W1d + (S.v - vLo)
    have hx_nn : 0 ≤ x := hxa_nn.trans hx_lo
    have hxb_nn : 0 ≤ xb := hx_nn.trans hx_hi
    have hW1_xb : S.W1d ≤ xb := by linarith
    have hcaps : amaxB.ok = true → (∀ j, |hF.aP j| ≤ amaxB.ubOf) ∧ (∀ j, |hF.aM j| ≤ amaxB.ubOf) :=
      fun ha_ok => fib_amax_le S hF hBlo hBhi hW1_xb (hamax_le ha_ok)
    have hxV := xV_shift_absorption S hBhi hVlo hx_hi
    dsimp only at hxV
    have hsum4_ub : pow_sum hF.aP 4 + pow_sum hF.aM 4 ≤ s4BaseB.ubOf + cOthB.ubOf * x := by
      rw [hF.hsum4]
      have h1 := hxV.2.2
      have hmul : (12 * bHi ^ 2 + 2 * min (bHi ^ 2) xb) * x ≤ cOthB.ubOf * x :=
        mul_le_mul_of_nonneg_right hcOth_ge hx_nn
      linarith
    have hcOth_nn : 0 ≤ cOthB.ubOf :=
      le_trans (by
        have : 0 ≤ min (bHi ^ 2) xb := le_min (sq_nonneg _) hxb_nn
        nlinarith [sq_nonneg bHi]) hcOth_ge
    have hvP_eq : hF.vP = vLo + x + |S.Delta| := by rw [hF.hvP]; dsimp only [x]; ring
    have hvM_eq : hF.vM = vLo + x - |S.Delta| := by rw [hF.hvM]; dsimp only [x]; ring
    have hvP_cap : hF.vP ≤ 1 - bLo ^ 2 :=
      hF.hvP_le.trans (by nlinarith [pow_le_pow_left₀ hbLo_nn hBlo 2])
    have hvM_cap : hF.vM ≤ 1 - bLo ^ 2 :=
      hF.hvM_le.trans (by nlinarith [pow_le_pow_left₀ hbLo_nn hBlo 2])
    set d0B := qToB d0Q; set d1B := qToB d1Q
    set vMidLo := B.add vLoB xaB
    set vpMin := B.add vMidLo d0B
    set vmMin := B.sub vMidLo d1B
    set vpMax := B.min (B.add (B.add vLoB xbB) d1B) vCapB
    set vmMax := B.min (B.sub (B.add vLoB xbB) d0B) vCapB
    have hd0M : Bmem d0B (ratReal d0Q) := Bmem_qToB d0Q
    have hd1M : Bmem d1B (ratReal d1Q) := Bmem_qToB d1Q
    have hvMidM : Bmem vMidLo (vLo + xa) := Bmem_add hvLoM hxaM
    have hvpMinM : Bmem vpMin (vLo + xa + ratReal d0Q) := Bmem_add hvMidM hd0M
    have hvmMinM : Bmem vmMin (vLo + xa - ratReal d1Q) := Bmem_sub hvMidM hd1M
    have hvpMin_le : vLo + xa + ratReal d0Q ≤ hF.vP := by linarith [hvP_eq]
    have hvmMin_le : vLo + xa - ratReal d1Q ≤ hF.vM := by linarith [hvM_eq]
    have hvpMaxM : Bmem vpMax (min (vLo + xb + ratReal d1Q) (1 - bLo ^ 2)) :=
      Bmem_min (Bmem_add (Bmem_add hvLoM hxbM) hd1M) hvCapM
    have hvmMaxM : Bmem vmMax (min (vLo + xb - ratReal d0Q) (1 - bLo ^ 2)) :=
      Bmem_min (Bmem_sub (Bmem_add hvLoM hxbM) hd0M) hvCapM
    have hvp_le_max : hF.vP ≤ min (vLo + xb + ratReal d1Q) (1 - bLo ^ 2) :=
      le_min (by linarith [hvP_eq]) hvP_cap
    have hvm_le_max : hF.vM ≤ min (vLo + xb - ratReal d0Q) (1 - bLo ^ 2) :=
      le_min (by linarith [hvM_eq]) hvM_cap
    have hlt_cap : B.lt vCapB vpMin = true → False := fun hlt => by
      have := B.lt_sound hlt hvCapM hvpMinM; linarith
    cases wit with
    | overCap => exact hlt_cap hchk
    | exclPos spec =>
      dsimp only at hchk
      cases ho : B.lt vCapB vpMin
      · rw [bsel_ff ho] at hchk
        exact checkS4SideExcl_soundY hF.aP (BLb_mono hBlo (BLb_of_Bmem hbLoM))
          (by rw [hF.hsqP]; exact BLb_mono hvpMin_le (BLb_of_Bmem hvpMinM))
          (hcaps (checkS4SideExcl_amax_ok hchk)).1 hF.hnpP hchk
      · exact hlt_cap ho
    | exclNeg spec =>
      dsimp only at hchk
      cases ho : B.lt vCapB vpMin
      · rw [bsel_ff ho] at hchk
        exact checkS4SideExcl_soundY hF.aM (BLb_mono hBlo (BLb_of_Bmem hbLoM))
          (by rw [hF.hsqM]; exact BLb_mono hvmMin_le (BLb_of_Bmem hvmMinM))
          (hcaps (checkS4SideExcl_amax_ok (band_eq_true_iff.mp hchk).2)).2 hF.hnpM
          (band_eq_true_iff.mp hchk).2
      · exact hlt_cap ho
    | pair pSpec nSpec s0p s1p s0m s1m dsQ pCap mCap useFlat =>
      dsimp only at hchk
      cases ho : B.lt vCapB vpMin
      · rw [bsel_ff ho] at hchk
        set op := evalS4SideSecant bLoB bHiB vpMin vpMax amaxB pSpec s0p s1p pCap
        set om := evalS4SideSecant bLoB bHiB vmMin vmMax amaxB nSpec s0m s1m mCap
        have hP := fun (hp : op.ok = true) =>
          evalS4SideSecant_soundY (spec := pSpec) (s0Q := s0p) (s1Q := s1p) (useCapS1 := pCap)
            hF.aP (BLb_of_Bmem hbLoM) hBlo (BUb_mono hBhi (BUb_of_Bmem hbHiM))
            (by rw [hF.hsqP]; exact BLb_mono hvpMin_le (BLb_of_Bmem hvpMinM))
            (by rw [hF.hsqP]; exact BUb_mono hvp_le_max (BUb_of_Bmem hvpMaxM))
            (hcaps (evalS4SideSecant_amax_ok hp)).1 hF.hnpP hp
        have hM := fun (hm : om.ok = true) =>
          evalS4SideSecant_soundY (spec := nSpec) (s0Q := s0m) (s1Q := s1m) (useCapS1 := mCap)
            hF.aM (BLb_of_Bmem hbLoM) hBlo (BUb_mono hBhi (BUb_of_Bmem hbHiM))
            (by rw [hF.hsqM]; exact BLb_mono hvmMin_le (BLb_of_Bmem hvmMinM))
            (by rw [hF.hsqM]; exact BUb_mono hvm_le_max (BUb_of_Bmem hvmMaxM))
            (hcaps (evalS4SideSecant_amax_ok hm)).2 hF.hnpM hm
        cases hep : band op.ok op.excluded
        · rw [bsel_ff hep] at hchk
          cases hem : band om.ok om.excluded
          · rw [bsel_ff hem] at hchk
            cases hok2 : band op.ok om.ok
            · rw [bsel_ff hok2] at hchk; cases hchk
            · rw [bsel_tf hok2] at hchk
              obtain ⟨hpo, hmo⟩ := band_eq_true_iff.mp hok2
              have hpe : op.excluded = false := by
                cases h : op.excluded
                · rfl
                · rw [hpo, h] at hep; cases hep
              have hme : om.excluded = false := by
                cases h : om.excluded
                · rfl
                · rw [hmo, h] at hem; cases hem
              have hP' := hP hpo
              change if op.excluded = true then False else _ at hP'
              rw [hpe, if_neg (by decide)] at hP'
              have hM' := hM hmo
              change if om.excluded = true then False else _ at hM'
              rw [hme, if_neg (by decide)] at hM'
              dsimp only at hP' hM'
              rw [hF.hsqP] at hP'; rw [hF.hsqM] at hM'
              cases hfl : useFlat
              · rw [bsel_ff hfl] at hchk
                refine checkFtildeExclPair_soundS hxaM hxbM hx_lo hx_hi hx_nn hchk ?_
                  (fun _ hex => absurd (combineAsymPair_excluded_eq.symm.trans hex) Bool.false_ne_true)
                intro hpair_ok _ _ _
                have hcb := combineAsymPair_soundY hvMidM hd0M hd1M (Bmem_qToB dsQ)
                  (Bmem_ubOf op.k0Ub) (Bmem_ubOf op.cSecUb)
                  (Bmem_ubOf om.k0Ub) (Bmem_ubOf om.cSecUb)
                  (w := vLo + x) (Δ := |S.Delta|) (by linarith) hd0_le hd1_ge hpair_ok
                have hdiff : vLo + x - (vLo + xa) = x - xa := by ring
                rw [hdiff, ← hvP_eq, ← hvM_eq] at hcb
                have he_eq := combineAsymPair_eMax_eq hpair_ok
                rw [he_eq, B.zero_exact.2.2]
                have hsubP := hP'.2.2.2.2.2.2.2.1
                have hsubM := hM'.2.2.2.2.2.2.2.1
                linarith [hcb.2.2.2, hsum4_ub]
              · rw [bsel_tf hfl] at hchk
                have hlt := B.lt_sound hchk
                  (Bmem_add (Bmem_ubOf s4BaseB) (Bmem_mul (Bmem_ubOf cOthB) hxbM))
                  (Bmem_add (Bmem_mul (Bmem_sq (Bmem_lbOf vpMin)) (Bmem_lbOf op.s0Lb))
                            (Bmem_mul (Bmem_sq (Bmem_lbOf vmMin)) (Bmem_lbOf om.s0Lb)))
                have hcx : cOthB.ubOf * x ≤ cOthB.ubOf * xb :=
                  mul_le_mul_of_nonneg_left hx_hi hcOth_nn
                linarith [hP'.2.2.2.2.2.1, hM'.2.2.2.2.2.1]
          · obtain ⟨hmo, hme⟩ := band_eq_true_iff.mp hem
            have hM' := hM hmo
            change if om.excluded = true then False else _ at hM'
            rw [hme, if_pos rfl] at hM'; exact hM'
        · obtain ⟨hpo, hpe⟩ := band_eq_true_iff.mp hep
          have hP' := hP hpo
          change if op.excluded = true then False else _ at hP'
          rw [hpe, if_pos rfl] at hP'; exact hP'
      · exact hlt_cap ho
    | posOnly pSpec s0p s1p pCap useFlat =>
      dsimp only at hchk
      cases ho : B.lt vCapB vpMin
      · rw [bsel_ff ho] at hchk
        set op := evalS4SideSecant bLoB bHiB vpMin vpMax amaxB pSpec s0p s1p pCap
        cases hpo : op.ok
        · rw [bsel_ff hpo] at hchk; cases hchk
        · rw [bsel_tf hpo] at hchk
          have hP := evalS4SideSecant_soundY (spec := pSpec) (s0Q := s0p) (s1Q := s1p) (useCapS1 := pCap)
            hF.aP (BLb_of_Bmem hbLoM) hBlo (BUb_mono hBhi (BUb_of_Bmem hbHiM))
            (by rw [hF.hsqP]; exact BLb_mono hvpMin_le (BLb_of_Bmem hvpMinM))
            (by rw [hF.hsqP]; exact BUb_mono hvp_le_max (BUb_of_Bmem hvpMaxM))
            (hcaps (evalS4SideSecant_amax_ok hpo)).1 hF.hnpP hpo
          change if op.excluded = true then False else _ at hP
          cases hpe : op.excluded
          · rw [bsel_ff hpe] at hchk
            rw [hpe, if_neg (by decide)] at hP
            dsimp only at hP
            rw [hF.hsqP] at hP
            have hm_nn : 0 ≤ pow_sum hF.aM 4 := pow_sum_four_nonneg _
            cases hfl : useFlat
            · rw [bsel_ff hfl] at hchk
              refine checkFtildeExclPair_soundS hxaM hxbM hx_lo hx_hi hx_nn hchk ?_
                (fun _ hex => by cases hex)
              intro hokp _ _ _
              have hs1 := evalSingleSideAt_soundY hP.2.2.2.2.1 hvpMinM
                (Bmem_ubOf op.k0Ub) (Bmem_ubOf op.cSecUb) hvpMin_le
                (pow_sum_four_nonneg hF.aP) hP.2.2.2.2.2.2.2.1 hokp
              have hfp_nn := evalSingleSideAt_slope_nonnegY hokp
              have hdiff : x - xa ≤ hF.vP - (vLo + xa + ratReal d0Q) := by linarith [hvP_eq]
              have hmul : (evalSingleSideAt vpMin op.k0Ub op.cSecUb).2.1.lbOf * (x - xa) ≤
                  (evalSingleSideAt vpMin op.k0Ub op.cSecUb).2.1.lbOf *
                    (hF.vP - (vLo + xa + ratReal d0Q)) :=
                mul_le_mul_of_nonneg_left hdiff hfp_nn
              have he0 : B.zero.ubOf = 0 := B.zero_exact.2.2
              dsimp only at hs1 ⊢
              rw [he0]
              linarith [hs1.2.2, hsum4_ub]
            · rw [bsel_tf hfl] at hchk
              have hlt := B.lt_sound hchk
                (Bmem_add (Bmem_ubOf s4BaseB) (Bmem_mul (Bmem_ubOf cOthB) hxbM))
                (Bmem_mul (Bmem_sq (Bmem_lbOf vpMin)) (Bmem_lbOf op.s0Lb))
              have hcx : cOthB.ubOf * x ≤ cOthB.ubOf * xb :=
                mul_le_mul_of_nonneg_left hx_hi hcOth_nn
              linarith [hP.2.2.2.2.2.1]
          · rw [hpe, if_pos rfl] at hP; exact hP
      · exact hlt_cap ho

private lemma checkS4FiberDeltaCoverExcl_sound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : FourierSection ι) {bLoB bHiB vLoB vCapB amaxB cOthB s4BaseB xaB xbB dMaxB : B}
    {bLo bHi vLo xa xb : ℝ}
    (hbLoM : Bmem bLoB bLo) (hbHiM : Bmem bHiB bHi) (hvLoM : Bmem vLoB vLo)
    (hvCapM : Bmem vCapB (1 - bLo ^ 2)) (hxaM : Bmem xaB xa) (hxbM : Bmem xbB xb)
    (hbLo_nn : 0 ≤ bLo) (hBlo : bLo ≤ S.β) (hBhi : S.β ≤ bHi) (hVlo : vLo ≤ S.v)
    (hxa_nn : 0 ≤ xa)
    (hx_lo : xa ≤ S.W1d + (S.v - vLo)) (hx_hi : S.W1d + (S.v - vLo) ≤ xb)
    (hamax_le : BUb amaxB (min (min (2 * bHi) (bHi + Real.sqrt xb)) (1 - bLo)))
    (hcOth_ge : 12 * bHi ^ 2 + 2 * min (bHi ^ 2) xb ≤ cOthB.ubOf)
    (hs4Base_ge : 2 * bHi ^ 2 * vLo ≤ s4BaseB.ubOf)
    (hdMax : BUb dMaxB |S.Delta|) :
    ∀ (l : List S4FiberDeltaPanel) (dPrevQ : QPair),
      ratReal dPrevQ ≤ |S.Delta| → (l ≠ [] ∨ ratReal dPrevQ < |S.Delta|) →
      checkS4FiberDeltaCoverExcl bLoB bHiB vLoB vCapB amaxB cOthB s4BaseB xaB xbB dMaxB
        dPrevQ l = true → False := by
  intro l
  induction l with
  | nil =>
    intro dPrevQ _ hne hc
    unfold checkS4FiberDeltaCoverExcl at hc
    rcases hne with hn | hlt
    · exact hn rfl
    · have := B_le_ub_lb hc hdMax (BLb_of_Bmem (Bmem_qToB dPrevQ)); linarith
  | cons p rest ih =>
    intro dPrevQ hdPrev _ hc
    unfold checkS4FiberDeltaCoverExcl at hc
    obtain ⟨h1, h2⟩ := band_eq_true_iff.mp hc
    rcases le_or_gt |S.Delta| (ratReal p.dHi) with hle | hgt
    · exact checkS4FiberDeltaExcl_sound S hbLoM hbHiM hvLoM hvCapM hxaM hxbM
        hbLo_nn hBlo hBhi hVlo hxa_nn hx_lo hx_hi hdPrev hle hamax_le hcOth_ge hs4Base_ge h1
    · exact ih p.dHi hgt.le (Or.inr hgt) h2

/-- Soundness of ONE `x̃_V`-panel **exclusion** (`checkXtildeVPanelExcl`). -/
theorem checkXtildeVPanelExcl_sound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : FourierSection ι) {bLoQ bHiQ vLoQ vHiQ xaQ xbQ : QPair}
    (hbLo_ok : qOk bLoQ = true) (hbHi_ok : qOk bHiQ = true)
    (hvLo_ok : qOk vLoQ = true) (_hvHi_ok : qOk vHiQ = true)
    (hbLo_nn : 0 ≤ ratReal bLoQ) (hvLo_nn : 0 ≤ ratReal vLoQ)
    (hBlo : ratReal bLoQ ≤ S.β) (hBhi : S.β ≤ ratReal bHiQ)
    (hVlo : ratReal vLoQ ≤ S.v) (hVhi : S.v ≤ ratReal vHiQ)
    (hx_lo : ratReal xaQ ≤ S.W1d + (S.v - ratReal vLoQ))
    (hx_hi : S.W1d + (S.v - ratReal vLoQ) ≤ ratReal xbQ)
    {dPanels : List S4FiberDeltaPanel}
    (hchk : checkXtildeVPanelExcl bLoQ bHiQ vLoQ vHiQ xaQ xbQ dPanels = true) :
    False := by
  unfold checkXtildeVPanelExcl at hchk
  cases hord : band (qNonneg xaQ) (YuQ9.Cert.FourierEval.qLe xaQ xbQ)
  · rw [bsel_ff hord] at hchk; cases hchk
  · rw [bsel_tf hord] at hchk
    obtain ⟨hxa_nn_b, hle_b⟩ := band_eq_true_iff.mp hord
    have hxa_nn : 0 ≤ ratReal xaQ := (qNonneg_sound hxa_nn_b).2
    have hxb_ok : qOk xbQ = true := (qLe_sound hle_b).2.1
    have hxb_nn : 0 ≤ ratReal xbQ := hxa_nn.trans (qLe_sound hle_b).2.2
    have hvLoM : Bmem (qToB vLoQ) (ratReal vLoQ) := Bmem_qToB vLoQ
    have hbLoM : Bmem (qToB bLoQ) (ratReal bLoQ) := Bmem_qToB bLoQ
    have hbHiM : Bmem (qToB bHiQ) (ratReal bHiQ) := Bmem_qToB bHiQ
    have hxaM : Bmem (qToB xaQ) (ratReal xaQ) := Bmem_qToB xaQ
    have hxbM : Bmem (qToB xbQ) (ratReal xbQ) := Bmem_qToB xbQ
    have hvCapM : Bmem (B.sub B.one (B.sq (qToB bLoQ))) (1 - ratReal bLoQ ^ 2) :=
      Bmem_sub Bmem_one (Bmem_sq hbLoM)
    have hbudget := S.abs_Delta_le_budget
    have hcap_le : ratReal vLoQ + ratReal xaQ + |S.Delta| ≤ 1 - ratReal bLoQ ^ 2 := by
      have hsq : ratReal bLoQ ^ 2 ≤ S.β ^ 2 := pow_le_pow_left₀ hbLo_nn hBlo 2
      linarith
    cases hov : B.lt (B.sub B.one (B.sq (qToB bLoQ))) (B.add (qToB vLoQ) (qToB xaQ))
    · rw [bsel_ff hov] at hchk
      set dMaxB := bestUb (B.scalePow2 (B.sqrtNonneg (B.mul (qToB vHiQ) (qToB xbQ))) 1)
        (B.sub (B.sub B.one (B.sq (qToB bLoQ))) (B.add (qToB vLoQ) (qToB xaQ)))
      have hW1_le : S.W1d ≤ ratReal xbQ := by linarith
      have hdMax : BUb dMaxB |S.Delta| := by
        have h1 : |S.Delta| ≤ 2 * Real.sqrt (ratReal vHiQ * ratReal xbQ) :=
          S.abs_Delta_le_two_sqrt.trans (mul_le_mul_of_nonneg_left
            (Real.sqrt_le_sqrt (mul_le_mul hVhi hW1_le (w1d_nonnegS S)
              (hvLo_nn.trans (hVlo.trans hVhi)))) zero_le_two)
        have h2 : |S.Delta| ≤ (1 - ratReal bLoQ ^ 2) - (ratReal vLoQ + ratReal xaQ) := by linarith
        exact BUb_bestUb
          (BUb_mono h1 (BUb_of_Bmem (Bmem_double (Bmem_sqrtNNS
            (Bmem_mul (Bmem_qToB vHiQ) hxbM)))))
          (BUb_mono h2 (BUb_of_Bmem (Bmem_sub hvCapM (Bmem_add hvLoM hxaM))))
      cases hneg : B.negPred dMaxB
      · rw [bsel_ff hneg] at hchk
        have hbl_ok' : (qToB bLoQ).ok = true := (qToB_ok_iff bLoQ).mpr hbLo_ok
        have hbh_ok' : (qToB bHiQ).ok = true := (qToB_ok_iff bHiQ).mpr hbHi_ok
        have hvl_ok' : (qToB vLoQ).ok = true := (qToB_ok_iff vLoQ).mpr hvLo_ok
        have hxb_ok' : (qToB xbQ).ok = true := (qToB_ok_iff xbQ).mpr hxb_ok
        have hcOth_ok : (s4CothB (qToB bHiQ) (qToB xbQ)).ok = true := by
          unfold s4CothB; rw [(B.upperBall_spec _).1]
          exact B_add_ok_of (B_mul_ok_of rfl (B_sq_ok_of hbh_ok'))
            (B_scalePow2_ok_of (B_min_ok_of (B_sq_ok_of hbh_ok') hxb_ok'))
        have hs4B_ok : (B.scalePow2 (B.mul (B.sq (qToB bHiQ)) (qToB vLoQ)) 1).upperBall.ok = true := by
          rw [(B.upperBall_spec _).1]
          exact B_scalePow2_ok_of (B_mul_ok_of (B_sq_ok_of hbh_ok') hvl_ok')
        have hcOth_ge := BUb_s4CothB hbHiM hxbM hcOth_ok
        have hs4B_ge : 2 * ratReal bHiQ ^ 2 * ratReal vLoQ ≤
            (B.scalePow2 (B.mul (B.sq (qToB bHiQ)) (qToB vLoQ)) 1).upperBall.ubOf := by
          have hm := Bmem_double (Bmem_mul (Bmem_sq hbHiM) hvLoM)
          rw [show 2 * (ratReal bHiQ ^ 2 * ratReal vLoQ) = 2 * ratReal bHiQ ^ 2 * ratReal vLoQ by ring] at hm
          exact B_up_ge_f hm hs4B_ok
        have hamax_le : BUb (B.min (B.min (B.scalePow2 (qToB bHiQ) 1)
            (B.add (qToB bHiQ) (B.sqrtNonneg (qToB xbQ)))) (B.sub B.one (qToB bLoQ))).upperBall
            (min (min (2 * ratReal bHiQ) (ratReal bHiQ + Real.sqrt (ratReal xbQ))) (1 - ratReal bLoQ)) :=
          BUb_upperBall (BUb_of_Bmem (Bmem_min (Bmem_min (Bmem_double hbHiM)
            (Bmem_add hbHiM (Bmem_sqrtNNS hxbM))) (Bmem_sub Bmem_one hbLoM)))
        cases hdp : dPanels with
        | nil => rw [hdp] at hchk; cases hchk
        | cons dp restD =>
          rw [hdp] at hchk
          exact checkS4FiberDeltaCoverExcl_sound S hbLoM hbHiM hvLoM hvCapM hxaM hxbM
            hbLo_nn hBlo hBhi hVlo hxa_nn hx_lo hx_hi hamax_le hcOth_ge hs4B_ge hdMax
            (dp :: restD) qZero (by rw [ratReal_zero]; exact abs_nonneg _)
            (Or.inl (List.cons_ne_nil _ _)) hchk
      · have hlt := B_negPred_ok hneg
        linarith [hdMax hlt.1, abs_nonneg S.Delta]
    · have := B.lt_sound hov hvCapM (Bmem_add hvLoM hxaM); linarith [abs_nonneg S.Delta]

/-- Soundness of the `x̃_V`-exclusion loop (`checkXtildeVExclLoop`). -/
theorem checkXtildeVExclLoop_sound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : FourierSection ι) {bLoQ bHiQ vLoQ vHiQ : QPair}
    (hbLo_ok : qOk bLoQ = true) (hbHi_ok : qOk bHiQ = true)
    (hvLo_ok : qOk vLoQ = true) (hvHi_ok : qOk vHiQ = true)
    (hbLo_nn : 0 ≤ ratReal bLoQ) (hvLo_nn : 0 ≤ ratReal vLoQ)
    (hBlo : ratReal bLoQ ≤ S.β) (hBhi : S.β ≤ ratReal bHiQ)
    (hVlo : ratReal vLoQ ≤ S.v) (hVhi : S.v ≤ ratReal vHiQ)
    {xEndQ : QPair} (hx_end : S.W1d + (S.v - ratReal vLoQ) ≤ ratReal xEndQ) :
    ∀ (panels : List XtildeVExclPanel) (xPrevQ : QPair),
      ratReal xPrevQ ≤ S.W1d + (S.v - ratReal vLoQ) →
      (panels ≠ [] ∨ ratReal xPrevQ < S.W1d + (S.v - ratReal vLoQ)) →
      checkXtildeVExclLoop bLoQ bHiQ vLoQ vHiQ xPrevQ xEndQ panels = true → False := by
  intro panels
  induction panels with
  | nil =>
    intro xPrevQ _ hne hc
    unfold checkXtildeVExclLoop at hc
    rcases hne with hn | hlt
    · exact hn rfl
    · have := (qLe_sound hc).2.2; linarith
  | cons p rest ih =>
    intro xPrevQ hlo _ hc
    unfold checkXtildeVExclLoop at hc
    obtain ⟨h1, h2⟩ := band_eq_true_iff.mp hc
    obtain ⟨_, hpan⟩ := band_eq_true_iff.mp h1
    rcases le_or_gt (S.W1d + (S.v - ratReal vLoQ)) (ratReal p.xHi) with hle | hgt
    · exact checkXtildeVPanelExcl_sound S hbLo_ok hbHi_ok hvLo_ok hvHi_ok
        hbLo_nn hvLo_nn hBlo hBhi hVlo hVhi hlo hle hpan
    · exact ih p.xHi hgt.le (Or.inr hgt) h2

/-- Soundness of ONE `S4FiberDeltaWitness` for the **coupled affine bound** (`checkS4FiberDeltaLinUb`). -/
theorem checkS4FiberDeltaLinUb_sound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : FourierSection ι) {bLoB bHiB vLoB vCapB amaxB cOthB xaB xbB d0BaseB gBLocB uLimB : B}
    {xaQ xbQ dvMaxQ mQ gVLocQ d0Q d1Q : QPair}
    {bLo bHi vLo d0Base gBLoc uLim : ℝ}
    (hbLoM : Bmem bLoB bLo) (hbHiM : Bmem bHiB bHi) (hvLoM : Bmem vLoB vLo)
    (hvCapM : Bmem vCapB (1 - bLo ^ 2))
    (hxaM : Bmem xaB (ratReal xaQ)) (hxbM : Bmem xbB (ratReal xbQ))
    (hxa_ok : qOk xaQ = true) (hxb_ok : qOk xbQ = true) (hdv_ok : qOk dvMaxQ = true)
    (hxa_nn : 0 ≤ ratReal xaQ)
    (hbLo_nn : 0 ≤ bLo) (hBlo : bLo ≤ S.β) (hBhi : S.β ≤ bHi)
    (hVlo : vLo ≤ S.v) (hdv_hi : S.v - vLo ≤ ratReal dvMaxQ)
    (hx_lo : ratReal xaQ ≤ S.W1d + (S.v - vLo))
    (hx_hi : S.W1d + (S.v - vLo) ≤ ratReal xbQ)
    (hd0_le : ratReal d0Q ≤ |S.Delta|) (hd1_ge : |S.Delta| ≤ ratReal d1Q)
    (hamax_le : BUb amaxB (min (min (2 * bHi) (bHi + Real.sqrt (ratReal xbQ))) (1 - bLo)))
    (hcOth_ge : 12 * bHi ^ 2 + 2 * min (bHi ^ 2) (ratReal xbQ) ≤ cOthB.ubOf)
    (hd0B : BLb d0BaseB d0Base) (hd0_le_S4 : d0Base ≤ 2 * S.S4c)
    (hgBL : Bmem gBLocB gBLoc) (huLim : BLb uLimB uLim)
    (wit : S4FiberDeltaWitness)
    (hchk : checkS4FiberDeltaLinUb bLoB bHiB vLoB vCapB amaxB cOthB xaB xbB d0BaseB gBLocB uLimB
      xaQ xbQ dvMaxQ mQ gVLocQ d0Q d1Q wit = true) :
    ratReal mQ * S.W1d - 2 * S.S4c + gBLoc * (S.β - bLo) + ratReal gVLocQ * (S.v - vLo) ≤ uLim := by
  unfold checkS4FiberDeltaLinUb at hchk
  set ordOk := band (qNonneg d0Q) (YuQ9.Cert.FourierEval.qLe d0Q d1Q)
  cases hord : ordOk
  · rw [bsel_ff hord] at hchk; cases hchk
  · rw [bsel_tf hord] at hchk
    set x := S.W1d + (S.v - vLo)
    set dv := S.v - vLo
    have hdv_nn : 0 ≤ dv := sub_nonneg.mpr hVlo
    have hW1_eq : S.W1d = x - dv := by dsimp only [x, dv]; ring
    have hdv_min : dv ≤ min (ratReal dvMaxQ) x :=
      le_min hdv_hi (by linarith [w1d_nonnegS S])
    have hx_nn : 0 ≤ x := hxa_nn.trans hx_lo
    have hW1_xb : S.W1d ≤ ratReal xbQ := by linarith
    have hdB_nn : 0 ≤ S.β - bLo := sub_nonneg.mpr hBlo
    have hdB_le : S.β - bLo ≤ bHi - bLo := by linarith
    set mB := qToB mQ; set gVB := qToB gVLocQ
    set flatShift := B.mul (posPartB gBLocB) (B.sub bHiB bLoB)
    set flatUb := poly5MaxUb xaQ xbQ dvMaxQ
      (B.add (B.sub (B.mul mB xaB) d0BaseB) flatShift) mB (B.sub gVB mB)
    cases hflB : B.le flatUb uLimB
    · rw [bsel_ff hflB] at hchk
      have hF := orientFiber S
      have hcaps : amaxB.ok = true → (∀ j, |hF.aP j| ≤ amaxB.ubOf) ∧ (∀ j, |hF.aM j| ≤ amaxB.ubOf) :=
        fun ha_ok => fib_amax_le S hF hBlo hBhi hW1_xb (hamax_le ha_ok)
      have hfib_le : pow_sum hF.aP 4 + pow_sum hF.aM 4 ≤
          2 * S.S4c + cOthB.ubOf * S.W1d := by
        rw [hF.hsum4]
        have h1 := s4_fib_shift_le S hBhi hW1_xb
        have h2 : (12 * bHi ^ 2 + 2 * min (bHi ^ 2) (ratReal xbQ)) * S.W1d ≤ cOthB.ubOf * S.W1d :=
          mul_le_mul_of_nonneg_right hcOth_ge (w1d_nonnegS S)
        linarith
      have checkPair_sound : ∀ (l0B swB muTiltB : B) (l0R swR muR : ℝ),
          BLb l0B l0R → BLb swB swR → BLb muTiltB muR →
          l0R + swR * (x - ratReal xaQ) + muR * (S.β - bLo) ≤
            pow_sum hF.aP 4 + pow_sum hF.aM 4 →
          B.le (poly5MaxUb xaQ xbQ dvMaxQ
            (B.add (B.sub (B.mul (B.add mB cOthB) xaB) l0B)
              (B.mul (posPartB (B.sub gBLocB muTiltB)) (B.sub bHiB bLoB))).upperBall
            (B.sub (B.add mB cOthB) swB).upperBall
            (B.sub gVB (B.add mB cOthB)).upperBall) uLimB = true →
          ratReal mQ * S.W1d - 2 * S.S4c + gBLoc * (S.β - bLo) + ratReal gVLocQ * dv ≤ uLim := by
        intro l0B swB muTiltB l0R swR muR hl0 hsw hmu hlow hleB
        set c0B := (B.add (B.sub (B.mul (B.add mB cOthB) xaB) l0B)
          (B.mul (posPartB (B.sub gBLocB muTiltB)) (B.sub bHiB bLoB))).upperBall
        set cxB := (B.sub (B.add mB cOthB) swB).upperBall
        set cyB := (B.sub gVB (B.add mB cOthB)).upperBall
        have hmC : Bmem (B.add mB cOthB) (ratReal mQ + cOthB.ubOf) :=
          Bmem_add (Bmem_qToB mQ) (Bmem_ubOf cOthB)
        have hshift : BUb (B.mul (posPartB (B.sub gBLocB muTiltB)) (B.sub bHiB bLoB))
            ((gBLoc - muR) * (S.β - bLo)) := fun hok => by
          obtain ⟨hp_ok, _⟩ := B_mul_ok_parts hok
          have ha_ok : (B.sub gBLocB muTiltB).ok = true := by
            unfold posPartB at hp_ok
            exact (B_max_ok_parts hp_ok).1
          have hmu_ok : muTiltB.ok = true := (B_sub_ok_parts ha_ok).2
          have hsub : BUb (B.sub gBLocB muTiltB) (gBLoc - muR) :=
            BUb_sub (BUb_of_Bmem hgBL) hmu
          have hpt : gBLoc - muR ≤ (posPartB (B.sub gBLocB muTiltB)).ubOf := by
            have hmem : gBLoc - muR ≤ (B.sub gBLocB muTiltB).ubOf := hsub ha_ok
            have hmax : max (B.sub gBLocB muTiltB).ubOf 0 ≤ (posPartB (B.sub gBLocB muTiltB)).ubOf :=
              ((Bin_iff_Icc _ _).mp
                (Bmem_max (Bmem_ubOf (B.sub gBLocB muTiltB)) Bmem_zero hp_ok)).2
            exact hmem.trans ((le_max_left _ _).trans hmax)
          have hp_nn : 0 ≤ (posPartB (B.sub gBLocB muTiltB)).ubOf :=
            (le_max_right (B.sub gBLocB muTiltB).ubOf 0).trans
              ((Bin_iff_Icc _ _).mp
                (Bmem_max (Bmem_ubOf (B.sub gBLocB muTiltB)) Bmem_zero hp_ok)).2
          have hmul1 : (gBLoc - muR) * (S.β - bLo) ≤
              (posPartB (B.sub gBLocB muTiltB)).ubOf * (bHi - bLo) :=
            calc (gBLoc - muR) * (S.β - bLo)
                ≤ (posPartB (B.sub gBLocB muTiltB)).ubOf * (S.β - bLo) :=
                  mul_le_mul_of_nonneg_right hpt hdB_nn
              _ ≤ (posPartB (B.sub gBLocB muTiltB)).ubOf * (bHi - bLo) :=
                  mul_le_mul_of_nonneg_left hdB_le hp_nn
          exact hmul1.trans ((Bin_iff_Icc _ _).mp
            (Bmem_mul (Bmem_ubOf (posPartB (B.sub gBLocB muTiltB)))
              (Bmem_sub hbHiM hbLoM) hok)).2
        have hc0 : BUb c0B ((ratReal mQ + cOthB.ubOf) * ratReal xaQ - l0R +
            (gBLoc - muR) * (S.β - bLo)) :=
          BUb_upperBall (BUb_add (BUb_sub (BUb_of_Bmem (Bmem_mul hmC hxaM)) hl0) hshift)
        have hcx : BUb cxB ((ratReal mQ + cOthB.ubOf) - swR) :=
          BUb_upperBall (BUb_sub (BUb_of_Bmem hmC) hsw)
        have hcy : BUb cyB (ratReal gVLocQ - (ratReal mQ + cOthB.ubOf)) :=
          BUb_upperBall (BUb_of_Bmem (Bmem_sub (Bmem_qToB gVLocQ) hmC))
        have hpoly := BUb_poly5MaxUbY hxa_ok hxb_ok hdv_ok hxa_nn hc0 hcx hcy
          hx_lo hx_hi hdv_nn hdv_min
        have hobj : ratReal mQ * S.W1d - 2 * S.S4c + gBLoc * (S.β - bLo) + ratReal gVLocQ * dv ≤
            ((ratReal mQ + cOthB.ubOf) * ratReal xaQ - l0R + (gBLoc - muR) * (S.β - bLo)) +
            ((ratReal mQ + cOthB.ubOf) - swR) * (x - ratReal xaQ) +
            (ratReal gVLocQ - (ratReal mQ + cOthB.ubOf)) * dv := by
          have : (ratReal mQ + cOthB.ubOf) * S.W1d = (ratReal mQ + cOthB.ubOf) * (x - dv) := by
            rw [hW1_eq]
          linarith
        exact hobj.trans (B_le_ub_lb hleB hpoly huLim)
      have hvP_eq : hF.vP = vLo + x + |S.Delta| := by rw [hF.hvP]; dsimp only [x]; ring
      have hvM_eq : hF.vM = vLo + x - |S.Delta| := by rw [hF.hvM]; dsimp only [x]; ring
      have hvP_cap : hF.vP ≤ 1 - bLo ^ 2 :=
        hF.hvP_le.trans (by nlinarith [pow_le_pow_left₀ hbLo_nn hBlo 2])
      have hvM_cap : hF.vM ≤ 1 - bLo ^ 2 :=
        hF.hvM_le.trans (by nlinarith [pow_le_pow_left₀ hbLo_nn hBlo 2])
      set d0B := qToB d0Q; set d1B := qToB d1Q
      set vMidLo := B.add vLoB xaB
      set vpMin := B.add vMidLo d0B; set vmMin := B.sub vMidLo d1B
      set vpMax := B.min (B.add (B.add vLoB xbB) d1B) vCapB
      set vmMax := B.min (B.sub (B.add vLoB xbB) d0B) vCapB
      have hd0M : Bmem d0B (ratReal d0Q) := Bmem_qToB d0Q
      have hd1M : Bmem d1B (ratReal d1Q) := Bmem_qToB d1Q
      have hvMidM : Bmem vMidLo (vLo + ratReal xaQ) := Bmem_add hvLoM hxaM
      have hvpMinM : Bmem vpMin (vLo + ratReal xaQ + ratReal d0Q) := Bmem_add hvMidM hd0M
      have hvmMinM : Bmem vmMin (vLo + ratReal xaQ - ratReal d1Q) := Bmem_sub hvMidM hd1M
      have hvpMin_le : vLo + ratReal xaQ + ratReal d0Q ≤ hF.vP := by linarith [hvP_eq]
      have hvmMin_le : vLo + ratReal xaQ - ratReal d1Q ≤ hF.vM := by linarith [hvM_eq]
      have hvpMaxM : Bmem vpMax (min (vLo + ratReal xbQ + ratReal d1Q) (1 - bLo ^ 2)) :=
        Bmem_min (Bmem_add (Bmem_add hvLoM hxbM) hd1M) hvCapM
      have hvmMaxM : Bmem vmMax (min (vLo + ratReal xbQ - ratReal d0Q) (1 - bLo ^ 2)) :=
        Bmem_min (Bmem_sub (Bmem_add hvLoM hxbM) hd0M) hvCapM
      have hvp_le_max : hF.vP ≤ min (vLo + ratReal xbQ + ratReal d1Q) (1 - bLo ^ 2) :=
        le_min (by linarith [hvP_eq]) hvP_cap
      have hvm_le_max : hF.vM ≤ min (vLo + ratReal xbQ - ratReal d0Q) (1 - bLo ^ 2) :=
        le_min (by linarith [hvM_eq]) hvM_cap
      have hlt_cap : B.lt vCapB vpMin = true → False := fun hlt => by
        have := B.lt_sound hlt hvCapM hvpMinM; linarith
      cases wit with
      | overCap => exact (hlt_cap hchk).elim
      | exclPos spec =>
        dsimp only at hchk
        cases ho : B.lt vCapB vpMin
        · rw [bsel_ff ho] at hchk
          exact (checkS4SideExcl_soundY hF.aP (BLb_mono hBlo (BLb_of_Bmem hbLoM))
            (by rw [hF.hsqP]; exact BLb_mono hvpMin_le (BLb_of_Bmem hvpMinM))
            (hcaps (checkS4SideExcl_amax_ok hchk)).1 hF.hnpP hchk).elim
        · exact (hlt_cap ho).elim
      | exclNeg spec =>
        dsimp only at hchk
        cases ho : B.lt vCapB vpMin
        · rw [bsel_ff ho] at hchk
          exact (checkS4SideExcl_soundY hF.aM (BLb_mono hBlo (BLb_of_Bmem hbLoM))
            (by rw [hF.hsqM]; exact BLb_mono hvmMin_le (BLb_of_Bmem hvmMinM))
            (hcaps (checkS4SideExcl_amax_ok (band_eq_true_iff.mp hchk).2)).2 hF.hnpM
            (band_eq_true_iff.mp hchk).2).elim
        · exact (hlt_cap ho).elim
      | pair pSpec nSpec s0p s1p s0m s1m dsQ pCap mCap useFlat =>
        dsimp only at hchk
        cases ho : B.lt vCapB vpMin
        · rw [bsel_ff ho] at hchk
          set op := evalS4SideSecant bLoB bHiB vpMin vpMax amaxB pSpec s0p s1p pCap
          set om := evalS4SideSecant bLoB bHiB vmMin vmMax amaxB nSpec s0m s1m mCap
          have hP := fun (hp : op.ok = true) =>
            evalS4SideSecant_soundY (spec := pSpec) (s0Q := s0p) (s1Q := s1p) (useCapS1 := pCap)
              hF.aP (BLb_of_Bmem hbLoM) hBlo (BUb_mono hBhi (BUb_of_Bmem hbHiM))
              (by rw [hF.hsqP]; exact BLb_mono hvpMin_le (BLb_of_Bmem hvpMinM))
              (by rw [hF.hsqP]; exact BUb_mono hvp_le_max (BUb_of_Bmem hvpMaxM))
              (hcaps (evalS4SideSecant_amax_ok hp)).1 hF.hnpP hp
          have hM := fun (hm : om.ok = true) =>
            evalS4SideSecant_soundY (spec := nSpec) (s0Q := s0m) (s1Q := s1m) (useCapS1 := mCap)
              hF.aM (BLb_of_Bmem hbLoM) hBlo (BUb_mono hBhi (BUb_of_Bmem hbHiM))
              (by rw [hF.hsqM]; exact BLb_mono hvmMin_le (BLb_of_Bmem hvmMinM))
              (by rw [hF.hsqM]; exact BUb_mono hvm_le_max (BUb_of_Bmem hvmMaxM))
              (hcaps (evalS4SideSecant_amax_ok hm)).2 hF.hnpM hm
          cases hep : band op.ok op.excluded
          · rw [bsel_ff hep] at hchk
            cases hem : band om.ok om.excluded
            · rw [bsel_ff hem] at hchk
              cases hok2 : band op.ok om.ok
              · rw [bsel_ff hok2] at hchk; cases hchk
              · rw [bsel_tf hok2] at hchk
                obtain ⟨hpo, hmo⟩ := band_eq_true_iff.mp hok2
                have hpe : op.excluded = false := by
                  cases h : op.excluded
                  · rfl
                  · rw [hpo, h] at hep; cases hep
                have hme : om.excluded = false := by
                  cases h : om.excluded
                  · rfl
                  · rw [hmo, h] at hem; cases hem
                have hP' := hP hpo
                change if op.excluded = true then False else _ at hP'
                rw [hpe, if_neg (by decide)] at hP'
                have hM' := hM hmo
                change if om.excluded = true then False else _ at hM'
                rw [hme, if_neg (by decide)] at hM'
                dsimp only at hP' hM'
                rw [hF.hsqP] at hP'; rw [hF.hsqM] at hM'
                cases hfl : useFlat
                · rw [bsel_ff hfl] at hchk
                  obtain ⟨hpair_ok, hchk2⟩ := band_eq_true_iff.mp hchk
                  have hcb := combineAsymPair_soundY hvMidM hd0M hd1M (Bmem_qToB dsQ)
                    (Bmem_ubOf op.k0Ub) (Bmem_ubOf op.cSecUb)
                    (Bmem_ubOf om.k0Ub) (Bmem_ubOf om.cSecUb)
                    (w := vLo + x) (Δ := |S.Delta|) (by linarith) hd0_le hd1_ge hpair_ok
                  have hdiff : vLo + x - (vLo + ratReal xaQ) = x - ratReal xaQ := by ring
                  rw [hdiff, ← hvP_eq, ← hvM_eq] at hcb
                  set pair := combineAsymPair vMidLo d0B d1B (qToB dsQ)
                    op.k0Ub op.cSecUb om.k0Ub om.cSecUb B.zero
                  set muSum := (B.add op.muTiltLb om.muTiltLb).lowerBall
                  have hlow : pair.l0Lb.lbOf + pair.swLb.lbOf * (x - ratReal xaQ) +
                      (op.muTiltLb.lbOf + om.muTiltLb.lbOf) * (S.β - bLo) ≤
                      pow_sum hF.aP 4 + pow_sum hF.aM 4 := by
                    linarith [hcb.2.2.2, hP'.2.2.2.2.2.2.1, hM'.2.2.2.2.2.2.1]
                  exact checkPair_sound pair.l0Lb pair.swLb muSum
                    pair.l0Lb.lbOf pair.swLb.lbOf (op.muTiltLb.lbOf + om.muTiltLb.lbOf)
                    (BLb_of_Bmem (Bmem_lbOf pair.l0Lb)) (BLb_of_Bmem (Bmem_lbOf pair.swLb))
                    (BLb_lowerBall (BLb_of_Bmem (Bmem_add (Bmem_lbOf op.muTiltLb) (Bmem_lbOf om.muTiltLb))))
                    hlow hchk2
                · rw [bsel_tf hfl] at hchk
                  set flatLo := (B.add (B.mul (B.sq vpMin) op.s0Lb)
                    (B.mul (B.sq vmMin) om.s0Lb)).lowerBall
                  have hlow : (vpMin.lbOf ^ 2 * op.s0Lb.lbOf + vmMin.lbOf ^ 2 * om.s0Lb.lbOf) +
                      0 * (x - ratReal xaQ) + 0 * (S.β - bLo) ≤
                      pow_sum hF.aP 4 + pow_sum hF.aM 4 := by
                    linarith [hP'.2.2.2.2.2.1, hM'.2.2.2.2.2.1]
                  exact checkPair_sound flatLo B.zero B.zero
                    (vpMin.lbOf ^ 2 * op.s0Lb.lbOf + vmMin.lbOf ^ 2 * om.s0Lb.lbOf) 0 0
                    (BLb_lowerBall (BLb_of_Bmem (Bmem_add
                      (Bmem_mul (Bmem_sq (Bmem_lbOf vpMin)) (Bmem_lbOf op.s0Lb))
                      (Bmem_mul (Bmem_sq (Bmem_lbOf vmMin)) (Bmem_lbOf om.s0Lb)))))
                    (BLb_of_Bmem Bmem_zero) (BLb_of_Bmem Bmem_zero) hlow hchk
            · obtain ⟨hmo, hme⟩ := band_eq_true_iff.mp hem
              have hM' := hM hmo
              change if om.excluded = true then False else _ at hM'
              rw [hme, if_pos rfl] at hM'; exact hM'.elim
          · obtain ⟨hpo, hpe⟩ := band_eq_true_iff.mp hep
            have hP' := hP hpo
            change if op.excluded = true then False else _ at hP'
            rw [hpe, if_pos rfl] at hP'; exact hP'.elim
        · exact (hlt_cap ho).elim
      | posOnly pSpec s0p s1p pCap useFlat =>
        dsimp only at hchk
        cases ho : B.lt vCapB vpMin
        · rw [bsel_ff ho] at hchk
          set op := evalS4SideSecant bLoB bHiB vpMin vpMax amaxB pSpec s0p s1p pCap
          cases hpo : op.ok
          · rw [bsel_ff hpo] at hchk; cases hchk
          · rw [bsel_tf hpo] at hchk
            have hP := evalS4SideSecant_soundY (spec := pSpec) (s0Q := s0p) (s1Q := s1p) (useCapS1 := pCap)
              hF.aP (BLb_of_Bmem hbLoM) hBlo (BUb_mono hBhi (BUb_of_Bmem hbHiM))
              (by rw [hF.hsqP]; exact BLb_mono hvpMin_le (BLb_of_Bmem hvpMinM))
              (by rw [hF.hsqP]; exact BUb_mono hvp_le_max (BUb_of_Bmem hvpMaxM))
              (hcaps (evalS4SideSecant_amax_ok hpo)).1 hF.hnpP hpo
            change if op.excluded = true then False else _ at hP
            cases hpe : op.excluded
            · rw [bsel_ff hpe] at hchk
              rw [hpe, if_neg (by decide)] at hP
              dsimp only at hP
              rw [hF.hsqP] at hP
              have hm_nn : 0 ≤ pow_sum hF.aM 4 := pow_sum_four_nonneg _
              cases hfl : useFlat
              · rw [bsel_ff hfl] at hchk
                obtain ⟨hokp, hchk2⟩ := band_eq_true_iff.mp hchk
                have hp_nn : 0 ≤ pow_sum hF.aP 4 - op.muTiltLb.lbOf * (S.β - bLo) :=
                  sub_nonneg.mpr hP.2.2.2.2.2.2.2.2
                have hp_ge : fPow52 op.k0Ub.ubOf hF.vP / op.cSecUb.ubOf ≤
                    pow_sum hF.aP 4 - op.muTiltLb.lbOf * (S.β - bLo) := by
                  linarith [hP.2.2.2.2.2.2.1]
                have hs1 := evalSingleSideAt_soundY hP.2.2.2.2.1 hvpMinM
                  (Bmem_ubOf op.k0Ub) (Bmem_ubOf op.cSecUb) hvpMin_le hp_nn hp_ge hokp
                have hfp_nn := evalSingleSideAt_slope_nonnegY hokp
                have hdiff : x - ratReal xaQ ≤ hF.vP - (vLo + ratReal xaQ + ratReal d0Q) := by
                  linarith [hvP_eq]
                set res := evalSingleSideAt vpMin op.k0Ub op.cSecUb
                have hmul : res.2.1.lbOf * (x - ratReal xaQ) ≤
                    res.2.1.lbOf * (hF.vP - (vLo + ratReal xaQ + ratReal d0Q)) :=
                  mul_le_mul_of_nonneg_left hdiff hfp_nn
                have hlow : res.1.lbOf + res.2.1.lbOf * (x - ratReal xaQ) +
                    op.muTiltLb.lbOf * (S.β - bLo) ≤ pow_sum hF.aP 4 + pow_sum hF.aM 4 := by
                  dsimp only [res] at hs1 hmul ⊢; linarith [hs1.2.2]
                exact checkPair_sound res.1 res.2.1 op.muTiltLb
                  res.1.lbOf res.2.1.lbOf op.muTiltLb.lbOf
                  (BLb_of_Bmem (Bmem_lbOf res.1)) (BLb_of_Bmem (Bmem_lbOf res.2.1))
                  (BLb_of_Bmem (Bmem_lbOf op.muTiltLb)) hlow hchk2
              · rw [bsel_tf hfl] at hchk
                have hlow : vpMin.lbOf ^ 2 * op.s0Lb.lbOf + 0 * (x - ratReal xaQ) +
                    0 * (S.β - bLo) ≤ pow_sum hF.aP 4 + pow_sum hF.aM 4 := by
                  linarith [hP.2.2.2.2.2.1]
                exact checkPair_sound (B.mul (B.sq vpMin) op.s0Lb).lowerBall B.zero B.zero
                  (vpMin.lbOf ^ 2 * op.s0Lb.lbOf) 0 0
                  (BLb_lowerBall (BLb_of_Bmem (Bmem_mul (Bmem_sq (Bmem_lbOf vpMin)) (Bmem_lbOf op.s0Lb))))
                  (BLb_of_Bmem Bmem_zero) (BLb_of_Bmem Bmem_zero) hlow hchk
            · rw [hpe, if_pos rfl] at hP; exact hP.elim
        · exact (hlt_cap ho).elim
    · -- Early `flatUb ≤ uLimB` branch:
      have hshift : BUb flatShift (gBLoc * (S.β - bLo)) :=
        posPartB_mul_le hgBL (Bmem_sub hbHiM hbLoM) (by linarith) (S.β - bLo) hdB_nn hdB_le
      have hc0 : BUb (B.add (B.sub (B.mul mB xaB) d0BaseB) flatShift)
          (ratReal mQ * ratReal xaQ - d0Base + gBLoc * (S.β - bLo)) :=
        BUb_add (BUb_sub (BUb_of_Bmem (Bmem_mul (Bmem_qToB mQ) hxaM)) hd0B) hshift
      have hpoly := BUb_poly5MaxUbY hxa_ok hxb_ok hdv_ok hxa_nn hc0
        (BUb_of_Bmem (Bmem_qToB mQ)) (BUb_of_Bmem (Bmem_sub (Bmem_qToB gVLocQ) (Bmem_qToB mQ)))
        hx_lo hx_hi hdv_nn hdv_min
      have hobj : ratReal mQ * S.W1d - 2 * S.S4c + gBLoc * (S.β - bLo) + ratReal gVLocQ * dv ≤
          (ratReal mQ * ratReal xaQ - d0Base + gBLoc * (S.β - bLo)) +
            ratReal mQ * (x - ratReal xaQ) + (ratReal gVLocQ - ratReal mQ) * dv := by
        rw [hW1_eq]; linarith
      exact hobj.trans (B_le_ub_lb hflB hpoly huLim)

/-- Soundness of the `x̃_V`-panel coupled linear loop (`checkXtildeVLinLoop`). -/
theorem checkXtildeVLinLoop_sound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : FourierSection ι) {bLoQ bHiQ vLoQ vHiQ mQ gVLocQ : QPair}
    {d0BaseB gBLocB uLimB : B} {d0Base gBLoc uLim : ℝ}
    (hbLo_ok : qOk bLoQ = true) (hbHi_ok : qOk bHiQ = true)
    (hvLo_ok : qOk vLoQ = true) (hvHi_ok : qOk vHiQ = true)
    (hbLo_nn : 0 ≤ ratReal bLoQ) (hvLo_nn : 0 ≤ ratReal vLoQ)
    (hBlo : ratReal bLoQ ≤ S.β) (hBhi : S.β ≤ ratReal bHiQ)
    (hVlo : ratReal vLoQ ≤ S.v) (hVhi : S.v ≤ ratReal vHiQ)
    (hd0B : BLb d0BaseB d0Base) (hd0_le_S4 : d0Base ≤ 2 * S.S4c)
    (hgBL : Bmem gBLocB gBLoc) (huLim : BLb uLimB uLim)
    {xEndQ : QPair} (hx_end : S.W1d + (S.v - ratReal vLoQ) ≤ ratReal xEndQ) :
    ∀ (panels : List XtildeVLinPanel) (xPrevQ : QPair),
      qOk xPrevQ = true → 0 ≤ ratReal xPrevQ →
      ratReal xPrevQ ≤ S.W1d + (S.v - ratReal vLoQ) →
      (panels ≠ [] ∨ ratReal xPrevQ < S.W1d + (S.v - ratReal vLoQ)) →
      checkXtildeVLinLoop bLoQ bHiQ vLoQ vHiQ mQ gVLocQ d0BaseB gBLocB uLimB xPrevQ xEndQ panels = true →
      ratReal mQ * S.W1d - 2 * S.S4c + gBLoc * (S.β - ratReal bLoQ) +
        ratReal gVLocQ * (S.v - ratReal vLoQ) ≤ uLim := by
  intro panels
  induction panels with
  | nil =>
    intro xPrevQ _ _ _ hne hc
    exfalso; unfold checkXtildeVLinLoop at hc
    rcases hne with hn | hlt
    · exact hn rfl
    · have := (qLe_sound hc).2.2; linarith
  | cons p rest ih =>
    intro xPrevQ hprev_ok hprev_nn hlo _ hc
    unfold checkXtildeVLinLoop at hc
    obtain ⟨h1, h2⟩ := band_eq_true_iff.mp hc
    obtain ⟨hord_b, hpan⟩ := band_eq_true_iff.mp h1
    have hxb_ok : qOk p.xHi = true := (qLe_sound hord_b).2.1
    have hord_r : ratReal xPrevQ ≤ ratReal p.xHi := (qLe_sound hord_b).2.2
    have hxb_nn : 0 ≤ ratReal p.xHi := hprev_nn.trans hord_r
    rcases le_or_gt (S.W1d + (S.v - ratReal vLoQ)) (ratReal p.xHi) with hle | hgt
    · set bLo := qToB bLoQ; set bHi := qToB bHiQ
      set vLo := qToB vLoQ; set vHi := qToB vHiQ
      set dvMaxQ := YuQ9.Cert.FourierEval.qSub vHiQ vLoQ
      have hdv_ok : qOk dvMaxQ = true := qOk_sub hvHi_ok hvLo_ok
      have hdv_hi : S.v - ratReal vLoQ ≤ ratReal dvMaxQ := by
        dsimp only [dvMaxQ]; rw [ratReal_sub hvHi_ok hvLo_ok]; linarith
      have hvCapM : Bmem (B.sub B.one (B.sq bLo)) (1 - ratReal bLoQ ^ 2) :=
        Bmem_sub Bmem_one (Bmem_sq (Bmem_qToB bLoQ))
      have hbudget := S.abs_Delta_le_budget
      have hcap_le : ratReal vLoQ + ratReal xPrevQ + |S.Delta| ≤ 1 - ratReal bLoQ ^ 2 := by
        have hsq : ratReal bLoQ ^ 2 ≤ S.β ^ 2 := pow_le_pow_left₀ hbLo_nn hBlo 2
        linarith
      cases hov : B.lt (B.sub B.one (B.sq bLo)) (B.add vLo (qToB xPrevQ))
      · rw [bsel_ff hov] at hpan
        set dMaxB := bestUb (B.scalePow2 (B.sqrtNonneg (B.mul vHi (qToB p.xHi))) 1)
          (B.sub (B.sub B.one (B.sq bLo)) (B.add vLo (qToB xPrevQ)))
        have hW1_le : S.W1d ≤ ratReal p.xHi := by linarith
        have hdMax : BUb dMaxB |S.Delta| := by
          have h1 : |S.Delta| ≤ 2 * Real.sqrt (ratReal vHiQ * ratReal p.xHi) :=
            S.abs_Delta_le_two_sqrt.trans (mul_le_mul_of_nonneg_left
              (Real.sqrt_le_sqrt (mul_le_mul hVhi hW1_le (w1d_nonnegS S)
                (hvLo_nn.trans (hVlo.trans hVhi)))) zero_le_two)
          have h2 : |S.Delta| ≤ (1 - ratReal bLoQ ^ 2) - (ratReal vLoQ + ratReal xPrevQ) := by linarith
          exact BUb_bestUb
            (BUb_mono h1 (BUb_of_Bmem (Bmem_double (Bmem_sqrtNNS
              (Bmem_mul (Bmem_qToB vHiQ) (Bmem_qToB p.xHi))))))
            (BUb_mono h2 (BUb_of_Bmem (Bmem_sub hvCapM (Bmem_add (Bmem_qToB vLoQ) (Bmem_qToB xPrevQ)))))
        cases hneg : B.negPred dMaxB
        · rw [bsel_ff hneg] at hpan
          have hbl_ok' : bLo.ok = true := (qToB_ok_iff bLoQ).mpr hbLo_ok
          have hbh_ok' : bHi.ok = true := (qToB_ok_iff bHiQ).mpr hbHi_ok
          have hxb_ok' : (qToB p.xHi).ok = true := (qToB_ok_iff p.xHi).mpr hxb_ok
          have hcOth_ok : (s4CothB bHi (qToB p.xHi)).ok = true := by
            unfold s4CothB; rw [(B.upperBall_spec _).1]
            exact B_add_ok_of (B_mul_ok_of rfl (B_sq_ok_of hbh_ok'))
              (B_scalePow2_ok_of (B_min_ok_of (B_sq_ok_of hbh_ok') hxb_ok'))
          have hcOth_ge := BUb_s4CothB (Bmem_qToB bHiQ) (Bmem_qToB p.xHi) hcOth_ok
          have hamax_le : BUb (B.min (B.min (B.scalePow2 bHi 1)
              (B.add bHi (B.sqrtNonneg (qToB p.xHi)))) (B.sub B.one bLo)).upperBall
              (min (min (2 * ratReal bHiQ) (ratReal bHiQ + Real.sqrt (ratReal p.xHi))) (1 - ratReal bLoQ)) :=
            BUb_upperBall (BUb_of_Bmem (Bmem_min (Bmem_min (Bmem_double (Bmem_qToB bHiQ))
              (Bmem_add (Bmem_qToB bHiQ) (Bmem_sqrtNNS (Bmem_qToB p.xHi))))
              (Bmem_sub Bmem_one (Bmem_qToB bLoQ))))
          cases hdp : p.dPanels with
          | nil => rw [hdp] at hpan; cases hpan
          | cons dp restD =>
            rw [hdp] at hpan
            have walkD : ∀ (l : List S4FiberDeltaPanel) (dPrevQ : QPair),
                ratReal dPrevQ ≤ |S.Delta| → (l ≠ [] ∨ ratReal dPrevQ < |S.Delta|) →
                checkS4FiberDeltaCoverLin bLo bHi vLo (B.sub B.one (B.sq bLo))
                  (B.min (B.min (B.scalePow2 bHi 1) (B.add bHi (B.sqrtNonneg (qToB p.xHi))))
                    (B.sub B.one bLo)).upperBall
                  (s4CothB bHi (qToB p.xHi)) (qToB xPrevQ) (qToB p.xHi) d0BaseB gBLocB uLimB dMaxB
                  xPrevQ p.xHi dvMaxQ mQ gVLocQ dPrevQ l = true →
                ratReal mQ * S.W1d - 2 * S.S4c + gBLoc * (S.β - ratReal bLoQ) +
                  ratReal gVLocQ * (S.v - ratReal vLoQ) ≤ uLim := by
              intro l
              induction l with
              | nil =>
                intro dPrevQ _ hne hc
                exfalso; unfold checkS4FiberDeltaCoverLin at hc
                rcases hne with hn | hlt
                · exact hn rfl
                · have := B_le_ub_lb hc hdMax (BLb_of_Bmem (Bmem_qToB dPrevQ)); linarith
              | cons q0 rq ihd =>
                intro dPrevQ hdPrev _ hc
                unfold checkS4FiberDeltaCoverLin at hc
                obtain ⟨h1d, h2d⟩ := band_eq_true_iff.mp hc
                rcases le_or_gt |S.Delta| (ratReal q0.dHi) with hleD | hgtD
                · exact checkS4FiberDeltaLinUb_sound S (Bmem_qToB bLoQ) (Bmem_qToB bHiQ)
                    (Bmem_qToB vLoQ) hvCapM (Bmem_qToB xPrevQ) (Bmem_qToB p.xHi)
                    hprev_ok hxb_ok hdv_ok hprev_nn hbLo_nn hBlo hBhi hVlo hdv_hi
                    hlo hle hdPrev hleD hamax_le hcOth_ge hd0B hd0_le_S4 hgBL huLim q0.wit h1d
                · exact ihd q0.dHi hgtD.le (Or.inr hgtD) h2d
            exact walkD (dp :: restD) qZero (by rw [ratReal_zero]; exact abs_nonneg _)
              (Or.inl (List.cons_ne_nil _ _)) hpan
        · exfalso; have hlt := B_negPred_ok hneg
          linarith [hdMax hlt.1, abs_nonneg S.Delta]
      · exfalso; have := B.lt_sound hov hvCapM (Bmem_add (Bmem_qToB vLoQ) (Bmem_qToB xPrevQ))
        linarith [abs_nonneg S.Delta]
    · exact ih p.xHi hxb_ok hxb_nn hgt.le (Or.inr hgt) h2

end YuQ9.Cert.FourierSound


