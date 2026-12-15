-- Prove2me | Definitions.hex_4e.hex_f1.Def_YuQ9_E710
-- name    : YuQ9_E710
-- status  : Definition
-- author  : @pageman
-- created : 2026-12-15T01:32:51.466058+00:00
-- url     : https://prove2.me/theorems/4ef19194-02ce-5d50-a316-ece43b1b2590

import Mathlib.Data.Nat.Choose.Sum
import Definitions.hex_2f.hex_c4.Def_YuQ9_E708
import Definitions.hex_66.hex_0c.Def_YuQ9_E709
/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# `YuQ9.Cert.Poly3DSound`: End-to-End Real Soundness of `Poly3DKernel`

Proves:
- `checkLeafBern_sound`: 0-split 3D homogeneous Bernstein leaf soundness
- `checkLeafSOS_sound`: 5-block 3D Putinar/SOS leaf soundness
- `checkTriTree_sound`: `TriTree` (`triCutY`, `triBisect`, Bern/SOS leaves) soundness
- `checkSplitTree_sound`: `SplitTree` (`cutLine`, `cutY`, `triNode`) soundness
- `checkStateLowerBoundOn_sound`: state-level pre-truncation lower bound soundness
- `checkTail3D_sound`: 0-BnB 3-vertex affine tail soundness for `y ≥ K`
- `checkPanel3D_sound`: panel soundness on `T₀ × [ya, yb]`
- `poly3D_cert_sound`: master theorem on all of `T₀ × [0, ∞)`
-/

namespace YuQ9.Cert.Poly3D

open MvPolynomial Finset

/-! ## Section 1: Interval Parameterization & Leaf Soundness (`Bern`, `SOS`) -/

private lemma exists_s_of_mem_Icc {ya yb y : ℝ} (hya : ya ≤ y) (hyb : y ≤ yb) :
    ∃ s : ℝ, -1 ≤ s ∧ s ≤ 1 ∧ y = (ya + yb) / 2 + ((yb - ya) / 2) * s := by
  by_cases h : ya = yb
  · refine ⟨0, by norm_num, by norm_num, ?_⟩
    linarith
  · have hlt : 0 < yb - ya := by
      have : ya < yb := lt_of_le_of_ne (hya.trans hyb) h
      linarith
    refine ⟨(2 * y - (ya + yb)) / (yb - ya), ?_, ?_, ?_⟩
    · rw [le_div_iff₀ hlt]; linarith
    · rw [div_le_iff₀ hlt]; linarith
    · field_simp [hlt.ne']; ring

/-- Soundness of `checkLeafBern`: `0 ≤ F_eff/denF + (a·A + b·B)/denP + C_eff/denC` on `T × [ya, yb]`. -/
theorem checkLeafBern_sound {F_eff : Poly2DInt} {denF : ℕ} (hdF : 0 < denF) (hF : degLe2D F_eff 8)
    {A_d B_d C_eff : Poly1DInt} (hA : degLe1D A_d 5) (hB : degLe1D B_d 4) (hC : degLe1D C_eff 12)
    {denP denC : ℕ} (hdP : 0 < denP) (hdC : 0 < denC)
    {T : TriI} {ya yb : RatQ} (hya : 0 < ya.den) (hyb : 0 < yb.den) {cert : BernCert}
    (hok : checkLeafBern ctx160 F_eff denF A_d B_d C_eff denP denC T ya yb cert = true) :
    ∀ a b y : ℝ, InTri T a b → evalRatQ ya ≤ y → y ≤ evalRatQ yb →
      0 ≤ evalPoly2D F_eff a b / (denF : ℝ) +
          (a * evalPoly1D A_d y + b * evalPoly1D B_d y) / (denP : ℝ) +
          evalPoly1D C_eff y / (denC : ℝ) := by
  unfold checkLeafBern at hok
  by_cases hB0 : Nat.beq cert.ctxBits 0 = true
  · rw [if_pos hB0] at hok; exact absurd hok Bool.false_ne_true
  · rw [if_neg hB0] at hok
    have hBpos : 1 ≤ cert.ctxBits := by
      have := nat_ne_of_beq_ne_true hB0; omega
    rw [getCtx_eq] at hok
    simp only [Bool.and_eq_true, Nat.blt_eq, mkCtx2D_Xnat_eq, nat_mul_eq] at hok
    obtain ⟨hM, hSlices⟩ := hok
    intro a b y hT hy1 hy2
    obtain ⟨hTd, u, v, w, hu, hv, hw, hsum, ha, hb⟩ := hT
    obtain ⟨s, hs1, hs2, hy_eq⟩ := exists_s_of_mem_Icc hy1 hy2
    obtain ⟨hFvw_deg, hFvw_ev⟩ := expandF2DHom_spec hF hTd
    have hD1 : 0 < Nat.mul denF (natPow T.den 8) := by
      simp only [natPow_eq, nat_mul_eq]; positivity
    obtain ⟨hQF_deg, hQF_le⟩ := truncF2D_spec hFvw_deg hD1 cert.truncBits
    have hY_le := buildTruncYPart_sound hA hB hC hdP hdC hTd hya hyb cert.truncBits
      u v w s hu hv hw hsum hs1 hs2
    set QF := truncF2D (expandF2DHom F_eff T) (Nat.mul denF (natPow T.den 8)) cert.truncBits
    set qTriple := buildTruncYPart A_d B_d C_eff denP denC T ya yb cert.truncBits
    obtain ⟨vp, hvph, hvp_k, hvp_l1, hvp_ev⟩ := evalTruncPacked_sound cert.ctxBits hQF_deg
      qTriple.1 qTriple.2.1 qTriple.2.2
    have hSlices' : checkBernSlices (mkCtx2D cert.ctxBits).TOP (vp.toVec13 cert.ctxBits) = true := by
      rw [hvp_k]; exact hSlices
    have hvp_nn : 0 ≤ vp.evalR u v w s :=
      checkBernSlices_sound hBpos vp hvph hvp_l1 hM hSlices' u v w s hu hv hw hs1 hs2
    rw [hvp_ev u v w s hsum] at hvp_nn
    have h2T : (0 : ℝ) < (2 : ℝ) ^ cert.truncBits := by positivity
    have hdiv_nn : 0 ≤ (evalPoly2D QF v w + evalVec13R qTriple.1 s +
        v * evalVec13R qTriple.2.1 s + w * evalVec13R qTriple.2.2 s) / (2 : ℝ) ^ cert.truncBits :=
      div_nonneg hvp_nn h2T.le
    have ha_vw : a = ((T.a0 : ℝ) + ((T.a1 : ℝ) - T.a0) * v + ((T.a2 : ℝ) - T.a0) * w) / (T.den : ℝ) := by
      rw [ha, show u = 1 - v - w by linarith]; ring
    have hb_vw : b = ((T.b0 : ℝ) + ((T.b1 : ℝ) - T.b0) * v + ((T.b2 : ℝ) - T.b0) * w) / (T.den : ℝ) := by
      rw [hb, show u = 1 - v - w by linarith]; ring
    have hF_bound : evalPoly2D QF v w / (2 : ℝ) ^ cert.truncBits ≤ evalPoly2D F_eff a b / (denF : ℝ) := by
      have h1 := hQF_le v w hv hw
      have h2 := hFvw_ev v w
      rw [← ha_vw, ← hb_vw] at h2
      have hTdR : (T.den : ℝ) ≠ 0 := by positivity
      have hdFR : (denF : ℝ) ≠ 0 := by positivity
      have hD1R : ((Nat.mul denF (natPow T.den 8) : ℕ) : ℝ) = (denF : ℝ) * (T.den : ℝ) ^ 8 := by
        simp only [nat_mul_eq, natPow_eq]; push_cast; ring
      have heq : evalPoly2D (expandF2DHom F_eff T) v w / ((Nat.mul denF (natPow T.den 8) : ℕ) : ℝ) =
          evalPoly2D F_eff a b / (denF : ℝ) := by
        rw [h2, hD1R]; field_simp [hTdR, hdFR]
      linarith
    have hY_bound : (evalVec13R qTriple.1 s + v * evalVec13R qTriple.2.1 s +
        w * evalVec13R qTriple.2.2 s) / (2 : ℝ) ^ cert.truncBits ≤
        (a * evalPoly1D A_d y + b * evalPoly1D B_d y) / (denP : ℝ) + evalPoly1D C_eff y / (denC : ℝ) := by
      dsimp only [qTriple] at hY_le ⊢
      rw [← ha, ← hb, ← hy_eq] at hY_le
      exact hY_le
    linarith [show (evalPoly2D QF v w + evalVec13R qTriple.1 s +
        v * evalVec13R qTriple.2.1 s + w * evalVec13R qTriple.2.2 s) / (2 : ℝ) ^ cert.truncBits =
        evalPoly2D QF v w / (2 : ℝ) ^ cert.truncBits +
        (evalVec13R qTriple.1 s + v * evalVec13R qTriple.2.1 s +
          w * evalVec13R qTriple.2.2 s) / (2 : ℝ) ^ cert.truncBits by ring]

private lemma polyL1_mul_X2 (P : P3) (i j : Fin 3) :
    polyL1 (P * (MvPolynomial.X i * MvPolynomial.X j)) ≤ polyL1 P := by
  have h1 : polyL1 (MvPolynomial.X i * MvPolynomial.X j) ≤ 1 :=
    (polyL1_mul _ _).trans (by simp [polyL1_X])
  calc polyL1 (P * (MvPolynomial.X i * MvPolynomial.X j))
      ≤ polyL1 P * polyL1 (MvPolynomial.X i * MvPolynomial.X j) := polyL1_mul _ _
    _ ≤ polyL1 P * 1 := Nat.mul_le_mul_left _ h1
    _ = polyL1 P := mul_one _

/-- Soundness of `checkLeafSOS`: 5-block 3D Putinar/SOS certificate on `T × [ya, yb]`. -/
theorem checkLeafSOS_sound {F_eff : Poly2DInt} {denF : ℕ} (hdF : 0 < denF) (hF : degLe2D F_eff 8)
    {A_d B_d C_eff : Poly1DInt} (hA : degLe1D A_d 5) (hB : degLe1D B_d 4) (hC : degLe1D C_eff 12)
    {denP denC : ℕ} (hdP : 0 < denP) (hdC : 0 < denC)
    {T : TriI} {ya yb : RatQ} (hya : 0 < ya.den) (hyb : 0 < yb.den) {cert : SOSCert}
    (hok : checkLeafSOS ctx160 F_eff denF A_d B_d C_eff denP denC T ya yb cert = true) :
    ∀ a b y : ℝ, InTri T a b → evalRatQ ya ≤ y → y ≤ evalRatQ yb →
      0 ≤ evalPoly2D F_eff a b / (denF : ℝ) +
          (a * evalPoly1D A_d y + b * evalPoly1D B_d y) / (denP : ℝ) +
          evalPoly1D C_eff y / (denC : ℝ) := by
  unfold checkLeafSOS at hok
  by_cases hbad : (Nat.beq cert.ctxBits 0 || Nat.beq cert.pBits 0) = true
  · rw [if_pos hbad] at hok; exact absurd hok Bool.false_ne_true
  · rw [if_neg hbad] at hok
    have hBpos : 1 ≤ cert.ctxBits := by
      simp only [Bool.or_eq_true, not_or] at hbad
      have := nat_ne_of_beq_ne_true hbad.1; omega
    rw [getCtx_eq] at hok
    simp only [Bool.and_eq_true, Nat.blt_eq, mkCtx2D_Xnat_eq, nat_mul_eq, nat_add_eq] at hok
    obtain ⟨hM, hSlices⟩ := hok
    intro a b y hT hy1 hy2
    obtain ⟨hTd, u, v, w, hu, hv, hw, hsum, ha, hb⟩ := hT
    obtain ⟨s, hs1, hs2, hy_eq⟩ := exists_s_of_mem_Icc hy1 hy2
    obtain ⟨hFvw_deg, hFvw_ev⟩ := expandF2DHom_spec hF hTd
    have hD1 : 0 < Nat.mul denF (natPow T.den 8) := by
      simp only [natPow_eq, nat_mul_eq]; positivity
    obtain ⟨hQF_deg, hQF_le⟩ := truncF2D_spec hFvw_deg hD1 cert.truncBits
    have hY_le := buildTruncYPart_sound hA hB hC hdP hdC hTd hya hyb cert.truncBits
      u v w s hu hv hw hsum hs1 hs2
    set QF := truncF2D (expandF2DHom F_eff T) (Nat.mul denF (natPow T.den 8)) cert.truncBits
    set qTriple := buildTruncYPart A_d B_d C_eff denP denC T ya yb cert.truncBits
    obtain ⟨vp, hvph, hvp_k, hvp_l1, hvp_ev⟩ := evalTruncPacked_sound cert.ctxBits hQF_deg
      qTriple.1 qTriple.2.1 qTriple.2.2
    set W := cert.pBits
    set half := Nat.shiftLeft 1 (Nat.sub W 1)
    set mask := Nat.sub (Nat.shiftLeft 1 W) 1
    obtain ⟨vQ0P, hvQ0h, hvQ0k, hvQ0l1, hvQ0nn⟩ := evalQ0List_sound cert.ctxBits W mask half cert.q0
    obtain ⟨vQsP, hvQsh, hvQsk, hvQsl1, hvQsnn⟩ := evalQsList_sound cert.ctxBits W mask half cert.qs
    obtain ⟨pUV, hpUVh, hpUVk, hpUVl1, hpUVnn⟩ := evalQ2DList_sound cert.ctxBits W mask half cert.quv
    obtain ⟨pVW, hpVWh, hpVWk, hpVWl1, hpVWnn⟩ := evalQ2DList_sound cert.ctxBits W mask half cert.qvw
    obtain ⟨pWU, hpWUh, hpWUk, hpWUl1, hpWUnn⟩ := evalQ2DList_sound cert.ctxBits W mask half cert.qwu
    set sos2DP : P3 := pUV * (U3 * V3) + pVW * (V3 * W3) + pWU * (W3 * U3)
    set sos3DP : Vec13P := vQ0P.add vQsP
    set sosAllP : Vec13P :=
      ⟨sos3DP.p0 + sos2DP, sos3DP.p1, sos3DP.p2, sos3DP.p3, sos3DP.p4, sos3DP.p5, sos3DP.p6,
       sos3DP.p7, sos3DP.p8, sos3DP.p9, sos3DP.p10, sos3DP.p11, sos3DP.p12⟩
    set remP : Vec13P := (vp.scalePow2 cert.dShift).sub sosAllP
    have hsos2Dh : sos2DP.IsHomogeneous 8 :=
      ((hpUVh.mul (isHomog_U3.mul isHomog_V3)).add
        (hpVWh.mul (isHomog_V3.mul isHomog_W3))).add
        (hpWUh.mul (isHomog_W3.mul isHomog_U3))
    have hsosAllh : sosAllP.homog8 := by
      obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩ := Vec13P.add_homog8 hvQ0h hvQsh
      exact ⟨h0.add hsos2Dh, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
    have hremh : remP.homog8 := Vec13P.sub_homog8 (Vec13P.scalePow2_homog8 hvph cert.dShift) hsosAllh
    have hsos2Dk : keval cert.ctxBits sos2DP =
        Int.add (Int.add (intShiftL (evalQ2DList (mkCtx2D cert.ctxBits) W mask half cert.quv).1 (mkCtx2D cert.ctxBits).B)
          (intShiftL (evalQ2DList (mkCtx2D cert.ctxBits) W mask half cert.qvw).1 (Nat.add (mkCtx2D cert.ctxBits).B (mkCtx2D cert.ctxBits).B9)))
          (intShiftL (evalQ2DList (mkCtx2D cert.ctxBits) W mask half cert.qwu).1 (mkCtx2D cert.ctxBits).B9) := by
      simp only [sos2DP, keval_add, keval_mul, keval_U3, keval_V3, keval_W3, hpUVk, hpVWk, hpWUk,
        intShiftL_eq, mkCtx2D_B_eq, mkCtx2D_B9_eq, int_add_eq, nat_add_eq, pow_add, two_pow_nine_mul]
      ring
    have hrem_k : remP.toVec13 cert.ctxBits =
        subVec13 (shiftVec13 (evalTruncPacked (mkCtx2D cert.ctxBits) QF qTriple.1 qTriple.2.1 qTriple.2.2).1 cert.dShift)
          ⟨Int.add (addVec13 (evalQ0List (mkCtx2D cert.ctxBits) W mask half cert.q0).1
              (evalQsList (mkCtx2D cert.ctxBits) W mask half cert.qs).1).v0
            (Int.add (Int.add (intShiftL (evalQ2DList (mkCtx2D cert.ctxBits) W mask half cert.quv).1 (mkCtx2D cert.ctxBits).B)
              (intShiftL (evalQ2DList (mkCtx2D cert.ctxBits) W mask half cert.qvw).1 (Nat.add (mkCtx2D cert.ctxBits).B (mkCtx2D cert.ctxBits).B9)))
              (intShiftL (evalQ2DList (mkCtx2D cert.ctxBits) W mask half cert.qwu).1 (mkCtx2D cert.ctxBits).B9)),
           (addVec13 (evalQ0List (mkCtx2D cert.ctxBits) W mask half cert.q0).1 (evalQsList (mkCtx2D cert.ctxBits) W mask half cert.qs).1).v1,
           (addVec13 (evalQ0List (mkCtx2D cert.ctxBits) W mask half cert.q0).1 (evalQsList (mkCtx2D cert.ctxBits) W mask half cert.qs).1).v2,
           (addVec13 (evalQ0List (mkCtx2D cert.ctxBits) W mask half cert.q0).1 (evalQsList (mkCtx2D cert.ctxBits) W mask half cert.qs).1).v3,
           (addVec13 (evalQ0List (mkCtx2D cert.ctxBits) W mask half cert.q0).1 (evalQsList (mkCtx2D cert.ctxBits) W mask half cert.qs).1).v4,
           (addVec13 (evalQ0List (mkCtx2D cert.ctxBits) W mask half cert.q0).1 (evalQsList (mkCtx2D cert.ctxBits) W mask half cert.qs).1).v5,
           (addVec13 (evalQ0List (mkCtx2D cert.ctxBits) W mask half cert.q0).1 (evalQsList (mkCtx2D cert.ctxBits) W mask half cert.qs).1).v6,
           (addVec13 (evalQ0List (mkCtx2D cert.ctxBits) W mask half cert.q0).1 (evalQsList (mkCtx2D cert.ctxBits) W mask half cert.qs).1).v7,
           (addVec13 (evalQ0List (mkCtx2D cert.ctxBits) W mask half cert.q0).1 (evalQsList (mkCtx2D cert.ctxBits) W mask half cert.qs).1).v8,
           (addVec13 (evalQ0List (mkCtx2D cert.ctxBits) W mask half cert.q0).1 (evalQsList (mkCtx2D cert.ctxBits) W mask half cert.qs).1).v9,
           (addVec13 (evalQ0List (mkCtx2D cert.ctxBits) W mask half cert.q0).1 (evalQsList (mkCtx2D cert.ctxBits) W mask half cert.qs).1).v10,
           (addVec13 (evalQ0List (mkCtx2D cert.ctxBits) W mask half cert.q0).1 (evalQsList (mkCtx2D cert.ctxBits) W mask half cert.qs).1).v11,
           (addVec13 (evalQ0List (mkCtx2D cert.ctxBits) W mask half cert.q0).1 (evalQsList (mkCtx2D cert.ctxBits) W mask half cert.qs).1).v12⟩ := by
      rw [Vec13P.sub_toVec13, Vec13P.scalePow2_toVec13, hvp_k]
      congr 1
      have h3k : sos3DP.toVec13 cert.ctxBits =
          addVec13 (evalQ0List (mkCtx2D cert.ctxBits) W mask half cert.q0).1
            (evalQsList (mkCtx2D cert.ctxBits) W mask half cert.qs).1 := by
        rw [Vec13P.add_toVec13, hvQ0k, hvQsk]
      have h0k : keval cert.ctxBits sos3DP.p0 = (addVec13 (evalQ0List (mkCtx2D cert.ctxBits) W mask half cert.q0).1
          (evalQsList (mkCtx2D cert.ctxBits) W mask half cert.qs).1).v0 := congrArg Vec13.v0 h3k
      have h1k := congrArg Vec13.v1 h3k; have h2k := congrArg Vec13.v2 h3k
      have h3k' := congrArg Vec13.v3 h3k; have h4k := congrArg Vec13.v4 h3k
      have h5k := congrArg Vec13.v5 h3k; have h6k := congrArg Vec13.v6 h3k
      have h7k := congrArg Vec13.v7 h3k; have h8k := congrArg Vec13.v8 h3k
      have h9k := congrArg Vec13.v9 h3k; have h10k := congrArg Vec13.v10 h3k
      have h11k := congrArg Vec13.v11 h3k; have h12k := congrArg Vec13.v12 h3k
      simp only [sosAllP, Vec13P.toVec13, keval_add, int_add_eq] at h0k h1k h2k h3k' h4k h5k h6k h7k h8k h9k h10k h11k h12k ⊢
      rw [h0k, hsos2Dk, h1k, h2k, h3k', h4k, h5k, h6k, h7k, h8k, h9k, h10k, h11k, h12k]
      rfl
    have hrem_l1 : remP.l1 ≤
        Nat.shiftLeft (evalTruncPacked (mkCtx2D cert.ctxBits) QF qTriple.1 qTriple.2.1 qTriple.2.2).2 cert.dShift +
        (((evalQ0List (mkCtx2D cert.ctxBits) W mask half cert.q0).2 +
          (evalQsList (mkCtx2D cert.ctxBits) W mask half cert.qs).2) +
         (((evalQ2DList (mkCtx2D cert.ctxBits) W mask half cert.quv).2 +
           (evalQ2DList (mkCtx2D cert.ctxBits) W mask half cert.qvw).2) +
          (evalQ2DList (mkCtx2D cert.ctxBits) W mask half cert.qwu).2)) := by
      have hsub := Vec13P.sub_l1 (vp.scalePow2 cert.dShift) sosAllP
      have hsc : (vp.scalePow2 cert.dShift).l1 ≤
          Nat.shiftLeft (evalTruncPacked (mkCtx2D cert.ctxBits) QF qTriple.1 qTriple.2.1 qTriple.2.2).2 cert.dShift := by
        rw [Vec13P.scalePow2_l1, natShiftLeft_eq, natShiftLeft_eq]
        exact Nat.mul_le_mul_right _ hvp_l1
      have hsos2D_l1 : polyL1 sos2DP ≤ polyL1 pUV + polyL1 pVW + polyL1 pWU := by
        dsimp only [sos2DP]
        have h1 := polyL1_add (pUV * (U3 * V3) + pVW * (V3 * W3)) (pWU * (W3 * U3))
        have h2 := polyL1_add (pUV * (U3 * V3)) (pVW * (V3 * W3))
        have e1 : polyL1 (pUV * (U3 * V3)) ≤ polyL1 pUV := polyL1_mul_X2 pUV 0 1
        have e2 : polyL1 (pVW * (V3 * W3)) ≤ polyL1 pVW := polyL1_mul_X2 pVW 1 2
        have e3 : polyL1 (pWU * (W3 * U3)) ≤ polyL1 pWU := polyL1_mul_X2 pWU 2 0
        omega
      have hsosAll_l1 : sosAllP.l1 ≤ sos3DP.l1 + polyL1 sos2DP := by
        unfold Vec13P.l1
        dsimp only [sosAllP]
        have := polyL1_add sos3DP.p0 sos2DP
        omega
      have hsos3D_l1 := Vec13P.add_l1 vQ0P vQsP
      dsimp only [remP]
      dsimp only [sos3DP] at hsosAll_l1
      omega
    have hrem_nn : 0 ≤ remP.evalR u v w s :=
      checkBernSlices_sound hBpos remP hremh hrem_l1 hM (by rw [hrem_k]; exact hSlices) u v w s hu hv hw hs1 hs2
    have hsosAll_nn : 0 ≤ sosAllP.evalR u v w s := by
      have heq : sosAllP.evalR u v w s = vQ0P.evalR u v w s + vQsP.evalR u v w s +
          (reval u v w pUV * (u * v) + reval u v w pVW * (v * w) + reval u v w pWU * (w * u)) := by
        have h3 := Vec13P.add_evalR vQ0P vQsP u v w s
        unfold Vec13P.evalR at h3 ⊢
        simp only [sosAllP, sos2DP, reval_add, reval_mul, reval_U3, reval_V3, reval_W3]
        linarith
      rw [heq]
      have h0 := hvQ0nn u v w s
      have hs := hvQsnn u v w s hs1 hs2
      have h1 := mul_nonneg (hpUVnn u v w) (mul_nonneg hu hv)
      have h2 := mul_nonneg (hpVWnn u v w) (mul_nonneg hv hw)
      have h3 := mul_nonneg (hpWUnn u v w) (mul_nonneg hw hu)
      linarith
    have hvp_nn : 0 ≤ vp.evalR u v w s := by
      have hsub_ev : remP.evalR u v w s = (2 : ℝ) ^ cert.dShift * vp.evalR u v w s - sosAllP.evalR u v w s := by
        rw [Vec13P.sub_evalR, Vec13P.scalePow2_evalR]
      have h2d : (0 : ℝ) < (2 : ℝ) ^ cert.dShift := by positivity
      nlinarith
    rw [hvp_ev u v w s hsum] at hvp_nn
    have h2T : (0 : ℝ) < (2 : ℝ) ^ cert.truncBits := by positivity
    have hdiv_nn : 0 ≤ (evalPoly2D QF v w + evalVec13R qTriple.1 s +
        v * evalVec13R qTriple.2.1 s + w * evalVec13R qTriple.2.2 s) / (2 : ℝ) ^ cert.truncBits :=
      div_nonneg hvp_nn h2T.le
    have ha_vw : a = ((T.a0 : ℝ) + ((T.a1 : ℝ) - T.a0) * v + ((T.a2 : ℝ) - T.a0) * w) / (T.den : ℝ) := by
      rw [ha, show u = 1 - v - w by linarith]; ring
    have hb_vw : b = ((T.b0 : ℝ) + ((T.b1 : ℝ) - T.b0) * v + ((T.b2 : ℝ) - T.b0) * w) / (T.den : ℝ) := by
      rw [hb, show u = 1 - v - w by linarith]; ring
    have hF_bound : evalPoly2D QF v w / (2 : ℝ) ^ cert.truncBits ≤ evalPoly2D F_eff a b / (denF : ℝ) := by
      have h1 := hQF_le v w hv hw
      have h2 := hFvw_ev v w
      rw [← ha_vw, ← hb_vw] at h2
      have hTdR : (T.den : ℝ) ≠ 0 := by positivity
      have hdFR : (denF : ℝ) ≠ 0 := by positivity
      have hD1R : ((Nat.mul denF (natPow T.den 8) : ℕ) : ℝ) = (denF : ℝ) * (T.den : ℝ) ^ 8 := by
        simp only [nat_mul_eq, natPow_eq]; push_cast; ring
      have heq : evalPoly2D (expandF2DHom F_eff T) v w / ((Nat.mul denF (natPow T.den 8) : ℕ) : ℝ) =
          evalPoly2D F_eff a b / (denF : ℝ) := by
        rw [h2, hD1R]; field_simp [hTdR, hdFR]
      linarith
    have hY_bound : (evalVec13R qTriple.1 s + v * evalVec13R qTriple.2.1 s +
        w * evalVec13R qTriple.2.2 s) / (2 : ℝ) ^ cert.truncBits ≤
        (a * evalPoly1D A_d y + b * evalPoly1D B_d y) / (denP : ℝ) + evalPoly1D C_eff y / (denC : ℝ) := by
      dsimp only [qTriple] at hY_le ⊢
      rw [← ha, ← hb, ← hy_eq] at hY_le
      exact hY_le
    linarith [show (evalPoly2D QF v w + evalVec13R qTriple.1 s +
        v * evalVec13R qTriple.2.1 s + w * evalVec13R qTriple.2.2 s) / (2 : ℝ) ^ cert.truncBits =
        evalPoly2D QF v w / (2 : ℝ) ^ cert.truncBits +
        (evalVec13R qTriple.1 s + v * evalVec13R qTriple.2.1 s +
          w * evalVec13R qTriple.2.2 s) / (2 : ℝ) ^ cert.truncBits by ring]

/-! ## Section 2: `TriTree` & `SplitTree` Soundness -/

theorem checkTriTree_sound {F_eff : Poly2DInt} {denF : ℕ} (hdF : 0 < denF) (hF : degLe2D F_eff 8)
    {A_d B_d C_eff : Poly1DInt} (hA : degLe1D A_d 5) (hB : degLe1D B_d 4) (hC : degLe1D C_eff 12)
    {denP denC : ℕ} (hdP : 0 < denP) (hdC : 0 < denC) :
    ∀ (tree : TriTree) (T : TriI) (ya yb : RatQ),
      0 < ya.den → 0 < yb.den →
      checkTriTree ctx160 F_eff denF A_d B_d C_eff denP denC T ya yb tree = true →
      ∀ a b y : ℝ, InTri T a b → evalRatQ ya ≤ y → y ≤ evalRatQ yb →
        0 ≤ evalPoly2D F_eff a b / (denF : ℝ) +
            (a * evalPoly1D A_d y + b * evalPoly1D B_d y) / (denP : ℝ) +
            evalPoly1D C_eff y / (denC : ℝ)
  | .triCutY ym lo hi, T, ya, yb, hya, hyb, hok, a, b, y, hT, hy1, hy2 => by
    simp only [checkTriTree, Bool.and_eq_true, Nat.blt_eq] at hok
    obtain ⟨⟨⟨⟨hym, _⟩, _⟩, hlo⟩, hhi⟩ := hok
    rcases le_total y (evalRatQ ym) with hle | hge
    · exact checkTriTree_sound hdF hF hA hB hC hdP hdC lo T ya ym hya hym hlo a b y hT hy1 hle
    · exact checkTriTree_sound hdF hF hA hB hC hdP hdC hi T ym yb hym hyb hhi a b y hT hge hy2
  | .triBisect edge l r, T, ya, yb, hya, hyb, hok, a, b, y, hT, hy1, hy2 => by
    simp only [checkTriTree, Bool.and_eq_true] at hok
    rcases inTri_bisect edge hT with hL | hR
    · exact checkTriTree_sound hdF hF hA hB hC hdP hdC l _ ya yb hya hyb hok.1 a b y hL hy1 hy2
    · exact checkTriTree_sound hdF hF hA hB hC hdP hdC r _ ya yb hya hyb hok.2 a b y hR hy1 hy2
  | .triLeafBern cert, T, ya, yb, hya, hyb, hok, a, b, y, hT, hy1, hy2 =>
    checkLeafBern_sound hdF hF hA hB hC hdP hdC hya hyb hok a b y hT hy1 hy2
  | .triLeafSOS cert, T, ya, yb, hya, hyb, hok, a, b, y, hT, hy1, hy2 =>
    checkLeafSOS_sound hdF hF hA hB hC hdP hdC hya hyb hok a b y hT hy1 hy2

theorem checkSplitTree_sound {spec : Poly3DSpec} (hwf : checkSpecWF spec = true) :
    ∀ (tree : SplitTree) (H : List LineI) (ya yb : RatQ),
      0 < ya.den → 0 < yb.den →
      checkSplitTree ctx160 spec (fTermsToDense spec.fTerms) (yTermsToDense spec.aTerms)
        (yTermsToDense spec.bTerms) (yTermsToDense spec.cTerms) H ya yb tree = true →
      ∀ a b y : ℝ, (∀ L ∈ H, 0 ≤ evalLineI L a b) → evalRatQ ya ≤ y → y ≤ evalRatQ yb →
        0 ≤ evalFull spec a b y
  | .cutLine L pos neg, H, ya, yb, hya, hyb, hok, a, b, y, hH, hy1, hy2 => by
    simp only [checkSplitTree, Bool.and_eq_true] at hok
    rcases le_total 0 (evalLineI L a b) with hL | hL
    · refine checkSplitTree_sound hwf pos (L :: H) ya yb hya hyb hok.1 a b y ?_ hy1 hy2
      intro L' hmem
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · exact hL
      · exact hH L' hmem'
    · refine checkSplitTree_sound hwf neg (negLine L :: H) ya yb hya hyb hok.2 a b y ?_ hy1 hy2
      intro L' hmem
      rcases List.mem_cons.mp hmem with rfl | hmem'
      · rw [evalLineI_neg]; linarith
      · exact hH L' hmem'
  | .cutY t lo hi, H, ya, yb, hya, hyb, hok, a, b, y, hH, hy1, hy2 => by
    simp only [checkSplitTree, Bool.and_eq_true, Nat.blt_eq] at hok
    obtain ⟨⟨⟨⟨htd, _⟩, _⟩, hlo⟩, hhi⟩ := hok
    rcases le_total y (evalRatQ t) with hle | hge
    · exact checkSplitTree_sound hwf lo H ya t hya htd hlo a b y hH hy1 hle
    · exact checkSplitTree_sound hwf hi H t yb htd hyb hhi a b y hH hge hy2
  | .triNode T i0 i1 i2 minor sub, H, ya, yb, hya, hyb, hok, a, b, y, hH, hy1, hy2 => by
    simp only [checkSpecWF, Bool.and_eq_true, Nat.blt_eq] at hwf
    obtain ⟨⟨⟨⟨⟨⟨hdP, _⟩, _⟩, hFdeg⟩, hAdeg⟩, hBdeg⟩, hCdeg⟩ := hwf
    have hF0 := degLe2D_fTermsToDense hFdeg
    have hA0 := degLe1D_yTermsToDense hAdeg
    have hB0 := degLe1D_yTermsToDense hBdeg
    have hC0 := degLe1D_yTermsToDense hCdeg
    simp only [checkSplitTree, Bool.and_eq_true, Nat.blt_eq, intLt_iff] at hok
    obtain ⟨⟨⟨⟨⟨hTd, hdet⟩, hw0⟩, hw1⟩, hw2⟩, hfold⟩ := hok
    have hT : InTri T a b :=
      inTri_of_edges hTd hdet (checkEdgeWitness_sound hw0 hH)
        (checkEdgeWitness_sound hw1 hH) (checkEdgeWitness_sound hw2 hH)
    cases hfh : foldHinges (fTermsToDense spec.fTerms) spec.denP spec.hinges minor.thetaDen minor.thetaH with
    | none => rw [hfh] at hfold; exact absurd hfold Bool.false_ne_true
    | some p1 =>
      rw [hfh] at hfold
      obtain ⟨F1, d1⟩ := p1
      dsimp only at hfold
      obtain ⟨hd1, hF1deg, hF1le⟩ := foldHinges_sound hdP hF0 hfh
      cases hfr : foldRhcs F1 d1 T spec.rhcs minor.rhcS with
      | none => rw [hfr] at hfold; exact absurd hfold Bool.false_ne_true
      | some p2 =>
        rw [hfr] at hfold
        obtain ⟨F_eff, denF⟩ := p2
        dsimp only at hfold
        obtain ⟨hdF, hF_effdeg, hF_effle⟩ := foldRhcs_sound hd1 hF1deg hfr
        cases hfe : foldEp3s (yTermsToDense spec.cTerms) spec.denP spec.ep3s minor.thetaDen minor.thetaE with
        | none => rw [hfe] at hfold; exact absurd hfold Bool.false_ne_true
        | some p3 =>
          rw [hfe] at hfold
          obtain ⟨C_eff, denC⟩ := p3
          dsimp only at hfold
          obtain ⟨hdC, hC_effdeg, hC_effle⟩ := foldEp3s_sound hdP hC0 hfe
          have htri := checkTriTree_sound hdF hF_effdeg hA0 hB0 hC_effdeg hdP hdC sub T ya yb hya hyb
            hfold a b y hT hy1 hy2
          have h1 := hF_effle a b hT
          have h2 := hF1le a b
          have h3 := hC_effle y
          rw [evalPoly2D_fTermsToDense] at h2
          simp only [evalPoly1D_yTermsToDense] at h3 htri
          unfold evalFull
          linarith [show (evalFTerms spec.fTerms a b + a * evalYTerms spec.aTerms y +
              b * evalYTerms spec.bTerms y + evalYTerms spec.cTerms y) / (spec.denP : ℝ) =
              evalFTerms spec.fTerms a b / (spec.denP : ℝ) +
              (a * evalYTerms spec.aTerms y + b * evalYTerms spec.bTerms y) / (spec.denP : ℝ) +
              evalYTerms spec.cTerms y / (spec.denP : ℝ) by ring]

/-! ## Section 3: State-Level Pre-Truncation Lower Bound (`checkStateLowerBoundOn`) -/

private lemma checkHingesLower_sound : ∀ (hs hTs : List HingeSpec),
    checkHingesLower hs hTs = true → ∀ a b : ℝ, evalHinges hTs a b ≤ evalHinges hs a b
  | [], [], _, _, _ => le_refl 0
  | h :: hs, hT :: hTs, hok, a, b => by
    simp only [checkHingesLower, Bool.and_eq_true, decide_eq_true_eq, Nat.blt_eq, Nat.ble_eq,
      nat_mul_eq] at hok
    obtain ⟨⟨⟨⟨hl, hd1⟩, hd2⟩, hle⟩, hrest⟩ := hok
    have hrest' := checkHingesLower_sound hs hTs hrest a b
    unfold evalHinges at hrest' ⊢
    simp only [List.map_cons, List.sum_cons, ← hl]
    have hw : (hT.wNum : ℝ) / (hT.wDen : ℝ) ≤ (h.wNum : ℝ) / (h.wDen : ℝ) := by
      rw [div_le_div_iff₀ (by exact_mod_cast hd2) (by exact_mod_cast hd1)]
      exact_mod_cast hle
    have hmax : 0 ≤ max 0 (evalLineI h.line a b) := le_max_left 0 _
    linarith [mul_le_mul_of_nonneg_right hw hmax]
  | [], _ :: _, hok, _, _ => absurd hok Bool.false_ne_true
  | _ :: _, [], hok, _, _ => absurd hok Bool.false_ne_true

private lemma checkEp3sLower_sound : ∀ (es eTs : List Ep3Spec),
    checkEp3sLower es eTs = true → ∀ y : ℝ, evalEp3s eTs y ≤ evalEp3s es y
  | [], [], _, _ => le_refl 0
  | e :: es, eT :: eTs, hok, y => by
    simp only [checkEp3sLower, Bool.and_eq_true, decide_eq_true_eq, Nat.blt_eq, Nat.ble_eq,
      nat_mul_eq] at hok
    obtain ⟨⟨⟨⟨⟨ht, _⟩, hd1⟩, hd2⟩, hle⟩, hrest⟩ := hok
    have hrest' := checkEp3sLower_sound es eTs hrest y
    unfold evalEp3s at hrest' ⊢
    simp only [List.map_cons, List.sum_cons, ← ht]
    have hw : (eT.wNum : ℝ) / (eT.wDen : ℝ) ≤ (e.wNum : ℝ) / (e.wDen : ℝ) := by
      rw [div_le_div_iff₀ (by exact_mod_cast hd2) (by exact_mod_cast hd1)]
      exact_mod_cast hle
    have hmax : 0 ≤ (max 0 (y - evalRatQ e.t)) ^ 3 := pow_nonneg (le_max_left 0 _) 3
    linarith [mul_le_mul_of_nonneg_right hw hmax]
  | [], _ :: _, hok, _ => absurd hok Bool.false_ne_true
  | _ :: _, [], hok, _ => absurd hok Bool.false_ne_true

private lemma checkRhcsLower_sound : ∀ (rs rTs : List RhcSpec),
    checkRhcsLower rs rTs = true → ∀ a b : ℝ, evalRhcs rs a b ≤ evalRhcs rTs a b
  | [], [], _, _, _ => le_refl 0
  | r :: rs, rT :: rTs, hok, a, b => by
    simp only [checkRhcsLower, Bool.and_eq_true, decide_eq_true_eq, Nat.blt_eq, Nat.ble_eq,
      nat_mul_eq] at hok
    obtain ⟨⟨⟨⟨⟨⟨hl, hrden⟩, _⟩, hd1⟩, hd2⟩, hle⟩, hrest⟩ := hok
    have hrd : r.rDen = rT.rDen := Nat.eq_of_beq_eq_true hrden
    have hrest' := checkRhcsLower_sound rs rTs hrest a b
    unfold evalRhcs at hrest' ⊢
    simp only [List.map_cons, List.sum_cons, ← hl, ← hrd]
    have hw : (r.wNum : ℝ) / (r.wDen : ℝ) ≤ (rT.wNum : ℝ) / (rT.wDen : ℝ) := by
      rw [div_le_div_iff₀ (by exact_mod_cast hd1) (by exact_mod_cast hd2)]
      exact_mod_cast hle
    have hsq : 0 ≤ Real.sqrt (evalLineI r.line a b / (r.rDen : ℝ)) := Real.sqrt_nonneg _
    linarith [mul_le_mul_of_nonneg_right hw hsq]
  | [], _ :: _, hok, _, _ => absurd hok Bool.false_ne_true
  | _ :: _, [], hok, _, _ => absurd hok Bool.false_ne_true

/-- Soundness of state-level pre-truncation `checkStateLowerBoundOn`. -/
theorem checkStateLowerBoundOn_sound {spec specT : Poly3DSpec} {yMax : RatQ}
    (hok : checkStateLowerBoundOn spec specT yMax = true) :
    checkSpecWF spec = true ∧ checkSpecWF specT = true ∧
    ∀ a b y : ℝ, |a| + b ≤ 1 → 0 ≤ b → 0 ≤ y → y ≤ evalRatQ yMax →
      evalFull specT a b y ≤ evalFull spec a b y := by
  unfold checkStateLowerBoundOn at hok
  simp only [Bool.and_eq_true, Nat.blt_eq, intLe_iff] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨hwf1, hwf2⟩, hymd⟩, hym0⟩, hH⟩, hE⟩, hR⟩, herr⟩ := hok
  refine ⟨hwf1, hwf2, ?_⟩
  intro a b y hab hb hy0 hyMax
  have hH' := checkHingesLower_sound spec.hinges specT.hinges hH a b
  have hE' := checkEp3sLower_sound spec.ep3s specT.ep3s hE y
  have hR' := checkRhcsLower_sound spec.rhcs specT.rhcs hR a b
  -- Extract degree & positive denominator facts from hwf1, hwf2
  simp only [checkSpecWF, Bool.and_eq_true, Nat.blt_eq] at hwf1 hwf2
  obtain ⟨⟨⟨⟨⟨⟨hd1, _⟩, _⟩, hF1d⟩, hA1d⟩, hB1d⟩, hC1d⟩ := hwf1
  obtain ⟨⟨⟨⟨⟨⟨hd2, _⟩, _⟩, hF2d⟩, hA2d⟩, hB2d⟩, hC2d⟩ := hwf2
  have hF1deg := degLe2D_fTermsToDense hF1d
  have hF2deg := degLe2D_fTermsToDense hF2d
  have hA1deg := degLe1D_yTermsToDense hA1d
  have hA2deg := degLe1D_yTermsToDense hA2d
  have hB1deg := degLe1D_yTermsToDense hB1d
  have hB2deg := degLe1D_yTermsToDense hB2d
  have hC1deg := degLe1D_yTermsToDense hC1d
  have hC2deg := degLe1D_yTermsToDense hC2d
  -- Common denominator cross-multiplication
  set g := Nat.gcd spec.denP specT.denP
  have hg : 0 < g := Nat.gcd_pos_of_pos_left specT.denP hd1
  set s1N := Nat.div specT.denP g
  set s2N := Nat.div spec.denP g
  have hs1N : 0 < s1N := Nat.div_pos (Nat.le_of_dvd hd2 (Nat.gcd_dvd_right _ _)) hg
  have hs2N : 0 < s2N := Nat.div_pos (Nat.le_of_dvd hd1 (Nat.gcd_dvd_left _ _)) hg
  have hcross : spec.denP * s1N = specT.denP * s2N := by
    have h1 : g * s1N = specT.denP := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
    have h2 : g * s2N = spec.denP := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
    have h3 : g * (spec.denP * s1N) = g * (specT.denP * s2N) := by
      calc g * (spec.denP * s1N) = spec.denP * (g * s1N) := by ring
        _ = spec.denP * specT.denP := by rw [h1]
        _ = specT.denP * (g * s2N) := by rw [h2]; ring
        _ = g * (specT.denP * s2N) := by ring
    exact Nat.eq_of_mul_eq_mul_left hg h3
  set F1 := fTermsToDense spec.fTerms; set F2 := fTermsToDense specT.fTerms
  set A1 := yTermsToDense spec.aTerms; set A2 := yTermsToDense specT.aTerms
  set B1 := yTermsToDense spec.bTerms; set B2 := yTermsToDense specT.bTerms
  set C1 := yTermsToDense spec.cTerms; set C2 := yTermsToDense specT.cTerms
  set s1 : ℤ := Int.ofNat s1N; set s2 : ℤ := Int.ofNat s2N
  set Kn : ℤ := yMax.num; set Kd : ℤ := Int.ofNat yMax.den
  have hKdR : (0 : ℝ) < (Kd : ℝ) := by simp only [Kd, Int.ofNat_eq_natCast]; exact_mod_cast hymd
  have hKnR : (0 : ℝ) ≤ (Kn : ℝ) := by exact_mod_cast hym0
  have ha1 : |a| ≤ 1 := by linarith
  have hb1 : b ≤ 1 := by linarith [abs_nonneg a]
  have hyKd : y * (Kd : ℝ) ≤ (Kn : ℝ) := by
    unfold evalRatQ at hyMax
    rw [le_div_iff₀ (by exact_mod_cast hymd)] at hyMax
    simpa [Kd, Kn] using hyMax
  -- Prove polynomial part: s1*P1 - s2*P2 ≥ 0 via Kd^12 scaling
  have hpoly : (evalFTerms specT.fTerms a b + a * evalYTerms specT.aTerms y +
      b * evalYTerms specT.bTerms y + evalYTerms specT.cTerms y) / (specT.denP : ℝ) ≤
      (evalFTerms spec.fTerms a b + a * evalYTerms spec.aTerms y +
      b * evalYTerms spec.bTerms y + evalYTerms spec.cTerms y) / (spec.denP : ℝ) := by
    rw [← evalPoly2D_fTermsToDense, ← evalPoly2D_fTermsToDense,
      ← evalPoly1D_yTermsToDense, ← evalPoly1D_yTermsToDense,
      ← evalPoly1D_yTermsToDense, ← evalPoly1D_yTermsToDense,
      ← evalPoly1D_yTermsToDense, ← evalPoly1D_yTermsToDense]
    have hd1R : (0 : ℝ) < (spec.denP : ℝ) := by exact_mod_cast hd1
    have hd2R : (0 : ℝ) < (specT.denP : ℝ) := by exact_mod_cast hd2
    have hs1R : (0 : ℝ) < (s1 : ℝ) := by simp only [s1, Int.ofNat_eq_natCast]; exact_mod_cast hs1N
    have hs2R : (0 : ℝ) < (s2 : ℝ) := by simp only [s2, Int.ofNat_eq_natCast]; exact_mod_cast hs2N
    have hcrossR : (spec.denP : ℝ) * (s1 : ℝ) = (specT.denP : ℝ) * (s2 : ℝ) := by
      simp only [s1, s2, Int.ofNat_eq_natCast]; exact_mod_cast hcross
    suffices hdiff : 0 ≤ ((s1 : ℝ) * (evalPoly2D F1 a b + a * evalPoly1D A1 y +
        b * evalPoly1D B1 y + evalPoly1D C1 y) -
        (s2 : ℝ) * (evalPoly2D F2 a b + a * evalPoly1D A2 y +
        b * evalPoly1D B2 y + evalPoly1D C2 y)) * (Kd : ℝ) ^ 12 by
      have hnn : 0 ≤ (s1 : ℝ) * (evalPoly2D F1 a b + a * evalPoly1D A1 y +
          b * evalPoly1D B1 y + evalPoly1D C1 y) -
          (s2 : ℝ) * (evalPoly2D F2 a b + a * evalPoly1D A2 y +
          b * evalPoly1D B2 y + evalPoly1D C2 y) := by
        have hKd12 : (0 : ℝ) < (Kd : ℝ) ^ 12 := by positivity
        nlinarith
      rw [div_le_div_iff₀ hd2R hd1R]
      have hmul : (evalPoly2D F2 a b + a * evalPoly1D A2 y + b * evalPoly1D B2 y + evalPoly1D C2 y) *
          (spec.denP : ℝ) * (s1 : ℝ) ≤
          (evalPoly2D F1 a b + a * evalPoly1D A1 y + b * evalPoly1D B1 y + evalPoly1D C1 y) *
          (specT.denP : ℝ) * (s1 : ℝ) := by
        set P1 := evalPoly2D F1 a b + a * evalPoly1D A1 y + b * evalPoly1D B1 y + evalPoly1D C1 y
        set P2 := evalPoly2D F2 a b + a * evalPoly1D A2 y + b * evalPoly1D B2 y + evalPoly1D C2 y
        have hid : P1 * (specT.denP : ℝ) * (s1 : ℝ) - P2 * (spec.denP : ℝ) * (s1 : ℝ) =
            (specT.denP : ℝ) * ((s1 : ℝ) * P1 - (s2 : ℝ) * P2) := by
          linear_combination -P2 * hcrossR
        have hpos : 0 ≤ (specT.denP : ℝ) * ((s1 : ℝ) * P1 - (s2 : ℝ) * P2) :=
          mul_nonneg hd2R.le hnn
        linarith
      nlinarith
    -- Helper: |r * x| ≤ |r| * B when |x| ≤ B
    have habs_term : ∀ (r x B : ℝ), |x| ≤ B → -(|r| * B) ≤ r * x := fun r x B hB =>
      (abs_le.mp (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hB (abs_nonneg r))).1
    have hy_pow_le : ∀ k ≤ 12, y ^ k * (Kd : ℝ) ^ 12 ≤ (Kn : ℝ) ^ k * (Kd : ℝ) ^ (12 - k) := by
      intro k hk
      have hpow : (Kd : ℝ) ^ 12 = (Kd : ℝ) ^ k * (Kd : ℝ) ^ (12 - k) := by
        rw [← pow_add, Nat.add_sub_of_le hk]
      rw [hpow, ← mul_assoc, ← mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hyKd k) (by positivity)
    -- Bound 1: F difference
    have hsumF_eq : ∀ (ib ia acc : ℕ),
        checkStateLowerBoundOn.sumF s1 s2 F1 F2 ib ia acc =
          acc + ∑ j ∈ Finset.range (ia + 1),
            if j = 0 ∧ ib = 0 then 0
            else (s1 * get2D F1 j ib - s2 * get2D F2 j ib).natAbs := by
      intro ib ia
      induction ia with
      | zero =>
        intro acc
        unfold checkStateLowerBoundOn.sumF
        simp only [Nat.beq_refl, Bool.true_and, int_sub_eq, int_mul_eq, nat_add_eq]
        cases ib with
        | zero => simp [Nat.beq]
        | succ m => simp [Nat.beq]
      | succ k ih =>
        intro acc
        unfold checkStateLowerBoundOn.sumF
        dsimp only
        rw [ih]
        conv_rhs => rw [Finset.sum_range_succ]
        simp only [Nat.beq_eq, Bool.and_eq_true, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false,
          false_and, ↓reduceIte, int_sub_eq, int_mul_eq, nat_add_eq]
        ring
    have hsumFAll_eq : ∀ (ib acc : ℕ), ib ≤ 8 →
        checkStateLowerBoundOn.sumFAll s1 s2 F1 F2 ib acc =
          acc + ∑ j ∈ Finset.range (ib + 1), ∑ i ∈ Finset.range (9 - j),
            if i = 0 ∧ j = 0 then 0
            else (s1 * get2D F1 i j - s2 * get2D F2 i j).natAbs := by
      intro ib
      induction ib with
      | zero =>
        intro acc _
        unfold checkStateLowerBoundOn.sumFAll
        rw [hsumF_eq]
        simp
      | succ m ih =>
        intro acc hm
        unfold checkStateLowerBoundOn.sumFAll
        rw [ih _ (by omega), hsumF_eq]
        have h9 : Nat.sub 8 (Nat.add m 1) + 1 = 9 - (m + 1) := by
          simp only [nat_sub_eq, nat_add_eq]; omega
        rw [h9]
        conv_rhs => rw [Finset.sum_range_succ]
        simp only [nat_add_eq]
        ring
    have hF_bound : ((s1 * get2D F1 0 0 - s2 * get2D F2 0 0 : ℤ) : ℝ) * (Kd : ℝ) ^ 12 -
        ((checkStateLowerBoundOn.sumFAll s1 s2 F1 F2 8 0 : ℕ) : ℝ) * (Kd : ℝ) ^ 12 ≤
        ((s1 : ℝ) * evalPoly2D F1 a b - (s2 : ℝ) * evalPoly2D F2 a b) * (Kd : ℝ) ^ 12 := by
      rw [hsumFAll_eq 8 0 (le_refl 8), zero_add]
      have hF_exp : (s1 : ℝ) * evalPoly2D F1 a b - (s2 : ℝ) * evalPoly2D F2 a b =
          ∑ j ∈ Finset.range 9, ∑ i ∈ Finset.range (9 - j),
            ((s1 * get2D F1 i j - s2 * get2D F2 i j : ℤ) : ℝ) * a ^ i * b ^ j := by
        rw [evalPoly2D_eq_sum hF1deg, evalPoly2D_eq_sum hF2deg, Finset.mul_sum, Finset.mul_sum,
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_range] at hj
        cases hg1 : listGet? F1 j <;> cases hg2 : listGet? F2 j
        · simp [evalPoly1D, get2D, hg1, hg2]
        · rename_i r2
          have hd2' : degLe1D r2 (8 - j) := fun k hk => by
            have hz := hF2deg k j (by omega); unfold get2D at hz; rwa [hg2] at hz
          rw [evalPoly1D_eq_sum hd2', show 8 - j + 1 = 9 - j by omega]
          simp only [evalPoly1D, zero_mul, mul_zero, zero_sub, Finset.mul_sum, Finset.sum_mul,
            ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [get2D, hg1, hg2, mul_zero, zero_sub]; push_cast; ring
        · rename_i r1
          have hd1' : degLe1D r1 (8 - j) := fun k hk => by
            have hz := hF1deg k j (by omega); unfold get2D at hz; rwa [hg1] at hz
          rw [evalPoly1D_eq_sum hd1', show 8 - j + 1 = 9 - j by omega]
          simp only [evalPoly1D, zero_mul, mul_zero, sub_zero, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [get2D, hg1, hg2, mul_zero, sub_zero]; push_cast; ring
        · rename_i r1 r2
          have hd1' : degLe1D r1 (8 - j) := fun k hk => by
            have hz := hF1deg k j (by omega); unfold get2D at hz; rwa [hg1] at hz
          have hd2' : degLe1D r2 (8 - j) := fun k hk => by
            have hz := hF2deg k j (by omega); unfold get2D at hz; rwa [hg2] at hz
          rw [evalPoly1D_eq_sum hd1', evalPoly1D_eq_sum hd2', show 8 - j + 1 = 9 - j by omega]
          simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [get2D, hg1, hg2]; push_cast; ring
      rw [hF_exp]
      suffices hs : ((s1 * get2D F1 0 0 - s2 * get2D F2 0 0 : ℤ) : ℝ) -
          (∑ j ∈ Finset.range 9, ∑ i ∈ Finset.range (9 - j),
            if i = 0 ∧ j = 0 then (0 : ℝ)
            else ((s1 * get2D F1 i j - s2 * get2D F2 i j).natAbs : ℝ)) ≤
          ∑ j ∈ Finset.range 9, ∑ i ∈ Finset.range (9 - j),
            ((s1 * get2D F1 i j - s2 * get2D F2 i j : ℤ) : ℝ) * a ^ i * b ^ j by
        have hcast : ((∑ j ∈ Finset.range 9, ∑ i ∈ Finset.range (9 - j),
            if i = 0 ∧ j = 0 then 0 else (s1 * get2D F1 i j - s2 * get2D F2 i j).natAbs : ℕ) : ℝ) =
            ∑ j ∈ Finset.range 9, ∑ i ∈ Finset.range (9 - j),
              if i = 0 ∧ j = 0 then (0 : ℝ)
              else ((s1 * get2D F1 i j - s2 * get2D F2 i j).natAbs : ℝ) := by
          push_cast
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
          split_ifs <;> simp
        rw [hcast, ← sub_mul]
        exact mul_le_mul_of_nonneg_right hs (pow_nonneg hKdR.le 12)
      have hsplit : ∑ j ∈ Finset.range 9, ∑ i ∈ Finset.range (9 - j),
            ((s1 * get2D F1 i j - s2 * get2D F2 i j : ℤ) : ℝ) * a ^ i * b ^ j =
          ((s1 * get2D F1 0 0 - s2 * get2D F2 0 0 : ℤ) : ℝ) +
          ∑ j ∈ Finset.range 9, ∑ i ∈ Finset.range (9 - j),
            if i = 0 ∧ j = 0 then (0 : ℝ)
            else ((s1 * get2D F1 i j - s2 * get2D F2 i j : ℤ) : ℝ) * a ^ i * b ^ j := by
        rw [Finset.sum_range_succ' _ 8, Finset.sum_range_succ' _ 8]
        simp only [Nat.sub_zero, Finset.sum_range_succ' _ 8, pow_zero, mul_one, and_true,
          ↓reduceIte, Nat.succ_ne_zero, and_false]
        ring
      rw [hsplit]
      suffices hterms : ∑ j ∈ Finset.range 9, ∑ i ∈ Finset.range (9 - j),
            -(if i = 0 ∧ j = 0 then (0 : ℝ) else ((s1 * get2D F1 i j - s2 * get2D F2 i j).natAbs : ℝ)) ≤
          ∑ j ∈ Finset.range 9, ∑ i ∈ Finset.range (9 - j),
            if i = 0 ∧ j = 0 then (0 : ℝ)
            else ((s1 * get2D F1 i j - s2 * get2D F2 i j : ℤ) : ℝ) * a ^ i * b ^ j by
        simp only [Finset.sum_neg_distrib] at hterms; linarith
      refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => ?_
      split_ifs
      · linarith
      · have hab_pow : |a ^ i * b ^ j| ≤ 1 := by
          rw [abs_mul, abs_pow, abs_pow, abs_of_nonneg hb]
          exact mul_le_one₀ (pow_le_one₀ (abs_nonneg a) ha1) (by positivity) (pow_le_one₀ hb hb1)
        have hcn : ((s1 * get2D F1 i j - s2 * get2D F2 i j).natAbs : ℝ) =
            |((s1 * get2D F1 i j - s2 * get2D F2 i j : ℤ) : ℝ)| := by
          rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
        have := habs_term ((s1 * get2D F1 i j - s2 * get2D F2 i j : ℤ) : ℝ) (a ^ i * b ^ j) 1 hab_pow
        linarith
    -- Bound 2: sumY helper for A and B
    have hsumY_eq : ∀ (P1 P2 : Poly1DInt) (n : ℕ) (acc : ℤ),
        checkStateLowerBoundOn.sumY s1 s2 Kn Kd P1 P2 n acc =
          acc + ∑ k ∈ Finset.range n,
            ((s1 * get1D P1 k - s2 * get1D P2 k).natAbs : ℤ) * (Kn ^ k * Kd ^ (12 - k)) := by
      intro P1 P2 n
      induction n with
      | zero => intro acc; simp [checkStateLowerBoundOn.sumY]
      | succ k ih =>
        intro acc
        unfold checkStateLowerBoundOn.sumY
        rw [ih, Finset.sum_range_succ]
        simp only [int_add_eq, int_sub_eq, int_mul_eq, nat_sub_eq, intPow_eq, Int.ofNat_eq_natCast]
        ring
    have hA_bound : -((checkStateLowerBoundOn.sumY s1 s2 Kn Kd A1 A2 6 0 : ℤ) : ℝ) ≤
        ((s1 : ℝ) * (a * evalPoly1D A1 y) - (s2 : ℝ) * (a * evalPoly1D A2 y)) * (Kd : ℝ) ^ 12 := by
      rw [hsumY_eq, zero_add, evalPoly1D_eq_sum hA1deg, evalPoly1D_eq_sum hA2deg]
      have hlhs : ((s1 : ℝ) * (a * ∑ k ∈ Finset.range 6, (get1D A1 k : ℝ) * y ^ k) -
          (s2 : ℝ) * (a * ∑ k ∈ Finset.range 6, (get1D A2 k : ℝ) * y ^ k)) * (Kd : ℝ) ^ 12 =
          ∑ k ∈ Finset.range 6,
            ((s1 * get1D A1 k - s2 * get1D A2 k : ℤ) : ℝ) * (a * (y ^ k * (Kd : ℝ) ^ 12)) := by
        simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => by push_cast; ring
      rw [hlhs]
      push_cast
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun k hk => ?_
      rw [Finset.mem_range] at hk
      have hyk_nn : 0 ≤ y ^ k * (Kd : ℝ) ^ 12 := mul_nonneg (pow_nonneg hy0 k) (pow_nonneg hKdR.le 12)
      have hbd : |a * (y ^ k * (Kd : ℝ) ^ 12)| ≤ (Kn : ℝ) ^ k * (Kd : ℝ) ^ (12 - k) := by
        rw [abs_mul, abs_of_nonneg hyk_nn]
        calc |a| * (y ^ k * (Kd : ℝ) ^ 12)
            ≤ 1 * (y ^ k * (Kd : ℝ) ^ 12) := mul_le_mul_of_nonneg_right ha1 hyk_nn
          _ = y ^ k * (Kd : ℝ) ^ 12 := one_mul _
          _ ≤ (Kn : ℝ) ^ k * (Kd : ℝ) ^ (12 - k) := hy_pow_le k (by omega)
      exact habs_term _ _ _ hbd
    have hB_bound : -((checkStateLowerBoundOn.sumY s1 s2 Kn Kd B1 B2 5 0 : ℤ) : ℝ) ≤
        ((s1 : ℝ) * (b * evalPoly1D B1 y) - (s2 : ℝ) * (b * evalPoly1D B2 y)) * (Kd : ℝ) ^ 12 := by
      rw [hsumY_eq, zero_add, evalPoly1D_eq_sum hB1deg, evalPoly1D_eq_sum hB2deg]
      have hlhs : ((s1 : ℝ) * (b * ∑ k ∈ Finset.range 5, (get1D B1 k : ℝ) * y ^ k) -
          (s2 : ℝ) * (b * ∑ k ∈ Finset.range 5, (get1D B2 k : ℝ) * y ^ k)) * (Kd : ℝ) ^ 12 =
          ∑ k ∈ Finset.range 5,
            ((s1 * get1D B1 k - s2 * get1D B2 k : ℤ) : ℝ) * (b * (y ^ k * (Kd : ℝ) ^ 12)) := by
        simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => by push_cast; ring
      rw [hlhs]
      push_cast
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun k hk => ?_
      rw [Finset.mem_range] at hk
      have hyk_nn : 0 ≤ y ^ k * (Kd : ℝ) ^ 12 := mul_nonneg (pow_nonneg hy0 k) (pow_nonneg hKdR.le 12)
      have hbd : |b * (y ^ k * (Kd : ℝ) ^ 12)| ≤ (Kn : ℝ) ^ k * (Kd : ℝ) ^ (12 - k) := by
        rw [abs_of_nonneg (mul_nonneg hb hyk_nn)]
        calc b * (y ^ k * (Kd : ℝ) ^ 12)
            ≤ 1 * (y ^ k * (Kd : ℝ) ^ 12) := mul_le_mul_of_nonneg_right hb1 hyk_nn
          _ = y ^ k * (Kd : ℝ) ^ 12 := one_mul _
          _ ≤ (Kn : ℝ) ^ k * (Kd : ℝ) ^ (12 - k) := hy_pow_le k (by omega)
      exact habs_term _ _ _ hbd
    -- Bound 3: C difference (separating k = 0)
    have hsumC_eq : ∀ (n : ℕ) (acc : ℤ),
        checkStateLowerBoundOn.sumC s1 s2 C1 C2 Kn Kd n acc =
          acc + ∑ k ∈ Finset.range n,
            ((s1 * get1D C1 (k + 1) - s2 * get1D C2 (k + 1)).natAbs : ℤ) *
              (Kn ^ (k + 1) * Kd ^ (12 - (k + 1))) := by
      intro n
      induction n with
      | zero => intro acc; simp [checkStateLowerBoundOn.sumC]
      | succ k ih =>
        intro acc
        unfold checkStateLowerBoundOn.sumC
        rw [ih, Finset.sum_range_succ]
        simp only [int_add_eq, int_sub_eq, int_mul_eq, nat_add_eq, nat_sub_eq, intPow_eq,
          Int.ofNat_eq_natCast]
        ring
    have hC_bound : ((s1 * get1D C1 0 - s2 * get1D C2 0 : ℤ) : ℝ) * (Kd : ℝ) ^ 12 -
        ((checkStateLowerBoundOn.sumC s1 s2 C1 C2 Kn Kd 12 0 : ℤ) : ℝ) ≤
        ((s1 : ℝ) * evalPoly1D C1 y - (s2 : ℝ) * evalPoly1D C2 y) * (Kd : ℝ) ^ 12 := by
      rw [hsumC_eq, zero_add, evalPoly1D_eq_sum hC1deg, evalPoly1D_eq_sum hC2deg]
      have hlhs : ((s1 : ℝ) * ∑ k ∈ Finset.range 13, (get1D C1 k : ℝ) * y ^ k -
          (s2 : ℝ) * ∑ k ∈ Finset.range 13, (get1D C2 k : ℝ) * y ^ k) * (Kd : ℝ) ^ 12 =
          ((s1 * get1D C1 0 - s2 * get1D C2 0 : ℤ) : ℝ) * (Kd : ℝ) ^ 12 +
          ∑ k ∈ Finset.range 12,
            ((s1 * get1D C1 (k + 1) - s2 * get1D C2 (k + 1) : ℤ) : ℝ) * (y ^ (k + 1) * (Kd : ℝ) ^ 12) := by
        rw [Finset.sum_range_succ' _ 12, Finset.sum_range_succ' _ 12]
        simp only [pow_zero, mul_one, mul_add, sub_mul, add_mul, Finset.mul_sum, Finset.sum_mul]
        have hsub : ∑ k ∈ Finset.range 12, (s1 : ℝ) * ((get1D C1 (k + 1) : ℝ) * y ^ (k + 1)) * (Kd : ℝ) ^ 12 -
            ∑ k ∈ Finset.range 12, (s2 : ℝ) * ((get1D C2 (k + 1) : ℝ) * y ^ (k + 1)) * (Kd : ℝ) ^ 12 =
            ∑ k ∈ Finset.range 12,
              ((s1 * get1D C1 (k + 1) - s2 * get1D C2 (k + 1) : ℤ) : ℝ) * (y ^ (k + 1) * (Kd : ℝ) ^ 12) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ => by push_cast; ring
        push_cast at hsub ⊢; linarith
      rw [hlhs]
      push_cast
      rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
      refine add_le_add (le_refl _) (Finset.sum_le_sum fun k hk => ?_)
      rw [Finset.mem_range] at hk
      have hbd : |y ^ (k + 1) * (Kd : ℝ) ^ 12| ≤ (Kn : ℝ) ^ (k + 1) * (Kd : ℝ) ^ (11 - k) := by
        rw [abs_of_nonneg (mul_nonneg (pow_nonneg hy0 _) (pow_nonneg hKdR.le _))]
        simpa [show 12 - (k + 1) = 11 - k by omega] using hy_pow_le (k + 1) (by omega)
      exact habs_term _ _ _ hbd
    have herrR : ((checkStateLowerBoundOn.sumFAll s1 s2 F1 F2 8 0 : ℕ) : ℝ) * (Kd : ℝ) ^ 12 +
        ((checkStateLowerBoundOn.sumY s1 s2 Kn Kd A1 A2 6 0 : ℤ) : ℝ) +
        ((checkStateLowerBoundOn.sumY s1 s2 Kn Kd B1 B2 5 0 : ℤ) : ℝ) +
        ((checkStateLowerBoundOn.sumC s1 s2 C1 C2 Kn Kd 12 0 : ℤ) : ℝ) ≤
        (((s1 * get2D F1 0 0 - s2 * get2D F2 0 0 : ℤ) : ℝ) +
         ((s1 * get1D C1 0 - s2 * get1D C2 0 : ℤ) : ℝ)) * (Kd : ℝ) ^ 12 := by
      simp only [int_add_eq, int_sub_eq, int_mul_eq, intPow_eq, Int.ofNat_eq_natCast] at herr
      have h1 : (((checkStateLowerBoundOn.sumFAll s1 s2 F1 F2 8 0 : ℤ) * Kd ^ 12 +
          checkStateLowerBoundOn.sumY s1 s2 Kn Kd A1 A2 6 0 +
          (checkStateLowerBoundOn.sumY s1 s2 Kn Kd B1 B2 5 0 +
           checkStateLowerBoundOn.sumC s1 s2 C1 C2 Kn Kd 12 0) : ℤ) : ℝ) ≤
          ((((s1 * get2D F1 0 0 - s2 * get2D F2 0 0) + (s1 * get1D C1 0 - s2 * get1D C2 0)) * Kd ^ 12 : ℤ) : ℝ) := by
        exact_mod_cast herr
      push_cast at h1 ⊢; linarith
    linarith
  unfold evalFull
  linarith

/-! ## Section 4: 0-BnB 3-Vertex Affine Tail Soundness (`checkTail3D`, `y ≥ K`) -/

private lemma binom12_eq_choose : ∀ n k : ℕ, binom12 n k = Nat.choose n k
  | n, 0 => by simp [binom12]
  | 0, _ + 1 => rfl
  | n + 1, k + 1 => by
    simp only [binom12, Nat.choose_succ_succ, binom12_eq_choose n k, binom12_eq_choose n (k + 1),
      nat_add_eq]

private lemma foldTailEp3s_sound {K : RatQ} (hKd : 0 < K.den) :
    ∀ (es : List Ep3Spec) (C : Poly1DInt) (d : ℕ) (C_tail : Poly1DInt) (denT : ℕ),
      0 < d → degLe1D C 12 →
      foldTailEp3s C d K es = some (C_tail, denT) →
      0 < denT ∧ d ∣ denT ∧ degLe1D C_tail 12 ∧
      ∀ y : ℝ, evalRatQ K ≤ y →
        (evalPoly1D C_tail y - evalPoly1D C_tail (evalRatQ K)) / (denT : ℝ) ≤
        (evalPoly1D C y - evalPoly1D C (evalRatQ K)) / (d : ℝ) +
        (evalEp3s es y - evalEp3s es (evalRatQ K))
  | [], C, d, C_tail, denT, hd, hC, hg => by
    simp only [foldTailEp3s, Option.some.injEq, Prod.mk.injEq] at hg
    obtain ⟨rfl, rfl⟩ := hg
    exact ⟨hd, dvd_refl d, hC, fun y _ => by simp [evalEp3s]⟩
  | e :: es, C, d, C_tail, denT, hd, hC, hg => by
    unfold foldTailEp3s at hg
    by_cases hbad : (Nat.beq e.t.den 0 || Nat.beq e.wDen 0) = true
    · rw [if_pos hbad] at hg; exact absurd hg (by simp)
    · rw [if_neg hbad] at hg
      have hnb : e.t.den ≠ 0 ∧ e.wDen ≠ 0 := by
        simp only [Bool.or_eq_true, not_or] at hbad
        exact ⟨nat_ne_of_beq_ne_true hbad.1, nat_ne_of_beq_ne_true hbad.2⟩
      have het : 0 < e.t.den := by omega
      have hwd : 0 < e.wDen := by omega
      by_cases hskip : (Nat.beq e.wNum 0 || !ratLe e.t K) = true
      · rw [if_pos hskip] at hg
        obtain ⟨hdT, hdvd, hCT, hle⟩ := foldTailEp3s_sound hKd es C d C_tail denT hd hC hg
        refine ⟨hdT, hdvd, hCT, fun y hy => (hle y hy).trans ?_⟩
        simp only [evalEp3s, List.map_cons, List.sum_cons]
        simp only [Bool.or_eq_true, Bool.not_eq_true'] at hskip
        rcases hskip with hw0 | hgt
        · have hwz : e.wNum = 0 := Nat.eq_of_beq_eq_true hw0
          simp [hwz]
        · have hnotle : ¬(evalRatQ e.t ≤ evalRatQ K) := by
            rw [← ratLe_iff het hKd]; simp [hgt]
          have hKlt : evalRatQ K - evalRatQ e.t ≤ 0 := by linarith
          rw [max_eq_left hKlt]
          have hnn : 0 ≤ ((e.wNum : ℝ) / (e.wDen : ℝ)) * (max 0 (y - evalRatQ e.t)) ^ 3 :=
            mul_nonneg (by positivity) (pow_nonneg (le_max_left 0 _) 3)
          linarith
      · rw [if_neg hskip] at hg
        have htLeK : evalRatQ e.t ≤ evalRatQ K := by
          simp only [Bool.or_eq_true, Bool.not_eq_true', not_or] at hskip
          rw [← ratLe_iff het hKd]
          cases hq : ratLe e.t K
          · exact absurd hq hskip.2
          · rfl
        set td := e.t.den
        set td2 := Nat.mul td td
        set td3 := Nat.mul td2 td
        set de := Nat.mul e.wDen td3
        have hde : 0 < de := by simp only [de, td3, td2, td, nat_mul_eq]; positivity
        set g := Nat.gcd d de
        have hgpos : 0 < g := Nat.gcd_pos_of_pos_left de hd
        set sC := Nat.div de g
        set sE := Nat.div d g
        have hsCpos : 0 < sC := Nat.div_pos (Nat.le_of_dvd hde (Nat.gcd_dvd_right d de)) hgpos
        set d' := Nat.mul d sC
        have hd' : 0 < d' := Nat.mul_pos hd hsCpos
        have hd'_eq : d * sC = de * sE := by
          have h1 : g * sC = de := Nat.mul_div_cancel' (Nat.gcd_dvd_right d de)
          have h2 : g * sE = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left d de)
          have h3 : g * (d * sC) = g * (de * sE) := by
            calc g * (d * sC) = d * (g * sC) := by ring
              _ = d * de := by rw [h1]
              _ = de * (g * sE) := by rw [h2]; ring
              _ = g * (de * sE) := by ring
          exact Nat.eq_of_mul_eq_mul_left hgpos h3
        set C1 := if Nat.beq sC 1 then C else scale1D (Int.ofNat sC) C
        set fac := Int.ofNat (Nat.mul e.wNum sE)
        set tn := e.t.num
        set tn2 := Int.mul tn tn
        set tn3 := Int.mul tn2 tn
        set tdI := Int.ofNat td; set td2I := Int.ofNat td2; set td3I := Int.ofNat td3
        set C2 := addMonom1D C1 0 (Int.mul fac (Int.neg tn3))
        set C3 := addMonom1D C2 1 (Int.mul fac (Int.mul 3 (Int.mul tdI tn2)))
        set C4 := addMonom1D C3 2 (Int.mul fac (Int.mul (-3) (Int.mul td2I tn)))
        set C5 := addMonom1D C4 3 (Int.mul fac td3I)
        have hdeg5 : degLe1D C5 12 := by
          intro k hk
          dsimp only [C5, C4, C3, C2]
          rw [get1D_addMonom1D, if_neg (by omega), add_zero,
            get1D_addMonom1D, if_neg (by omega), add_zero,
            get1D_addMonom1D, if_neg (by omega), add_zero,
            get1D_addMonom1D, if_neg (by omega), add_zero]
          dsimp only [C1]
          split_ifs
          · exact hC k hk
          · rw [get1D_scale1D, hC k hk]; ring
        obtain ⟨hdT, hdvd, hCT, hle⟩ := foldTailEp3s_sound hKd es C5 d' C_tail denT hd' hdeg5 hg
        refine ⟨hdT, dvd_trans ⟨sC, rfl⟩ hdvd, hCT, fun y hy => (hle y hy).trans ?_⟩
        have hC5_ev : ∀ z : ℝ, evalPoly1D C5 z / (d' : ℝ) =
            evalPoly1D C z / (d : ℝ) + ((e.wNum : ℝ) / (e.wDen : ℝ)) * (z - evalRatQ e.t) ^ 3 := by
          intro z
          have hC1_ev : evalPoly1D C1 z = (sC : ℝ) * evalPoly1D C z := by
            dsimp only [C1]
            split_ifs with hs1
            · have := Nat.eq_of_beq_eq_true hs1; rw [this]; simp
            · rw [evalPoly1D_scale1D]; simp [Int.ofNat_eq_natCast]
          dsimp only [C5, C4, C3, C2]
          simp only [evalPoly1D_addMonom1D, hC1_ev, pow_zero, pow_one, mul_one, evalRatQ,
            fac, tn3, tn2, tn, td3I, td2I, tdI, td3, td2, td,
            int_mul_eq, int_neg_eq, nat_mul_eq, Int.ofNat_eq_natCast]
          have hdR : (d : ℝ) ≠ 0 := by positivity
          have hsCR : (sC : ℝ) ≠ 0 := by positivity
          have hwdR : (e.wDen : ℝ) ≠ 0 := by positivity
          have htdR : (e.t.den : ℝ) ≠ 0 := by positivity
          have hd'R : (d' : ℝ) = (d : ℝ) * (sC : ℝ) := by exact_mod_cast rfl
          have hcross : (d : ℝ) * (sC : ℝ) = (e.wDen : ℝ) * (e.t.den : ℝ) ^ 3 * (sE : ℝ) := by
            have : (d : ℝ) * (sC : ℝ) = (de : ℝ) * (sE : ℝ) := by exact_mod_cast hd'_eq
            rw [this]; simp only [de, td3, td2, td, nat_mul_eq]; push_cast; ring
          rw [hd'R]; push_cast
          field_simp [hdR, hsCR, hwdR, htdR]
          linear_combination -(e.wNum : ℝ) * ((e.t.den : ℝ) * z - (e.t.num : ℝ)) ^ 3 * hcross
        have hev_diff : (evalPoly1D C5 y - evalPoly1D C5 (evalRatQ K)) / (d' : ℝ) =
            (evalPoly1D C y - evalPoly1D C (evalRatQ K)) / (d : ℝ) +
            ((e.wNum : ℝ) / (e.wDen : ℝ)) * ((y - evalRatQ e.t) ^ 3 - (evalRatQ K - evalRatQ e.t) ^ 3) := by
          have h1 := hC5_ev y; have h2 := hC5_ev (evalRatQ K)
          linarith [show (evalPoly1D C5 y - evalPoly1D C5 (evalRatQ K)) / (d' : ℝ) =
            evalPoly1D C5 y / (d' : ℝ) - evalPoly1D C5 (evalRatQ K) / (d' : ℝ) by ring,
            show (evalPoly1D C y - evalPoly1D C (evalRatQ K)) / (d : ℝ) =
            evalPoly1D C y / (d : ℝ) - evalPoly1D C (evalRatQ K) / (d : ℝ) by ring]
        rw [hev_diff]
        simp only [evalEp3s, List.map_cons, List.sum_cons,
          max_eq_right (show 0 ≤ y - evalRatQ e.t by linarith),
          max_eq_right (show 0 ≤ evalRatQ K - evalRatQ e.t by linarith)]
        linarith

private abbrev tailCoeff (Kn Kd : ℤ) (P : Poly1DInt) (j : ℕ) : ℤ :=
  checkTail3D.go Kn Kd P j (Nat.sub 13 j) 0

/-- Binomial Taylor expansion for any degree `≤ 12` polynomial at `K = Kn / Kd`:
`Kd^12 * (P(K + δ) - P(K)) = ∑_{j=1}^{12} (tailCoeff Kn Kd P j) * Kd^j * δ^j`. -/
private lemma taylor12_identity {P : Poly1DInt} (hP : degLe1D P 12) (Kn : ℤ) {KdN : ℕ}
    (hKd : 0 < KdN) (δ : ℝ) :
    let K : ℝ := (Kn : ℝ) / (KdN : ℝ)
    (KdN : ℝ) ^ 12 * (evalPoly1D P (K + δ) - evalPoly1D P K) =
      ∑ j ∈ Finset.range 12,
        ((tailCoeff Kn (Int.ofNat KdN) P (j + 1) : ℤ) : ℝ) *
          (KdN : ℝ) ^ (j + 1) * δ ^ (j + 1) := by
  intro K
  have hKdR : (KdN : ℝ) ≠ 0 := by positivity
  -- Identify checkTail3D.go as sum over step ∈ range n
  have hgo : ∀ (j n : ℕ) (acc : ℤ),
      checkTail3D.go Kn (Int.ofNat KdN) P j n acc =
        acc + ∑ step ∈ Finset.range n,
          get1D P (j + step) * (Nat.choose (j + step) j : ℤ) *
            (Kn ^ step * (KdN : ℤ) ^ (12 - (j + step))) := by
    intro j n
    induction n with
    | zero => intro acc; simp [checkTail3D.go]
    | succ step ih =>
      intro acc
      unfold checkTail3D.go
      rw [ih, Finset.sum_range_succ]
      simp only [int_add_eq, int_mul_eq, nat_add_eq, nat_sub_eq, binom12_eq_choose, intPow_eq,
        Int.ofNat_eq_natCast, Nat.add_sub_cancel_left]
      ring
  have htcoeff_eq : ∀ j ∈ Finset.range 12,
      ((tailCoeff Kn (Int.ofNat KdN) P (j + 1) : ℤ) : ℝ) * (KdN : ℝ) ^ (j + 1) =
      (KdN : ℝ) ^ 12 * ∑ k ∈ Finset.range 13,
        (get1D P k : ℝ) * (Nat.choose k (j + 1) : ℝ) * K ^ (k - (j + 1)) := by
    intro j hj
    rw [Finset.mem_range] at hj
    dsimp only [tailCoeff]
    rw [hgo (j + 1) (Nat.sub 13 (j + 1)) 0, zero_add]
    have hsub13 : Nat.sub 13 (j + 1) = 12 - j := by simp only [nat_sub_eq]; omega
    rw [hsub13]
    push_cast
    rw [Finset.sum_mul, Finset.mul_sum]
    have hfilter : ∑ k ∈ Finset.range 13,
          (KdN : ℝ) ^ 12 * ((get1D P k : ℝ) * (Nat.choose k (j + 1) : ℝ) * K ^ (k - (j + 1))) =
        ∑ k ∈ (Finset.range 13).filter (fun k => j + 1 ≤ k),
          (KdN : ℝ) ^ 12 * ((get1D P k : ℝ) * (Nat.choose k (j + 1) : ℝ) * K ^ (k - (j + 1))) := by
      have hsub := Finset.filter_subset (fun k => j + 1 ≤ k) (Finset.range 13)
      rw [← Finset.sum_subset hsub]
      intro k hk hnot
      simp only [Finset.mem_filter, hk, true_and, not_le] at hnot
      simp [Nat.choose_eq_zero_of_lt hnot]
    rw [hfilter]
    refine Finset.sum_nbij' (fun step => (j + 1) + step) (fun k => k - (j + 1)) ?_ ?_ ?_ ?_ ?_
    · intro step hstep; rw [Finset.mem_range] at hstep; rw [Finset.mem_filter, Finset.mem_range]; omega
    · intro k hk; rw [Finset.mem_filter, Finset.mem_range] at hk; rw [Finset.mem_range]; omega
    · intro step _; omega
    · intro k hk; rw [Finset.mem_filter] at hk; omega
    · intro step hstep
      rw [Finset.mem_range] at hstep
      simp only [Nat.add_sub_cancel_left, K, div_pow]
      have hpow : (KdN : ℝ) ^ 12 = (KdN : ℝ) ^ step * (KdN : ℝ) ^ (12 - (j + 1 + step)) * (KdN : ℝ) ^ (j + 1) := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      rw [hpow]; field_simp [hKdR]
  rw [evalPoly1D_eq_sum hP (K + δ), evalPoly1D_eq_sum hP K]
  have hexp : ∑ k ∈ Finset.range 13, (get1D P k : ℝ) * (K + δ) ^ k =
      ∑ j ∈ Finset.range 13, (∑ k ∈ Finset.range 13,
        (get1D P k : ℝ) * (Nat.choose k j : ℝ) * K ^ (k - j)) * δ ^ j := by
    have h1 : ∑ k ∈ Finset.range 13, (get1D P k : ℝ) * (K + δ) ^ k =
        ∑ k ∈ Finset.range 13, ∑ j ∈ Finset.range 13,
          (get1D P k : ℝ) * (Nat.choose k j : ℝ) * K ^ (k - j) * δ ^ j := by
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      rw [add_comm K δ, add_pow, Finset.mul_sum]
      rw [← Finset.sum_subset (Finset.range_mono (show k + 1 ≤ 13 by omega))]
      · refine Finset.sum_congr rfl fun j _ => by ring
      · intro j _ hnot
        rw [Finset.mem_range] at hnot
        have hlt : k < j := by omega
        simp [Nat.choose_eq_zero_of_lt hlt]
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => by rw [Finset.sum_mul]
  rw [hexp, Finset.sum_range_succ' _ 12]
  simp only [Nat.choose_zero_right, Nat.cast_one, mul_one, Nat.sub_zero, pow_zero, add_sub_cancel_right]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [← mul_assoc, ← htcoeff_eq j hj]

/-- Soundness of the 0-BnB 3-vertex affine tail checker `checkTail3D`. -/
theorem checkTail3D_sound {spec : Poly3DSpec} (hok : checkTail3D spec = true) :
    ∀ a b y : ℝ, |a| + b ≤ 1 → 0 ≤ b → evalRatQ spec.K ≤ y →
      evalFull spec a b (evalRatQ spec.K) ≤ evalFull spec a b y := by
  unfold checkTail3D at hok
  by_cases hnotwf : (!checkSpecWF spec) = true
  · rw [if_pos hnotwf] at hok; exact absurd hok Bool.false_ne_true
  · rw [if_neg hnotwf] at hok
    dsimp only at hok
    have hwf : checkSpecWF spec = true := by
      cases h : checkSpecWF spec <;> simp_all
    simp only [checkSpecWF, Bool.and_eq_true, Nat.blt_eq] at hwf
    obtain ⟨⟨⟨⟨⟨⟨hdP, hKd⟩, _⟩, _⟩, hAdeg⟩, hBdeg⟩, hCdeg⟩ := hwf
    have hA0 := degLe1D_yTermsToDense hAdeg
    have hB0 := degLe1D_yTermsToDense hBdeg
    have hC0 := degLe1D_yTermsToDense hCdeg
    cases hft : foldTailEp3s (yTermsToDense spec.cTerms) spec.denP spec.K spec.ep3s with
    | none => rw [hft] at hok; exact absurd hok Bool.false_ne_true
    | some p =>
      rw [hft] at hok
      obtain ⟨C_tail, denT⟩ := p
      dsimp only at hok
      obtain ⟨hdT, hdvd, hCTdeg, hCT_le⟩ := foldTailEp3s_sound hKd spec.ep3s
        (yTermsToDense spec.cTerms) spec.denP C_tail denT hdP hC0 hft
      set scN := Nat.div denT spec.denP
      have hsc_eq : spec.denP * scN = denT := Nat.mul_div_cancel' hdvd
      set A_tail := scale1D (Int.ofNat scN) (yTermsToDense spec.aTerms)
      set B_tail := scale1D (Int.ofNat scN) (yTermsToDense spec.bTerms)
      have hATdeg : degLe1D A_tail 12 := fun k hk => by
        rw [get1D_scale1D, hA0 k (by omega)]; ring
      have hBTdeg : degLe1D B_tail 12 := fun k hk => by
        rw [get1D_scale1D, hB0 k (by omega)]; ring
      -- Extract all 12 checks from checkJ
      have hcheckJ : ∀ m : ℕ,
          checkTail3D.checkJ C_tail A_tail B_tail (tailCoeff spec.K.num (Int.ofNat spec.K.den)) m = true →
          ∀ j < m,
            let aj := tailCoeff spec.K.num (Int.ofNat spec.K.den) A_tail (j + 1)
            let bj := tailCoeff spec.K.num (Int.ofNat spec.K.den) B_tail (j + 1)
            let cj := tailCoeff spec.K.num (Int.ofNat spec.K.den) C_tail (j + 1)
            0 ≤ cj - aj ∧ 0 ≤ cj + aj ∧ 0 ≤ cj + bj := by
        intro m
        induction m with
        | zero => intro _ j hj; omega
        | succ m ih =>
          intro hm j hj
          unfold checkTail3D.checkJ at hm
          simp only [Bool.and_eq_true, intLe_iff, int_sub_eq, int_add_eq, nat_add_eq] at hm
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
          · exact ih hm.2 j hlt
          · exact ⟨hm.1.1.1, hm.1.1.2, hm.1.2⟩
      have hall := hcheckJ 12 hok
      intro a b y hab hb hy
      set K := evalRatQ spec.K
      set δ := y - K
      have hδ : 0 ≤ δ := by linarith
      have hyK : y = K + δ := by ring
      -- Convex combination of T₀ vertices (-1, 0), (1, 0), (0, 1)
      have ha1 : a + b ≤ 1 := by linarith [le_abs_self a]
      have ha2 : -a + b ≤ 1 := by linarith [neg_le_abs a]
      have hlam1 : 0 ≤ (1 - a - b) / 2 := by linarith
      have hlam2 : 0 ≤ (1 + a - b) / 2 := by linarith
      have htail_nn : 0 ≤ (a * (evalPoly1D A_tail y - evalPoly1D A_tail K) +
          b * (evalPoly1D B_tail y - evalPoly1D B_tail K) +
          (evalPoly1D C_tail y - evalPoly1D C_tail K)) / (denT : ℝ) := by
        have hdTR : (0 : ℝ) < (denT : ℝ) := by exact_mod_cast hdT
        have hKd12 : (0 : ℝ) < (spec.K.den : ℝ) ^ 12 := by positivity
        refine div_nonneg ?_ hdTR.le
        suffices hmul : 0 ≤ (spec.K.den : ℝ) ^ 12 *
            (a * (evalPoly1D A_tail (K + δ) - evalPoly1D A_tail K) +
             b * (evalPoly1D B_tail (K + δ) - evalPoly1D B_tail K) +
             (evalPoly1D C_tail (K + δ) - evalPoly1D C_tail K)) by
          rw [hyK]; nlinarith
        have hAt := taylor12_identity hATdeg spec.K.num hKd δ
        have hBt := taylor12_identity hBTdeg spec.K.num hKd δ
        have hCt := taylor12_identity hCTdeg spec.K.num hKd δ
        dsimp only at hAt hBt hCt
        have hcomb : (spec.K.den : ℝ) ^ 12 *
            (a * (evalPoly1D A_tail (K + δ) - evalPoly1D A_tail K) +
             b * (evalPoly1D B_tail (K + δ) - evalPoly1D B_tail K) +
             (evalPoly1D C_tail (K + δ) - evalPoly1D C_tail K)) =
            ∑ j ∈ Finset.range 12,
              ((tailCoeff spec.K.num (Int.ofNat spec.K.den) C_tail (j + 1) : ℝ) +
               a * (tailCoeff spec.K.num (Int.ofNat spec.K.den) A_tail (j + 1) : ℝ) +
               b * (tailCoeff spec.K.num (Int.ofNat spec.K.den) B_tail (j + 1) : ℝ)) *
              (spec.K.den : ℝ) ^ (j + 1) * δ ^ (j + 1) := by
          have h1 : (spec.K.den : ℝ) ^ 12 *
              (a * (evalPoly1D A_tail (K + δ) - evalPoly1D A_tail K) +
               b * (evalPoly1D B_tail (K + δ) - evalPoly1D B_tail K) +
               (evalPoly1D C_tail (K + δ) - evalPoly1D C_tail K)) =
              a * ((spec.K.den : ℝ) ^ 12 * (evalPoly1D A_tail (K + δ) - evalPoly1D A_tail K)) +
              b * ((spec.K.den : ℝ) ^ 12 * (evalPoly1D B_tail (K + δ) - evalPoly1D B_tail K)) +
              ((spec.K.den : ℝ) ^ 12 * (evalPoly1D C_tail (K + δ) - evalPoly1D C_tail K)) := by ring
          have hKdef : K = (spec.K.num : ℝ) / (spec.K.den : ℝ) := rfl
          rw [h1, hKdef, hAt, hBt, hCt, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [hcomb]
        refine Finset.sum_nonneg fun j hj => ?_
        rw [Finset.mem_range] at hj
        obtain ⟨h1, h2, h3⟩ := hall j hj
        have h1r : (0 : ℝ) ≤ (tailCoeff spec.K.num (Int.ofNat spec.K.den) C_tail (j + 1) : ℝ) -
            (tailCoeff spec.K.num (Int.ofNat spec.K.den) A_tail (j + 1) : ℝ) := by exact_mod_cast h1
        have h2r : (0 : ℝ) ≤ (tailCoeff spec.K.num (Int.ofNat spec.K.den) C_tail (j + 1) : ℝ) +
            (tailCoeff spec.K.num (Int.ofNat spec.K.den) A_tail (j + 1) : ℝ) := by exact_mod_cast h2
        have h3r : (0 : ℝ) ≤ (tailCoeff spec.K.num (Int.ofNat spec.K.den) C_tail (j + 1) : ℝ) +
            (tailCoeff spec.K.num (Int.ofNat spec.K.den) B_tail (j + 1) : ℝ) := by exact_mod_cast h3
        have haff : 0 ≤ (tailCoeff spec.K.num (Int.ofNat spec.K.den) C_tail (j + 1) : ℝ) +
            a * (tailCoeff spec.K.num (Int.ofNat spec.K.den) A_tail (j + 1) : ℝ) +
            b * (tailCoeff spec.K.num (Int.ofNat spec.K.den) B_tail (j + 1) : ℝ) := by
          have hid : (tailCoeff spec.K.num (Int.ofNat spec.K.den) C_tail (j + 1) : ℝ) +
              a * (tailCoeff spec.K.num (Int.ofNat spec.K.den) A_tail (j + 1) : ℝ) +
              b * (tailCoeff spec.K.num (Int.ofNat spec.K.den) B_tail (j + 1) : ℝ) =
              ((1 - a - b) / 2) * ((tailCoeff spec.K.num (Int.ofNat spec.K.den) C_tail (j + 1) : ℝ) -
                (tailCoeff spec.K.num (Int.ofNat spec.K.den) A_tail (j + 1) : ℝ)) +
              ((1 + a - b) / 2) * ((tailCoeff spec.K.num (Int.ofNat spec.K.den) C_tail (j + 1) : ℝ) +
                (tailCoeff spec.K.num (Int.ofNat spec.K.den) A_tail (j + 1) : ℝ)) +
              b * ((tailCoeff spec.K.num (Int.ofNat spec.K.den) C_tail (j + 1) : ℝ) +
                (tailCoeff spec.K.num (Int.ofNat spec.K.den) B_tail (j + 1) : ℝ)) := by ring
          rw [hid]; positivity
        positivity
      -- Relate A_tail / denT = A0 / denP and B_tail / denT = B0 / denP
      have hAB_eq : (a * (evalPoly1D A_tail y - evalPoly1D A_tail K) +
          b * (evalPoly1D B_tail y - evalPoly1D B_tail K)) / (denT : ℝ) =
          (a * (evalYTerms spec.aTerms y - evalYTerms spec.aTerms K) +
           b * (evalYTerms spec.bTerms y - evalYTerms spec.bTerms K)) / (spec.denP : ℝ) := by
        simp only [A_tail, B_tail, evalPoly1D_scale1D, evalPoly1D_yTermsToDense]
        have hdPR : (spec.denP : ℝ) ≠ 0 := by positivity
        have hscR : (scN : ℝ) ≠ 0 := by
          have : 0 < scN := by
            by_contra h0; push Not at h0
            have : scN = 0 := by omega
            rw [this, mul_zero] at hsc_eq; omega
          positivity
        have hdTR : (denT : ℝ) = (spec.denP : ℝ) * (scN : ℝ) := by exact_mod_cast hsc_eq.symm
        rw [hdTR]; simp only [Int.ofNat_eq_natCast]; push_cast; field_simp [hdPR, hscR]
      have hC_diff := hCT_le y hy
      rw [evalPoly1D_yTermsToDense, evalPoly1D_yTermsToDense] at hC_diff
      unfold evalFull
      linarith [show (evalFTerms spec.fTerms a b + a * evalYTerms spec.aTerms y +
          b * evalYTerms spec.bTerms y + evalYTerms spec.cTerms y) / (spec.denP : ℝ) -
          (evalFTerms spec.fTerms a b + a * evalYTerms spec.aTerms K +
          b * evalYTerms spec.bTerms K + evalYTerms spec.cTerms K) / (spec.denP : ℝ) =
          (a * (evalYTerms spec.aTerms y - evalYTerms spec.aTerms K) +
           b * (evalYTerms spec.bTerms y - evalYTerms spec.bTerms K)) / (spec.denP : ℝ) +
          (evalYTerms spec.cTerms y - evalYTerms spec.cTerms K) / (spec.denP : ℝ) by ring,
          show (a * (evalPoly1D A_tail y - evalPoly1D A_tail K) +
            b * (evalPoly1D B_tail y - evalPoly1D B_tail K) +
            (evalPoly1D C_tail y - evalPoly1D C_tail K)) / (denT : ℝ) =
            (a * (evalPoly1D A_tail y - evalPoly1D A_tail K) +
             b * (evalPoly1D B_tail y - evalPoly1D B_tail K)) / (denT : ℝ) +
            (evalPoly1D C_tail y - evalPoly1D C_tail K) / (denT : ℝ) by ring]

/-! ## Section 5: Master Soundness Theorems (`checkPanel3D_sound`, `poly3D_cert_sound`) -/

/-- Soundness of `checkPanel3D` on `T₀ × [panel.ya, panel.yb]`. -/
theorem checkPanel3D_sound {spec : Poly3DSpec} {panel : PanelCert3D}
    (hok : checkPanel3D spec panel = true) :
    ∀ a b y : ℝ, |a| + b ≤ 1 → 0 ≤ b → evalRatQ panel.ya ≤ y → y ≤ evalRatQ panel.yb →
      0 ≤ evalFull spec a b y := by
  unfold checkPanel3D at hok
  simp only [Bool.and_eq_true, Nat.blt_eq, intLe_iff] at hok
  obtain ⟨⟨⟨⟨⟨hya, hyb⟩, hya0⟩, _⟩, hlb⟩, htree⟩ := hok
  obtain ⟨_, hwfT, hle⟩ := checkStateLowerBoundOn_sound hlb
  intro a b y hab hb hy1 hy2
  have hy0 : 0 ≤ y := by
    have : (0 : ℝ) ≤ evalRatQ panel.ya := div_nonneg (by exact_mod_cast hya0) (by positivity)
    linarith
  have h1 := checkSplitTree_sound hwfT panel.tree baseLines panel.ya panel.yb hya hyb htree
    a b y (inBase_halfplanes hab hb) hy1 hy2
  exact h1.trans (hle a b y hab hb hy0 hy2)

/-- **Master `Poly3D` soundness theorem**: if `checkPoly3D spec cert = true`, then
`evalFull spec a b y ≥ 0` on ALL of `T₀ × [0, ∞)` (`|a| + b ≤ 1`, `0 ≤ b`, `0 ≤ y`). -/
theorem poly3D_cert_sound {spec : Poly3DSpec} {cert : Poly3DCert}
    (hok : checkPoly3D spec cert = true) :
    ∀ a b y : ℝ, |a| + b ≤ 1 → 0 ≤ b → 0 ≤ y → 0 ≤ evalFull spec a b y := by
  unfold checkPoly3D at hok
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨hlb, htail⟩, htree⟩ := hok
  obtain ⟨hwf, hwfT, hle⟩ := checkStateLowerBoundOn_sound hlb
  have hKd : 0 < spec.K.den := by
    simp only [checkSpecWF, Bool.and_eq_true, Nat.blt_eq] at hwf
    exact hwf.1.1.1.1.1.2
  have hK0 : 0 ≤ evalRatQ spec.K := by
    simp only [checkSpecWF, Bool.and_eq_true, intLe_iff] at hwf
    exact div_nonneg (by exact_mod_cast hwf.1.1.1.1.2) (by positivity)
  have hzero : evalRatQ ⟨0, 1⟩ = 0 := by simp [evalRatQ]
  intro a b y hab hb hy0
  rcases le_total y (evalRatQ spec.K) with hyK | hKy
  · have h1 := checkSplitTree_sound hwfT cert.tree baseLines ⟨0, 1⟩ spec.K (by norm_num) hKd htree
      a b y (inBase_halfplanes hab hb) (by rw [hzero]; exact hy0) hyK
    exact h1.trans (hle a b y hab hb hy0 hyK)
  · have h1 := checkSplitTree_sound hwfT cert.tree baseLines ⟨0, 1⟩ spec.K (by norm_num) hKd htree
      a b (evalRatQ spec.K) (inBase_halfplanes hab hb) (by rw [hzero]; exact hK0) (le_refl _)
    have h2 := hle a b (evalRatQ spec.K) hab hb hK0 (le_refl _)
    have h3 := checkTail3D_sound htail a b y hab hb hKy
    linarith

end YuQ9.Cert.Poly3D
/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/
/-!
# `YuQ9.Ell.PolySOSEval`: Pure-Kernel Exact 4D Polynomial SOS & 1D Bernstein Checker

Pure Lean 4 `Init` only (ZERO Mathlib imports) so all certificate checks run at full GMP speed
under `decide +kernel`.

Provides:
1. Strict call-by-value helpers (`withNat`, `withInt`, `withIntTree`) and fixed-depth binary trie
   `IntTree d` (`2^d` `Int` leaves, `O(d)` eager updates, zero thunk accumulation).
2. Exact Macaulay simplex encoding `encode4 : Nat → Nat → Nat → Nat → Nat` and `chooseNat`.
3. Generic arbitrary-degree 1D exact integer Bernstein nonnegativity checker (`BTree`, `monToBern`,
   `dcLeft`, `dcRight`, `polySubAffine`, `checkPolyNonneg01`, `checkPolyNonnegIcc`), reused by
   `SqrtIdealSOSEval` and `Claim4ScalarEval`.
4. Exact 4D polynomial SOS kernel verifier `checkPolySOSCert`:
   - verifies 4 corner bounds `P(0,0) ≤ 0, P(0,1) ≤ 0, P(1,0) ≤ 0, P(1,1) ≤ 1`,
   - verifies exact diagonally-dominant residual blocks `R_k` and `C_k C_k^T` Gram decompositions,
   - verifies the exact integer polynomial identity
     `lhsScale * rDen * pDen * Δ_r P = ∑_k EvenPart(g_k * (cScale * C_k C_k^T + rScale * R_k))`
     across all monomials via `IntTree`.
5. Exact 1D Legendre-dual upper bound verifier `checkPolyU1D`:
   certifies `∀ α ∈ [0, 1], (1 - τ) α - P(1 - μ, α) ≤ U_cert`.
-/

namespace YuQ9.Ell.PolySOSEval

/-! ## 1. Strict Call-by-Value Helpers and Exact Integer Predicates -/

/-- Force Lean's kernel reducer to evaluate `n : Nat` to a GMP literal before passing it to `k`. -/
def withNat {α : Type} (n : Nat) (k : Nat → α) : α :=
  match n with
  | 0 => k 0
  | m + 1 => k (Nat.succ m)

theorem withNat_eq {α : Type} (n : Nat) (k : Nat → α) : withNat n k = k n := by
  cases n <;> rfl

/-- Force Lean's kernel reducer to evaluate `z : Int` to a GMP literal before passing it to `k`. -/
def withInt {α : Type} (z : Int) (k : Int → α) : α :=
  match z with
  | Int.ofNat n => withNat n fun m => k (Int.ofNat m)
  | Int.negSucc n => withNat n fun m => k (Int.negSucc m)

theorem withInt_eq {α : Type} (z : Int) (k : Int → α) : withInt z k = k z := by
  cases z with
  | ofNat n => exact withNat_eq n (fun m => k (Int.ofNat m))
  | negSucc n => exact withNat_eq n (fun m => k (Int.negSucc m))

/-- Short-circuiting Boolean conjunction. -/
def band (a b : Bool) : Bool :=
  Bool.casesOn (motive := fun _ => Bool) a false (Bool.casesOn (motive := fun _ => Bool) b false true)

/-- Exact integer nonnegativity test (`0 ≤ z`). -/
def intNonneg (z : Int) : Bool :=
  match z with
  | Int.ofNat _ => true
  | Int.negSucc _ => false

/-- Exact integer positivity test (`0 < z`). -/
def intPos (z : Int) : Bool :=
  match z with
  | Int.ofNat (_ + 1) => true
  | _ => false

/-- Exact integer `a ≤ b`. -/
def intLe (a b : Int) : Bool := intNonneg (b - a)

/-- Exact integer `a < b`. -/
def intLt (a b : Int) : Bool := intPos (b - a)

/-- Exact integer equality. -/
def intEq (a b : Int) : Bool :=
  match a, b with
  | Int.ofNat m, Int.ofNat n => Nat.beq m n
  | Int.negSucc m, Int.negSucc n => Nat.beq m n
  | _, _ => false

/-- Exact integer absolute value (as `Int`). -/
def intAbs (z : Int) : Int :=
  match z with
  | Int.ofNat n => Int.ofNat n
  | Int.negSucc n => Int.ofNat (n + 1)

/-- Exact `2^k` as `Int`. -/
def pow2Int (k : Nat) : Int :=
  Int.ofNat (Nat.shiftLeft 1 k)

/-- Exact integer power `x ^ k` with strict accumulation. -/
def intPowAux (x : Int) : Nat → Int → Int
  | 0, acc => acc
  | k + 1, acc => withInt (acc * x) (intPowAux x k)

def intPow (x : Int) (k : Nat) : Int :=
  intPowAux x k 1

/-- Exact binomial coefficient `C(n, k)` for small `n`. -/
def chooseNat : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => chooseNat n k + chooseNat n (k + 1)

/-- Strict integer dot product of two lists (stops at the shorter list, treating missing tail entries as `0`). -/
def dotAux : List Int → List Int → Int → Int
  | x :: xs, y :: ys, acc => withInt (acc + x * y) (dotAux xs ys)
  | _, _, acc => acc

def dot (a b : List Int) : Int :=
  dotAux a b 0

/-! ## 2. Fixed-Depth Binary Trie `IntTree d` -/

/-- Complete binary tree of depth `d` storing `2^d` `Int` leaves (O(d) exact coefficient accumulator). -/
inductive IntTree : Nat → Type where
  | leaf : Int → IntTree 0
  | node : {d : Nat} → IntTree d → IntTree d → IntTree (d + 1)

/-- Force WHNF on the top constructor (and leaf integer) of an `IntTree`. -/
def withIntTree {d : Nat} {α : Type} (t : IntTree d) (k : IntTree d → α) : α :=
  match d, t with
  | 0, .leaf v => withInt v fun v' => k (.leaf v')
  | _ + 1, .node l r => k (.node l r)

theorem withIntTree_eq {d : Nat} {α : Type} (t : IntTree d) (k : IntTree d → α) :
    withIntTree t k = k t := by
  cases t with
  | leaf v => exact withInt_eq v (fun v' => k (.leaf v'))
  | node l r => rfl

/-- All-zero `IntTree` of depth `d`. -/
def IntTree.zero : (d : Nat) → IntTree d
  | 0 => .leaf 0
  | d + 1 =>
    let z := IntTree.zero d
    .node z z

/-- Eagerly add `delta` to leaf `idx` (bits read LSB-first). -/
def IntTree.addAtAux : {d : Nat} → Nat → Int → IntTree d → IntTree d
  | 0, _, delta, .leaf v => withInt (v + delta) .leaf
  | _ + 1, idx, delta, .node l r =>
    if Nat.beq (Nat.mod idx 2) 0 then
      withIntTree (IntTree.addAtAux (Nat.div idx 2) delta l) fun l' => .node l' r
    else
      withIntTree (IntTree.addAtAux (Nat.div idx 2) delta r) fun r' => .node l r'

/-- Bounds-checked update `(t, ok) ↦ (t + delta · e_idx, ok ∧ idx < 2^d)`. -/
def IntTree.addChecked {d : Nat} (idx : Nat) (delta : Int) (st : IntTree d × Bool) :
    IntTree d × Bool :=
  if !st.2 then st
  else if intEq delta 0 then st
  else
    withNat idx fun i =>
    withInt delta fun dv =>
      if Nat.blt i (Nat.shiftLeft 1 d) then
        withIntTree (IntTree.addAtAux i dv st.1) fun t' => (t', true)
      else
        (st.1, false)

/-- Check that every leaf of `t` equals `0`. -/
def IntTree.allZero : {d : Nat} → IntTree d → Bool
  | 0, .leaf v => intEq v 0
  | _ + 1, .node l r => band (IntTree.allZero l) (IntTree.allZero r)

/-! ## 3. Exact Macaulay Simplex Encoding `encode4` -/

/-- Exact injective Macaulay encoding `ℕ⁴ ↪ ℕ`:
`C(a+b+c+d+3, 4) + C(b+c+d+2, 3) + C(c+d+1, 2) + d`.
Maps total degree `≤ 8` into `< 495 < 2^9`, `≤ 10` into `< 1001 < 2^10`, `≤ 12` into `< 1820 < 2^11`. -/
def encode4 (a b c d : Nat) : Nat :=
  let s1 := d
  let s2 := c + s1
  let s3 := b + s2
  let s4 := a + s3
  (s4 * (s4 + 1) * (s4 + 2) * (s4 + 3)) / 24 +
  (s3 * (s3 + 1) * (s3 + 2)) / 6 +
  (s2 * (s2 + 1)) / 2 + s1

/-! ## 4. Generic 1D Exact Integer Polynomial & Bernstein Checker -/

/-- Binary subdivision tree for 1D de Casteljau Bernstein certification on `[0, 1]`. -/
inductive BTree where
  | leaf : BTree
  | split : BTree → BTree → BTree
  deriving Repr, DecidableEq

/-- Add two univariate integer polynomials (LSB-first: `[a₀, a₁, ...]`). -/
def polyAdd : List Int → List Int → List Int
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys => withInt (x + y) fun s => s :: polyAdd xs ys

/-- Scale a univariate integer polynomial by `c`. -/
def polyScale (c : Int) : List Int → List Int
  | [] => []
  | x :: xs => withInt (c * x) fun s => s :: polyScale c xs

/-- Multiply a univariate integer polynomial `p(t)` by `(c0 + c1 * t)`. -/
def polyMulLin (c0 c1 : Int) (p : List Int) : List Int :=
  polyAdd (polyScale c0 p) (0 :: polyScale c1 p)

/-- Exact affine substitution `x = (lo + span * t) / den` scaled by `den^(p.length - 1)`:
returns the integer monomial coefficients of `den^(p.length - 1) * p((lo + span * t) / den)`. -/
def polySubAffine (lo span den : Int) : List Int → List Int
  | [] => []
  | [c] => [c]
  | c :: rest =>
    polyAdd [withInt (intPow den rest.length * c) id]
      (polyMulLin lo span (polySubAffine lo span den rest))

/-- `lcm_{0 ≤ k ≤ d} C(d, k)`. -/
def lcmChooseAux (d : Nat) : Nat → Nat → Nat
  | 0, acc => acc
  | k + 1, acc => lcmChooseAux d k (Nat.lcm acc (chooseNat d (k + 1)))

def lcmChoose (d : Nat) : Nat :=
  lcmChooseAux d d 1

/-- Compute `∑_{k=0}^j C(j, k) * w_k` where `w` holds `[(L / C(d, k)) * a_k]`. -/
def bernEntryAux (j : Nat) : Nat → List Int → Int → Int
  | _, [], acc => acc
  | k, wk :: rest, acc =>
    if Nat.blt j k then acc
    else withInt (acc + Int.ofNat (chooseNat j k) * wk) (bernEntryAux j (k + 1) rest)

/-- Scale monomial coefficients `a_k ↦ (L / C(d, k)) * a_k`. -/
def scaleMonForBern (d L : Nat) : Nat → List Int → List Int
  | _, [] => []
  | k, ak :: rest =>
    withInt (Int.ofNat (L / chooseNat d k) * ak) fun wk =>
      wk :: scaleMonForBern d L (k + 1) rest

def monToBernRows (w : List Int) : Nat → Nat → List Int
  | _, 0 => []
  | j, n + 1 => bernEntryAux j 0 w 0 :: monToBernRows w (j + 1) n

/-- Exact degree-`d` (`d = a.length - 1`) monomial-to-Bernstein conversion scaled by `lcmChoose d`. -/
def monToBern (a : List Int) : List Int :=
  match a with
  | [] => []
  | _ :: rest =>
    let d := rest.length
    let L := lcmChoose d
    let w := scaleMonForBern d L 0 a
    monToBernRows w 0 (d + 1)

/-- One de Casteljau pairwise sum step: `[b₀, b₁, ..., b_n] ↦ [b₀+b₁, b₁+b₂, ..., b_{n-1}+b_n]`. -/
def dcStep : List Int → List Int
  | a :: b :: rest => withInt (a + b) fun s => s :: dcStep (b :: rest)
  | _ => []

/-- Left-half de Casteljau Bernstein vector scaled by `2^d`. -/
def dcLeftGo : Nat → List Int → List Int
  | 0, b => match b with | a :: _ => [a] | [] => []
  | k + 1, b =>
    match b with
    | a :: _ => withInt (pow2Int (k + 1) * a) fun h => h :: dcLeftGo k (dcStep b)
    | [] => []

def dcLeft (b : List Int) : List Int :=
  match b with
  | [] => []
  | _ :: rest => dcLeftGo rest.length b

/-- Right-half de Casteljau Bernstein vector scaled by `2^d`. -/
def dcRight (b : List Int) : List Int :=
  (dcLeft b.reverse).reverse

/-- Check that all integers in a list are nonnegative. -/
def allIntNonneg : List Int → Bool
  | [] => true
  | x :: xs => band (intNonneg x) (allIntNonneg xs)

/-- Force WHNF on every integer element of a list. -/
def withIntList {α : Type} : List Int → (List Int → α) → α
  | [], k => k []
  | x :: xs, k => withInt x fun x' => withIntList xs fun xs' => k (x' :: xs')

theorem withIntList_eq {α : Type} (xs : List Int) (k : List Int → α) :
    withIntList xs k = k xs := by
  induction xs generalizing k with
  | nil => rfl
  | cons x xs ih =>
    simp only [withIntList, withInt_eq]
    exact ih (fun xs' => k (x :: xs'))

/-- Check that a Bernstein coefficient list `b` is nonnegative on `[0, 1]` using subdivision tree `tr`. -/
def checkBTree (b : List Int) : BTree → Bool
  | .leaf => allIntNonneg b
  | .split l r =>
    withIntList (dcLeft b) fun bl =>
      band (checkBTree bl l) (withIntList (dcRight b) fun br => checkBTree br r)

/-- Certify `∑ a_k t^k ≥ 0` for all `t ∈ [0, 1]` via `monToBern` + `BTree`. -/
def checkPolyNonneg01 (a : List Int) (tr : BTree) : Bool :=
  withIntList (monToBern a) fun b => checkBTree b tr

/-- Certify `∑ a_k x^k ≥ 0` for all `x ∈ [lo / den, hi / den]` (`den > 0`). -/
def checkPolyNonnegIcc (lo hi : Int) (den : Nat) (a : List Int) (tr : BTree) : Bool :=
  band (Nat.blt 0 den)
    (withIntList (polySubAffine lo (hi - lo) (Int.ofNat den) a) fun sub =>
      checkPolyNonneg01 sub tr)

/-! ## 5. Exact 4D Polynomial SOS Checker (`PolySOSCert`) -/

/-- A 4D monomial `x^ix y^iy H^iH K^iK` in centered coordinates `x = 2a-1, y = 2b-1, H = 2h, K = 2k`. -/
abbrev Mon4 := Nat × Nat × Nat × Nat

/-- The 8 nonnegative linear domain forms on `a ± h, b ± k ∈ [0, 1]`. -/
inductive Lin4 where
  | xpH   -- 1 + x + H = 2(a + h) >= 0
  | xmH   -- 1 - x - H = 2(1 - a - h) >= 0
  | xpNH  -- 1 + x - H = 2(a - h) >= 0
  | xmNH  -- 1 - x + H = 2(1 - a + h) >= 0
  | ypK   -- 1 + y + K = 2(b + k) >= 0
  | ymK   -- 1 - y - K = 2(1 - b - k) >= 0
  | ypNK  -- 1 + y - K = 2(b - k) >= 0
  | ymNK  -- 1 - y + K = 2(1 - b + k) >= 0
  deriving Repr, DecidableEq

/-- Sparse representation of a `Lin4` form as `(Mon4, Int)` terms. -/
def lin4Terms : Lin4 → List (Mon4 × Int)
  | .xpH  => [((0, 0, 0, 0), 1), ((1, 0, 0, 0),  1), ((0, 0, 1, 0),  1)]
  | .xmH  => [((0, 0, 0, 0), 1), ((1, 0, 0, 0), -1), ((0, 0, 1, 0), -1)]
  | .xpNH => [((0, 0, 0, 0), 1), ((1, 0, 0, 0),  1), ((0, 0, 1, 0), -1)]
  | .xmNH => [((0, 0, 0, 0), 1), ((1, 0, 0, 0), -1), ((0, 0, 1, 0),  1)]
  | .ypK  => [((0, 0, 0, 0), 1), ((0, 1, 0, 0),  1), ((0, 0, 0, 1),  1)]
  | .ymK  => [((0, 0, 0, 0), 1), ((0, 1, 0, 0), -1), ((0, 0, 0, 1), -1)]
  | .ypNK => [((0, 0, 0, 0), 1), ((0, 1, 0, 0),  1), ((0, 0, 0, 1), -1)]
  | .ymNK => [((0, 0, 0, 0), 1), ((0, 1, 0, 0), -1), ((0, 0, 0, 1),  1)]

/-- Multiply two sparse 4D integer polynomials (without merging; multipliers have ≤ 9 terms). -/
def mulMon4 (m1 m2 : Mon4) : Mon4 :=
  (m1.1 + m2.1, m1.2.1 + m2.2.1, m1.2.2.1 + m2.2.2.1, m1.2.2.2 + m2.2.2.2)

/-- Insert/merge a single `(Mon4, Int)` term into a sparse 4D polynomial, dropping exact zeros. -/
def addTermSparse4 (m : Mon4) (c : Int) : List (Mon4 × Int) → List (Mon4 × Int)
  | [] => if intEq c 0 then [] else [(m, c)]
  | (m', c') :: rest =>
    if m == m' then
      let s := c + c'
      if intEq s 0 then rest else (m', s) :: rest
    else (m', c') :: addTermSparse4 m c rest

def mulSparse4 (p q : List (Mon4 × Int)) : List (Mon4 × Int) :=
  p.foldl (fun acc (m1, c1) =>
    q.foldl (fun acc2 (m2, c2) =>
      addTermSparse4 (mulMon4 m1 m2) (c1 * c2) acc2) acc) []

/-- Expand a list of `Lin4` factors into a sparse 4D polynomial. -/
def expandLin4Prod : List Lin4 → List (Mon4 × Int)
  | [] => [((0, 0, 0, 0), 1)]
  | l :: ls => mulSparse4 (lin4Terms l) (expandLin4Prod ls)

/-- One SOS Gram block `g_k · (cScale · v_k^T (C_k C_k^T) v_k + rScale · v_k^T R_k v_k)`
averaged over `(H, K) ↦ (-H, -K)` (keeping only even `iH + iK` monomials). -/
structure PolySOSBlock where
  mult : List Lin4
  basis : List Mon4
  cScale : Int
  cRows : List (List Int)
  rScale : Int
  rDiag : List Int
  rOff : List (Nat × Nat × Int)
  deriving Repr

/-- Complete exact 4D Polynomial SOS certificate for `P(a, b) = (1 / pDen) ∑ c (2a-1)^i (2b-1)^j`. -/
structure PolySOSCert where
  depth : Nat
  rNum : Int
  rDen : Nat
  pDen : Nat
  lhsScale : Nat
  pTerms : List (Nat × Nat × Int)
  blocks : List PolySOSBlock
  deriving Repr

/-! ### Diagonal Dominance Check for Sparse Symmetric `R` -/

def rowAbsSum (i : Nat) : List (Nat × Nat × Int) → Int → Int
  | [], acc => acc
  | (a, b, v) :: rest, acc =>
    if Bool.or (Nat.beq a i) (Nat.beq b i) then
      withInt (acc + intAbs v) (rowAbsSum i rest)
    else
      rowAbsSum i rest acc

def checkOffBounds (m : Nat) : List (Nat × Nat × Int) → Bool
  | [] => true
  | (i, j, _) :: rest =>
    band (band (Nat.blt i j) (Nat.blt j m)) (checkOffBounds m rest)

def checkDiagDomRows (rOff : List (Nat × Nat × Int)) : Nat → List Int → Bool
  | _, [] => true
  | i, d :: ds =>
    band (intLe (rowAbsSum i rOff 0) d) (checkDiagDomRows rOff (i + 1) ds)

def checkDiagDom (rDiag : List Int) (rOff : List (Nat × Nat × Int)) : Bool :=
  band (checkOffBounds rDiag.length rOff) (checkDiagDomRows rOff 0 rDiag)

/-! ### Accumulating `lhsScale * rDen * pDen * Δ_r P` into `IntTree` -/

/-- Add `coeff * EvenPart(multPoly * mon)` into `IntTree d` (with sign `+1` or `-1` baked into `coeff`). -/
def addEvenMultMon {d : Nat} (multPoly : List (Mon4 × Int)) (mon : Mon4) (coeff : Int)
    (st : IntTree d × Bool) : IntTree d × Bool :=
  if intEq coeff 0 then st
  else
    withInt coeff fun c =>
      multPoly.foldl (fun acc (mm, mc) =>
        let m := mulMon4 mon mm
        if Nat.beq (Nat.mod (m.2.2.1 + m.2.2.2) 2) 0 then
          IntTree.addChecked (encode4 m.1 m.2.1 m.2.2.1 m.2.2.2) (c * mc) acc
        else acc) st

/-- Accumulate `lhsScale * rDen * pDen * Δ_r (c * x^i y^j)` into `IntTree d` using the exact
even/odd binomial expansion (where `(p, q) = (0, 0)` cancels identically!). -/
def addDeltaTermQ {d : Nat} (rNum rDen c_scaled : Int) (i j p : Nat) :
    Nat → IntTree d × Bool → IntTree d × Bool
  | 0, st =>
    -- q = 0: only if p is even and p >= 2
    if Bool.and (Nat.beq (Nat.mod p 2) 0) (Nat.blt 0 p) then
      let w := c_scaled * rDen * Int.ofNat (chooseNat i p)
      IntTree.addChecked (encode4 (i - p) j p 0) w st
    else st
  | q + 1, st =>
    let q' := q + 1
    let st1 := addDeltaTermQ rNum rDen c_scaled i j p q st
    let pOdd := Nat.beq (Nat.mod p 2) 1
    let qOdd := Nat.beq (Nat.mod q' 2) 1
    if Bool.and (!pOdd) (!qOdd) then
      let w := c_scaled * rDen * Int.ofNat (chooseNat i p * chooseNat j q')
      IntTree.addChecked (encode4 (i - p) (j - q') p q') w st1
    else if Bool.and pOdd qOdd then
      let w := c_scaled * rNum * Int.ofNat (chooseNat i p * chooseNat j q')
      IntTree.addChecked (encode4 (i - p) (j - q') p q') w st1
    else st1

def addDeltaTermP {d : Nat} (rNum rDen c_scaled : Int) (i j : Nat) :
    Nat → IntTree d × Bool → IntTree d × Bool
  | 0, st => addDeltaTermQ rNum rDen c_scaled i j 0 j st
  | p + 1, st =>
    let st1 := addDeltaTermP rNum rDen c_scaled i j p st
    addDeltaTermQ rNum rDen c_scaled i j (p + 1) j st1

def addLhsDelta {d : Nat} (rNum : Int) (rDen lhsScale : Nat) (pTerms : List (Nat × Nat × Int))
    (st : IntTree d × Bool) : IntTree d × Bool :=
  let rDenI := Int.ofNat rDen
  let scaleI := Int.ofNat lhsScale
  pTerms.foldl (fun acc (i, j, c) =>
    withInt (scaleI * c) fun cs => addDeltaTermP rNum rDenI cs i j i acc) st

/-! ### Subtracting SOS Blocks `EvenPart(g_k * (cScale * C C^T + rScale * R))` -/

def subCCTInner {d : Nat} (multPoly : List (Mon4 × Int)) (cScale : Int)
    (rowI : List Int) (monI : Mon4) :
    List (List Int) → List Mon4 → IntTree d × Bool → IntTree d × Bool
  | rowJ :: rs, monJ :: ms, st =>
    let prod := withInt (dot rowI rowJ) fun dp =>
      withInt (-(2 * cScale * dp)) id
    let st1 := addEvenMultMon multPoly (mulMon4 monI monJ) prod st
    subCCTInner multPoly cScale rowI monI rs ms st1
  | _, _, st => st

def subCCTAndDiag {d : Nat} (multPoly : List (Mon4 × Int)) (cScale rScale : Int) :
    List (List Int) → List Int → List Mon4 → IntTree d × Bool → IntTree d × Bool
  | rowI :: rs, dI :: ds, monI :: ms, st =>
    let diagCoeff := withInt (dot rowI rowI) fun dp =>
      withInt (-(cScale * dp + rScale * dI)) id
    let st1 := addEvenMultMon multPoly (mulMon4 monI monI) diagCoeff st
    let st2 := subCCTInner multPoly cScale rowI monI rs ms st1
    subCCTAndDiag multPoly cScale rScale rs ds ms st2
  | _, _, _, st => st

def getMon4D (basis : List Mon4) (idx : Nat) : Mon4 :=
  basis.getD idx (0, 0, 0, 0)

def subROff {d : Nat} (multPoly : List (Mon4 × Int)) (rScale : Int) (basis : List Mon4)
    (rOff : List (Nat × Nat × Int)) (st : IntTree d × Bool) : IntTree d × Bool :=
  rOff.foldl (fun acc (i, j, v) =>
    let coeff := withInt (-(2 * rScale * v)) id
    addEvenMultMon multPoly (mulMon4 (getMon4D basis i) (getMon4D basis j)) coeff acc) st

def checkBlockStruct (blk : PolySOSBlock) : Bool :=
  band (intNonneg blk.cScale)
    (band (intNonneg blk.rScale)
      (band (Nat.beq blk.cRows.length blk.basis.length)
        (band (Nat.beq blk.rDiag.length blk.basis.length)
          (checkDiagDom blk.rDiag blk.rOff))))

def subPolySOSBlock {d : Nat} (blk : PolySOSBlock) (st : IntTree d × Bool) : IntTree d × Bool :=
  if !st.2 then st
  else if !checkBlockStruct blk then (st.1, false)
  else
    let multPoly := expandLin4Prod blk.mult
    let st1 := subCCTAndDiag multPoly blk.cScale blk.rScale blk.cRows blk.rDiag blk.basis st
    subROff multPoly blk.rScale blk.basis blk.rOff st1

/-! ### 4 Corner Checks & Complete `checkPolySOSCert` -/

/-- Evaluate `pDen * P(cx, cy)` at a corner `(cx, cy) ∈ {-1, 1}²`. -/
def evalCornerPoly (pTerms : List (Nat × Nat × Int)) (cx cy : Int) : Int :=
  pTerms.foldl (fun acc (i, j, c) =>
    withInt (acc + c * intPow cx i * intPow cy j) id) 0

def checkPolyCorners (pDen : Nat) (pTerms : List (Nat × Nat × Int)) : Bool :=
  band (intLe (evalCornerPoly pTerms (-1) (-1)) 0)
    (band (intLe (evalCornerPoly pTerms (-1) 1) 0)
      (band (intLe (evalCornerPoly pTerms 1 (-1)) 0)
        (intLe (evalCornerPoly pTerms 1 1) (Int.ofNat pDen))))

/-- Complete pure-kernel verifier for a 4D `PolySOSCert`. -/
def checkPolySOSCert (cert : PolySOSCert) : Bool :=
  let okParams :=
    band (Nat.blt 0 cert.rDen)
      (band (intNonneg cert.rNum)
        (band (intLe cert.rNum (Int.ofNat cert.rDen))
          (band (Nat.blt 0 cert.pDen)
            (band (Nat.blt 0 cert.lhsScale)
              (checkPolyCorners cert.pDen cert.pTerms)))))
  if !okParams then false
  else
    let st0 : IntTree cert.depth × Bool := (IntTree.zero cert.depth, true)
    let st1 := addLhsDelta cert.rNum cert.rDen cert.lhsScale cert.pTerms st0
    let st2 := cert.blocks.foldl (fun acc blk => subPolySOSBlock blk acc) st1
    band st2.2 (IntTree.allZero st2.1)

/-! ## 6. Exact 1D Legendre-Dual Upper Bound Check `checkPolyU1D` -/

/-- Certificate proving `∀ α ∈ [0, 1], (1 - τ) α - P(1 - μ, α) ≤ U_cert` for a `PolySOSCert`. -/
structure PolyU1DCert where
  muNum : Int
  muDen : Nat
  tauNum : Int
  tauDen : Nat
  uNum : Int
  uDen : Nat
  deg : Nat
  tree : BTree
  deriving Repr

/-- Build `(c_0, ..., c_d)` representing `muDen^deg * pDen * P(1 - μ, α)` in `y = 2α - 1`,
i.e., `∑_{j=0}^deg c_j y^j` where `x0 = 1 - 2μ = (muDen - 2*muNum) / muDen`. -/
def addAtList (idx : Nat) (val : Int) : List Int → List Int
  | [] => []
  | x :: xs =>
    match idx with
    | 0 => withInt (x + val) fun s => s :: xs
    | k + 1 => x :: addAtList k val xs

def zerosList : Nat → List Int
  | 0 => []
  | n + 1 => 0 :: zerosList n

def polySliceY (muNum : Int) (muDen deg : Nat) (pTerms : List (Nat × Nat × Int)) :
    List Int × Bool :=
  let x0Num := Int.ofNat muDen - 2 * muNum
  let muDenI := Int.ofNat muDen
  pTerms.foldl (fun (acc, ok) (i, j, c) =>
    if !ok then (acc, false)
    else if Nat.blt deg i || Nat.blt deg j then (acc, false)
    else
      let term := withInt (c * intPow x0Num i * intPow muDenI (deg - i)) id
      (addAtList j term acc, true)) (zerosList (deg + 1), true)

/-- Check `∀ α ∈ [0, 1], (1 - τ) α - P(1 - μ, α) ≤ U_cert`, where `y = 2α - 1 ∈ [-1, 1]`.
Clears denominators by `S = muDen^deg * pDen * tauDen * uDen > 0` and substitutes `y = -1 + 2α`
via `polySubAffine (-1) 2 1`! -/
def checkPolyU1D (cert : PolySOSCert) (u : PolyU1DCert) : Bool :=
  let okP :=
    band (Nat.blt 0 cert.pDen)
      (band (Nat.blt 0 u.muDen)
        (band (Nat.blt 0 u.tauDen)
          (band (Nat.blt 0 u.uDen)
            (Nat.blt 0 u.deg))))
  if !okP then false
  else
    let (py, okSlice) := polySliceY u.muNum u.muDen u.deg cert.pTerms
    if !okSlice then false
    else
      -- In α ∈ [0, 1], y = 2α - 1 = (-1 + 2*α) / 1:
      -- `pa` = coefficients of `muDen^deg * pDen * P(1 - μ, α)` in `α`!
      let pa := polySubAffine (-1) 2 1 py
      -- Scale `pa` by `tauDen * uDen` and add `muDen^deg * pDen * (tauDen * uNum - (tauDen - tauNum) * uDen * α)`:
      let muPow := intPow (Int.ofNat u.muDen) u.deg
      let pDenI := Int.ofNat cert.pDen
      let tauDenI := Int.ofNat u.tauDen
      let uDenI := Int.ofNat u.uDen
      let q0 := withInt (muPow * pDenI * tauDenI * u.uNum) id
      let q1 := withInt (-(muPow * pDenI * (tauDenI - u.tauNum) * uDenI)) id
      let qPoly := polyAdd (polyScale (tauDenI * uDenI) pa) [q0, q1]
      checkPolyNonneg01 qPoly u.tree

/-! ## 7. Fast Single-Pass GMP Kronecker 4D Polynomial SOS Checker (`PolySOSCertKron`) -/

/-- Exact integer bit-shift `c * 2^s` at full GMP speed. -/
def intShiftLeft (c : Int) (s : Nat) : Int :=
  match c with
  | Int.ofNat n => Int.ofNat (Nat.shiftLeft n s)
  | Int.negSucc n => Int.neg (Int.ofNat (Nat.shiftLeft (Nat.add n 1) s))

/-- Total degree of a 4D monomial `Mon4`. -/
def mon4TotDeg (m : Mon4) : Nat :=
  m.1 + m.2.1 + m.2.2.1 + m.2.2.2

/-- Parity of `iH + iK` (`true` iff odd). -/
def mon4OddHK (m : Mon4) : Bool :=
  Nat.beq (Nat.mod (m.2.2.1 + m.2.2.2) 2) 1

/-- Base-`(D + 1)` Kronecker slot index for a 4D monomial `(ix, iy, iH, iK)`. -/
def slot4 (s1 s2 s3 : Nat) (m : Mon4) : Nat :=
  m.1 + s1 * m.2.1 + s2 * m.2.2.1 + s3 * m.2.2.2

/-- Fast Kronecker SOS block storing pre-transposed columns `cCols` (`rank × m`) and an
optional invariance flag `inv` (`true` when `g` is even in `(H, K)` and all basis monomials
share a single `(iH + iK) % 2` parity, halving evaluation work). -/
structure PolySOSBlockKron where
  mult : List Lin4
  basis : List Mon4
  inv : Bool
  cScale : Int
  cCols : List (List Int)
  rScale : Int
  rDiag : List Int
  rOff : List (Nat × Nat × Int)
  deriving Repr

/-- Complete fast GMP Kronecker 4D Polynomial SOS certificate. -/
structure PolySOSCertKron where
  deg : Nat
  bits : Nat
  rNum : Int
  rDen : Nat
  pDen : Nat
  lhsScale : Nat
  pTerms : List (Nat × Nat × Int)
  blocks : List PolySOSBlockKron
  deriving Repr

def listIntL1Aux : List Int → Nat → Nat
  | [], acc => acc
  | x :: xs, acc => withNat (acc + x.natAbs) (listIntL1Aux xs)

def listIntL1 (xs : List Int) : Nat :=
  listIntL1Aux xs 0

def sumColL1SqAux : List (List Int) → Nat → Nat
  | [], acc => acc
  | col :: cols, acc =>
    let l1 := listIntL1 col
    withNat (acc + l1 * l1) (sumColL1SqAux cols)

def rOffL1Aux : List (Nat × Nat × Int) → Nat → Nat
  | [], acc => acc
  | (_, _, v) :: rest, acc => withNat (acc + v.natAbs) (rOffL1Aux rest)

def sparse4L1Aux : List (Mon4 × Int) → Nat → Nat
  | [], acc => acc
  | (_, c) :: rest, acc => withNat (acc + c.natAbs) (sparse4L1Aux rest)

def allColsLen (m : Nat) : List (List Int) → Bool
  | [] => true
  | col :: cols => band (Nat.beq col.length m) (allColsLen m cols)

def allBasisDegOk (D multLen : Nat) : List Mon4 → Bool
  | [] => true
  | m :: ms => band (Nat.ble (2 * mon4TotDeg m + multLen) D) (allBasisDegOk D multLen ms)

def allEvenHKMult : List (Mon4 × Int) → Bool
  | [] => true
  | (m, _) :: rest => band (!mon4OddHK m) (allEvenHKMult rest)

def allSameParity (par : Bool) : List Mon4 → Bool
  | [] => true
  | m :: ms => band (mon4OddHK m == par) (allSameParity par ms)

def checkBlockInvOk (multTerms : List (Mon4 × Int)) (basis : List Mon4) : Bool :=
  band (allEvenHKMult multTerms)
    (match basis with
     | [] => true
     | m0 :: ms => allSameParity (mon4OddHK m0) ms)

def checkBlockStructKron (D : Nat) (blk : PolySOSBlockKron) (multTerms : List (Mon4 × Int)) : Bool :=
  let m := blk.basis.length
  band (intNonneg blk.cScale)
    (band (intNonneg blk.rScale)
      (band (allColsLen m blk.cCols)
        (band (Nat.beq blk.rDiag.length m)
          (band (checkDiagDom blk.rDiag blk.rOff)
            (band (allBasisDegOk D blk.mult.length blk.basis)
              (if blk.inv then checkBlockInvOk multTerms blk.basis else true))))))

def allPTermsDegOk (D : Nat) : List (Nat × Nat × Int) → Bool
  | [] => true
  | (i, j, _) :: rest => band (Nat.ble (i + j) D) (allPTermsDegOk D rest)

/-- `L_1` majorant for `2 * lhsScale * rDen * pDen * Δ_r P`. -/
def lhsDeltaL1Aux (scale2RDen : Nat) : List (Nat × Nat × Int) → Nat → Nat
  | [], acc => acc
  | (i, j, c) :: rest, acc =>
    let term := scale2RDen * c.natAbs * Nat.shiftLeft 1 (i + j)
    withNat (acc + term) (lhsDeltaL1Aux scale2RDen rest)

/-- `L_1` majorant for one Kronecker SOS block (`g(+) Q(+) + g(-) Q(-)`). -/
def blockKronL1 (multTerms : List (Mon4 × Int)) (blk : PolySOSBlockKron) : Nat :=
  let gMaj := sparse4L1Aux multTerms 0
  let cMaj := blk.cScale.natAbs * sumColL1SqAux blk.cCols 0
  let rMaj := blk.rScale.natAbs * (listIntL1 blk.rDiag + 2 * rOffL1Aux blk.rOff 0)
  2 * gMaj * (cMaj + rMaj)

/-- Evaluate `2 * lhsScale * rDen * pDen * Δ_r P` at the 4D Kronecker point via exact binomial sums. -/
def evalDeltaKronQ (B s1 s2 s3 : Nat) (rNum rDen c2 : Int) (i j p : Nat) : Nat → Int → Int
  | 0, acc =>
    if Bool.and (Nat.beq (Nat.mod p 2) 0) (Nat.blt 0 p) then
      let w := c2 * rDen * Int.ofNat (chooseNat i p)
      withInt (Int.add acc (intShiftLeft w (Nat.mul B (slot4 s1 s2 s3 (i - p, j, p, 0))))) id
    else acc
  | q + 1, acc =>
    let q' := q + 1
    let acc1 := evalDeltaKronQ B s1 s2 s3 rNum rDen c2 i j p q acc
    let pOdd := Nat.beq (Nat.mod p 2) 1
    let qOdd := Nat.beq (Nat.mod q' 2) 1
    if Bool.and (!pOdd) (!qOdd) then
      let w := c2 * rDen * Int.ofNat (chooseNat i p * chooseNat j q')
      withInt (Int.add acc1 (intShiftLeft w (Nat.mul B (slot4 s1 s2 s3 (i - p, j - q', p, q'))))) id
    else if Bool.and pOdd qOdd then
      let w := c2 * rNum * Int.ofNat (chooseNat i p * chooseNat j q')
      withInt (Int.add acc1 (intShiftLeft w (Nat.mul B (slot4 s1 s2 s3 (i - p, j - q', p, q'))))) id
    else acc1

def evalDeltaKronP (B s1 s2 s3 : Nat) (rNum rDen c2 : Int) (i j : Nat) : Nat → Int → Int
  | 0, acc => evalDeltaKronQ B s1 s2 s3 rNum rDen c2 i j 0 j acc
  | p + 1, acc =>
    let acc1 := evalDeltaKronP B s1 s2 s3 rNum rDen c2 i j p acc
    evalDeltaKronQ B s1 s2 s3 rNum rDen c2 i j (p + 1) j acc1

def evalLhsDeltaKron (B s1 s2 s3 : Nat) (rNum : Int) (rDen lhsScale : Nat)
    (pTerms : List (Nat × Nat × Int)) : Int :=
  let rDenI := Int.ofNat rDen
  let scale2 := Int.ofNat (2 * lhsScale)
  pTerms.foldl (fun acc (i, j, c) =>
    withInt (scale2 * c) fun c2 => evalDeltaKronP B s1 s2 s3 rNum rDenI c2 i j i acc) 0

/-- Evaluate one column `∑ c_i m_i` at `+` only (used when `blk.inv = true`). -/
def evalColKronPosAux (B s1 s2 s3 : Nat) : List Int → List Mon4 → Int → Int
  | c :: cs, m :: ms, acc =>
    if intEq c 0 then evalColKronPosAux B s1 s2 s3 cs ms acc
    else
      withInt (Int.add acc (intShiftLeft c (Nat.mul B (slot4 s1 s2 s3 m))))
        (evalColKronPosAux B s1 s2 s3 cs ms)
  | _, _, acc => acc

def sumColsKronPosAux (B s1 s2 s3 : Nat) (basis : List Mon4) : List (List Int) → Int → Int
  | [], acc => acc
  | col :: cols, acc =>
    let v := evalColKronPosAux B s1 s2 s3 col basis 0
    withInt (Int.add acc (Int.mul v v)) (sumColsKronPosAux B s1 s2 s3 basis cols)

/-- Evaluate one column `∑ c_i m_i` at BOTH `(+H,+K)` and `(-H,-K)`. -/
def evalColKronBothAux (B s1 s2 s3 : Nat) : List Int → List Mon4 → Int → Int → Int × Int
  | c :: cs, m :: ms, ap, an =>
    if intEq c 0 then evalColKronBothAux B s1 s2 s3 cs ms ap an
    else
      let term := intShiftLeft c (Nat.mul B (slot4 s1 s2 s3 m))
      let ap' := Int.add ap term
      let an' := if mon4OddHK m then Int.sub an term else Int.add an term
      withInt ap' fun ap'' => withInt an' fun an'' =>
        evalColKronBothAux B s1 s2 s3 cs ms ap'' an''
  | _, _, ap, an => (ap, an)

def sumColsKronBothAux (B s1 s2 s3 : Nat) (basis : List Mon4) :
    List (List Int) → Int → Int → Int × Int
  | [], sp, sn => (sp, sn)
  | col :: cols, sp, sn =>
    let (vp, vn) := evalColKronBothAux B s1 s2 s3 col basis 0 0
    withInt (Int.add sp (Int.mul vp vp)) fun sp' =>
    withInt (Int.add sn (Int.mul vn vn)) fun sn' =>
      sumColsKronBothAux B s1 s2 s3 basis cols sp' sn'

def evalRDiagKronAux (B s1 s2 s3 : Nat) : List Int → List Mon4 → Int → Int
  | d :: ds, m :: ms, acc =>
    if intEq d 0 then evalRDiagKronAux B s1 s2 s3 ds ms acc
    else
      withInt (Int.add acc (intShiftLeft d (Nat.mul B (slot4 s1 s2 s3 (mulMon4 m m)))))
        (evalRDiagKronAux B s1 s2 s3 ds ms)
  | _, _, acc => acc

def evalROffKronPosAux (B s1 s2 s3 : Nat) (basis : List Mon4) :
    List (Nat × Nat × Int) → Int → Int
  | [], acc => acc
  | (i, j, v) :: rest, acc =>
    if intEq v 0 then evalROffKronPosAux B s1 s2 s3 basis rest acc
    else
      let m := mulMon4 (getMon4D basis i) (getMon4D basis j)
      withInt (Int.add acc (intShiftLeft (Int.mul 2 v) (Nat.mul B (slot4 s1 s2 s3 m))))
        (evalROffKronPosAux B s1 s2 s3 basis rest)

def evalROffKronBothAux (B s1 s2 s3 : Nat) (basis : List Mon4) :
    List (Nat × Nat × Int) → Int → Int → Int × Int
  | [], ap, an => (ap, an)
  | (i, j, v) :: rest, ap, an =>
    if intEq v 0 then evalROffKronBothAux B s1 s2 s3 basis rest ap an
    else
      let m := mulMon4 (getMon4D basis i) (getMon4D basis j)
      let term := intShiftLeft (Int.mul 2 v) (Nat.mul B (slot4 s1 s2 s3 m))
      let ap' := Int.add ap term
      let an' := if mon4OddHK m then Int.sub an term else Int.add an term
      withInt ap' fun ap'' => withInt an' fun an'' =>
        evalROffKronBothAux B s1 s2 s3 basis rest ap'' an''

def evalMultKronPosAux (B s1 s2 s3 : Nat) : List (Mon4 × Int) → Int → Int
  | [], acc => acc
  | (m, c) :: rest, acc =>
    withInt (Int.add acc (intShiftLeft c (Nat.mul B (slot4 s1 s2 s3 m))))
      (evalMultKronPosAux B s1 s2 s3 rest)

def evalMultKronBothAux (B s1 s2 s3 : Nat) : List (Mon4 × Int) → Int → Int → Int × Int
  | [], ap, an => (ap, an)
  | (m, c) :: rest, ap, an =>
    let term := intShiftLeft c (Nat.mul B (slot4 s1 s2 s3 m))
    let ap' := Int.add ap term
    let an' := if mon4OddHK m then Int.sub an term else Int.add an term
    withInt ap' fun ap'' => withInt an' fun an'' =>
      evalMultKronBothAux B s1 s2 s3 rest ap'' an''

def evalBlockKron (B s1 s2 s3 : Nat) (multTerms : List (Mon4 × Int)) (blk : PolySOSBlockKron) :
    Int :=
  if blk.inv then
    let gp := evalMultKronPosAux B s1 s2 s3 multTerms 0
    let cp := sumColsKronPosAux B s1 s2 s3 blk.basis blk.cCols 0
    let rd := evalRDiagKronAux B s1 s2 s3 blk.rDiag blk.basis 0
    let ro := evalROffKronPosAux B s1 s2 s3 blk.basis blk.rOff 0
    let qp := Int.add (Int.mul blk.cScale cp) (Int.mul blk.rScale (Int.add rd ro))
    Int.mul 2 (Int.mul gp qp)
  else
    let (gp, gn) := evalMultKronBothAux B s1 s2 s3 multTerms 0 0
    let (cp, cn) := sumColsKronBothAux B s1 s2 s3 blk.basis blk.cCols 0 0
    let rd := evalRDiagKronAux B s1 s2 s3 blk.rDiag blk.basis 0
    let (rop, ron) := evalROffKronBothAux B s1 s2 s3 blk.basis blk.rOff 0 0
    let qp := Int.add (Int.mul blk.cScale cp) (Int.mul blk.rScale (Int.add rd rop))
    let qn := Int.add (Int.mul blk.cScale cn) (Int.mul blk.rScale (Int.add rd ron))
    Int.add (Int.mul gp qp) (Int.mul gn qn)

def checkAndEvalBlocksKron (D B s1 s2 s3 : Nat) :
    List PolySOSBlockKron → Int → Nat → Int × Nat × Bool
  | [], accVal, accMaj => (accVal, accMaj, true)
  | blk :: rest, accVal, accMaj =>
    let multTerms := expandLin4Prod blk.mult
    if !checkBlockStructKron D blk multTerms then (accVal, accMaj, false)
    else
      let bv := evalBlockKron B s1 s2 s3 multTerms blk
      let bm := blockKronL1 multTerms blk
      withInt (Int.add accVal bv) fun v' =>
      withNat (accMaj + bm) fun m' =>
        checkAndEvalBlocksKron D B s1 s2 s3 rest v' m'

/-- Complete pure-kernel fast GMP Kronecker verifier for a 4D `PolySOSCertKron`. -/
def checkPolySOSCertKron (cert : PolySOSCertKron) : Bool :=
  let okParams :=
    band (Nat.blt 0 cert.rDen)
      (band (intNonneg cert.rNum)
        (band (intLe cert.rNum (Int.ofNat cert.rDen))
          (band (Nat.blt 0 cert.pDen)
            (band (Nat.blt 0 cert.lhsScale)
              (band (Nat.blt 0 cert.bits)
                (band (allPTermsDegOk cert.deg cert.pTerms)
                  (checkPolyCorners cert.pDen cert.pTerms)))))))
  if !okParams then false
  else
    let base := cert.deg + 1
    let s1 := base
    let s2 := s1 * base
    let s3 := s2 * base
    let (rhsVal, rhsMaj, okBlks) := checkAndEvalBlocksKron cert.deg cert.bits s1 s2 s3 cert.blocks 0 0
    if !okBlks then false
    else
      let lhsMaj := lhsDeltaL1Aux (2 * cert.lhsScale * cert.rDen) cert.pTerms 0
      if !Nat.blt (lhsMaj + rhsMaj) (Nat.shiftLeft 1 cert.bits) then false
      else
        let lhsVal := evalLhsDeltaKron cert.bits s1 s2 s3 cert.rNum cert.rDen cert.lhsScale cert.pTerms
        intEq lhsVal rhsVal

/-- Exact 1D Legendre-dual upper bound verifier for a `PolySOSCertKron`. -/
def checkPolyU1DKron (cert : PolySOSCertKron) (u : PolyU1DCert) : Bool :=
  let okP :=
    band (Nat.blt 0 cert.pDen)
      (band (Nat.blt 0 u.muDen)
        (band (Nat.blt 0 u.tauDen)
          (band (Nat.blt 0 u.uDen)
            (Nat.blt 0 u.deg))))
  if !okP then false
  else
    let (py, okSlice) := polySliceY u.muNum u.muDen u.deg cert.pTerms
    if !okSlice then false
    else
      let pa := polySubAffine (-1) 2 1 py
      let muPow := intPow (Int.ofNat u.muDen) u.deg
      let pDenI := Int.ofNat cert.pDen
      let tauDenI := Int.ofNat u.tauDen
      let uDenI := Int.ofNat u.uDen
      let q0 := withInt (muPow * pDenI * tauDenI * u.uNum) id
      let q1 := withInt (-(muPow * pDenI * (tauDenI - u.tauNum) * uDenI)) id
      let qPoly := polyAdd (polyScale (tauDenI * uDenI) pa) [q0, q1]
      checkPolyNonneg01 qPoly u.tree

end YuQ9.Ell.PolySOSEval
/-
Copyright 2026 Google LLC
Licensed under the Apache License, Version 2.0 (the "License"); you may not use this file except in compliance with the License. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0 Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and limitations under the License.
-/

/-!
# `YuQ9.Ell.SqrtIdealSOSEval`: Pure-Kernel Exact 4D Mod-Ideal SOS Checker for `P(√a, √b)`

Pure Lean 4 `Init` only (imports only `YuQ9.Ell.PolySOSEval`, ZERO Mathlib imports) so all
certificate checks execute under `decide +kernel` at GMP speed.

Variables on `a ± h, b ± k ∈ [0, 1]`:
* `u_p = √(a + h)`, `u_m = √(a - h)`, `u = √a`, `s_u = (u_p + u_m)/2`, `d_u = (u_p - u_m)/2`,
  `w_u = u - s_u ≥ 0`,
* `v_p = √(b + k)`, `v_m = √(b - k)`, `v = √b`, `s_v = (v_p + v_m)/2`, `d_v = (v_p - v_m)/2`,
  `w_v = v - s_v ≥ 0`.

Exact quadratic ideal:
  `w_u² = d_u² - 2 s_u w_u`,   `w_v² = d_v² - 2 s_v w_v`
(equivalently `u² = s_u² + d_u²` and `v² = s_v² + d_v²`, vanishing identically by `Real.sq_sqrt`).
Reducing modulo this ideal leaves every monomial with `deg(w_u) ≤ 1, deg(w_v) ≤ 1` without
degree blowup, and makes the zero-step locus `{d_u = d_v = w_u = w_v = 0}` strictly monomial so
every Gram block is strictly positive definite (`C_k C_k^T + R_k` with diagonally dominant `R_k`).
-/

namespace YuQ9.Ell.SqrtIdealSOSEval

open YuQ9.Ell.PolySOSEval

/-! ## 1. Canonical 6-Variable Monomials & Ideal Reduction -/

/-- A 6-variable monomial `s_u^su d_u^du s_v^sv d_v^dv w_u^wu w_v^wv` (canonical when `wu, wv ≤ 1`). -/
abbrev Mon6 := Nat × Nat × Nat × Nat × Nat × Nat

/-- Injective encoding of canonical `Mon6` (`wu, wv ∈ {0, 1}`) into `Nat`.
Maps total degree `≤ 6` into `< 840 < 2^10`, `≤ 8` into `< 1980 < 2^11`, `≤ 10` into `< 4004 < 2^12`. -/
def encode6 (m : Mon6) : Nat :=
  4 * encode4 m.1 m.2.1 m.2.2.1 m.2.2.2.1 + 2 * m.2.2.2.2.1 + m.2.2.2.2.2

/-- Product of two `Mon6` exponent tuples (before ideal reduction). -/
def mulMon6Raw (m1 m2 : Mon6) : Mon6 :=
  (m1.1 + m2.1, m1.2.1 + m2.2.1, m1.2.2.1 + m2.2.2.1,
   m1.2.2.2.1 + m2.2.2.2.1, m1.2.2.2.2.1 + m2.2.2.2.2.1, m1.2.2.2.2.2 + m2.2.2.2.2.2)

/-- Reduce `c · s_u^su d_u^du s_v^sv d_v^dv w_u^wu w_v^wv` in `w_u` via `w_u² = d_u² - 2 s_u w_u`. -/
def reduceWu (su du sv dv : Nat) : Nat → Nat → Int → List (Mon6 × Int)
  | 0, wv, c => [((su, du, sv, dv, 0, wv), c)]
  | 1, wv, c => [((su, du, sv, dv, 1, wv), c)]
  | wu + 2, wv, c =>
    reduceWu su (du + 2) sv dv wu wv c ++
    reduceWu (su + 1) du sv dv (wu + 1) wv (-2 * c)

/-- Reduce `c · s_u^su d_u^du s_v^sv d_v^dv w_u^wu w_v^wv` in `w_v` via `w_v² = d_v² - 2 s_v w_v`. -/
def reduceWv (su du sv dv wu : Nat) : Nat → Int → List (Mon6 × Int)
  | 0, c => [((su, du, sv, dv, wu, 0), c)]
  | 1, c => [((su, du, sv, dv, wu, 1), c)]
  | wv + 2, c =>
    reduceWv su du sv (dv + 2) wu wv c ++
    reduceWv su du (sv + 1) dv wu (wv + 1) (-2 * c)

/-- Reduce a single `(Mon6, Int)` term to canonical form (`wu ≤ 1, wv ≤ 1`). -/
def reduceTerm6 (m : Mon6) (c : Int) : List (Mon6 × Int) :=
  let step1 := reduceWu m.1 m.2.1 m.2.2.1 m.2.2.2.1 m.2.2.2.2.1 m.2.2.2.2.2 c
  step1.foldr (fun (m', c') acc =>
    reduceWv m'.1 m'.2.1 m'.2.2.1 m'.2.2.2.1 m'.2.2.2.2.1 m'.2.2.2.2.2 c' ++ acc) []

/-- Insert/merge a canonical `(Mon6, Int)` term into a sparse polynomial, dropping zeros. -/
def addTermSparse6 (m : Mon6) (c : Int) : List (Mon6 × Int) → List (Mon6 × Int)
  | [] => if intEq c 0 then [] else [(m, c)]
  | (m', c') :: rest =>
    if m == m' then
      let s := c + c'
      if intEq s 0 then rest else (m', s) :: rest
    else (m', c') :: addTermSparse6 m c rest

/-- Multiply two canonical sparse 6-var polynomials modulo `I` and merge like terms. -/
def mulSparse6Mod (p q : List (Mon6 × Int)) : List (Mon6 × Int) :=
  p.foldl (fun acc (m1, c1) =>
    q.foldl (fun acc2 (m2, c2) =>
      let red := reduceTerm6 (mulMon6Raw m1 m2) (c1 * c2)
      red.foldl (fun acc3 (mr, cr) => addTermSparse6 mr cr acc3) acc2) acc) []

/-! ## 2. The 14 Nonnegative Domain Linear Forms `Lin6` -/

/-- The 14 linear forms nonnegative on `a ± h, b ± k ∈ [0, 1]`. -/
inductive Lin6 where
  | up    -- s_u + d_u = √(a + h) >= 0
  | omuP  -- 1 - s_u - d_u = 1 - √(a + h) >= 0
  | um    -- s_u - d_u = √(a - h) >= 0
  | omuM  -- 1 - s_u + d_u = 1 - √(a - h) >= 0
  | vp    -- s_v + d_v = √(b + k) >= 0
  | omvP  -- 1 - s_v - d_v = 1 - √(b + k) >= 0
  | vm    -- s_v - d_v = √(b - k) >= 0
  | omvM  -- 1 - s_v + d_v = 1 - √(b - k) >= 0
  | wu    -- w_u = √a - s_u >= 0
  | wv    -- w_v = √b - s_v >= 0
  | u     -- s_u + w_u = √a >= 0
  | omu   -- 1 - s_u - w_u = 1 - √a >= 0
  | v     -- s_v + w_v = √b >= 0
  | omv   -- 1 - s_v - w_v = 1 - √b >= 0
  deriving Repr, DecidableEq

/-- Sparse canonical representation of each `Lin6` form. -/
def lin6Terms : Lin6 → List (Mon6 × Int)
  | .up   => [((1, 0, 0, 0, 0, 0),  1), ((0, 1, 0, 0, 0, 0),  1)]
  | .omuP => [((0, 0, 0, 0, 0, 0),  1), ((1, 0, 0, 0, 0, 0), -1), ((0, 1, 0, 0, 0, 0), -1)]
  | .um   => [((1, 0, 0, 0, 0, 0),  1), ((0, 1, 0, 0, 0, 0), -1)]
  | .omuM => [((0, 0, 0, 0, 0, 0),  1), ((1, 0, 0, 0, 0, 0), -1), ((0, 1, 0, 0, 0, 0),  1)]
  | .vp   => [((0, 0, 1, 0, 0, 0),  1), ((0, 0, 0, 1, 0, 0),  1)]
  | .omvP => [((0, 0, 0, 0, 0, 0),  1), ((0, 0, 1, 0, 0, 0), -1), ((0, 0, 0, 1, 0, 0), -1)]
  | .vm   => [((0, 0, 1, 0, 0, 0),  1), ((0, 0, 0, 1, 0, 0), -1)]
  | .omvM => [((0, 0, 0, 0, 0, 0),  1), ((0, 0, 1, 0, 0, 0), -1), ((0, 0, 0, 1, 0, 0),  1)]
  | .wu   => [((0, 0, 0, 0, 1, 0),  1)]
  | .wv   => [((0, 0, 0, 0, 0, 1),  1)]
  | .u    => [((1, 0, 0, 0, 0, 0),  1), ((0, 0, 0, 0, 1, 0),  1)]
  | .omu  => [((0, 0, 0, 0, 0, 0),  1), ((1, 0, 0, 0, 0, 0), -1), ((0, 0, 0, 0, 1, 0), -1)]
  | .v    => [((0, 0, 1, 0, 0, 0),  1), ((0, 0, 0, 0, 0, 1),  1)]
  | .omv  => [((0, 0, 0, 0, 0, 0),  1), ((0, 0, 1, 0, 0, 0), -1), ((0, 0, 0, 0, 0, 1), -1)]

/-- Expand a product of `Lin6` factors into a canonical reduced sparse polynomial. -/
def expandLin6Prod : List Lin6 → List (Mon6 × Int)
  | [] => [((0, 0, 0, 0, 0, 0), 1)]
  | l :: ls => mulSparse6Mod (lin6Terms l) (expandLin6Prod ls)

/-! ## 3. Exact 4D Mod-Ideal SOS Certificate & Checker (`SqrtSOSCert`) -/

/-- One SOS Gram block `g_k · (cScale · v_k^T (C_k C_k^T) v_k + rScale · v_k^T R_k v_k)`
averaged over `(d_u, d_v) ↦ (-d_u, -d_v)` and reduced modulo `I`. -/
structure SqrtSOSBlock where
  mult : List Lin6
  basis : List Mon6
  cScale : Int
  cRows : List (List Int)
  rScale : Int
  rDiag : List Int
  rOff : List (Nat × Nat × Int)
  deriving Repr

/-- Complete exact 4D Mod-Ideal SOS certificate for `P(u, v) = (1 / pDen) ∑ c u^i v^j`
applied to `(√a, √b)`. -/
structure SqrtSOSCert where
  depth : Nat
  rNum : Int
  rDen : Nat
  pDen : Nat
  lhsScale : Nat
  pTerms : List (Nat × Nat × Int)
  blocks : List SqrtSOSBlock
  deriving Repr

/-- Add a canonical reduced term list (only keeping even `du + dv`) into `IntTree d`. -/
def addEvenReducedList {d : Nat} (scale : Int) (terms : List (Mon6 × Int))
    (st : IntTree d × Bool) : IntTree d × Bool :=
  terms.foldl (fun acc (m, c) =>
    if Nat.beq (Nat.mod (m.2.1 + m.2.2.2.1) 2) 0 then
      IntTree.addChecked (encode6 m) (scale * c) acc
    else acc) st

/-- Add `coeff * EvenPart(reduce(multPoly * monRaw))` into `IntTree d`. -/
def addEvenMultMon6 {d : Nat} (multPoly : List (Mon6 × Int)) (monRaw : Mon6) (coeff : Int)
    (st : IntTree d × Bool) : IntTree d × Bool :=
  if intEq coeff 0 then st
  else
    withInt coeff fun c =>
      let redBase := reduceTerm6 monRaw 1
      redBase.foldl (fun acc1 (mb, cb) =>
        multPoly.foldl (fun acc2 (mm, cm) =>
          let redProd := reduceTerm6 (mulMon6Raw mb mm) (cb * cm)
          addEvenReducedList c redProd acc2) acc1) st

/-! ### Accumulating `lhsScale * rDen * pDen * Δ_r[P(√a, √b)]` mod `I` -/

/-- Positive average part of `c_scaled * rDen * Δ_r`:
`c_scaled * (rDen * ∑_{p,q even} C(i,p) C(j,q) s_u^{i-p} d_u^p s_v^{j-q} d_v^q
           + rNum * ∑_{p,q odd}  C(i,p) C(j,q) s_u^{i-p} d_u^p s_v^{j-q} d_v^q)`. -/
def addSqrtPosQ {d : Nat} (rNum rDen c_scaled : Int) (i j p : Nat) :
    Nat → IntTree d × Bool → IntTree d × Bool
  | 0, st =>
    if Nat.beq (Nat.mod p 2) 0 then
      let w := c_scaled * rDen * Int.ofNat (chooseNat i p)
      IntTree.addChecked (encode6 (i - p, p, j, 0, 0, 0)) w st
    else st
  | q + 1, st =>
    let q' := q + 1
    let st1 := addSqrtPosQ rNum rDen c_scaled i j p q st
    let pOdd := Nat.beq (Nat.mod p 2) 1
    let qOdd := Nat.beq (Nat.mod q' 2) 1
    if Bool.and (!pOdd) (!qOdd) then
      let w := c_scaled * rDen * Int.ofNat (chooseNat i p * chooseNat j q')
      IntTree.addChecked (encode6 (i - p, p, j - q', q', 0, 0)) w st1
    else if Bool.and pOdd qOdd then
      let w := c_scaled * rNum * Int.ofNat (chooseNat i p * chooseNat j q')
      IntTree.addChecked (encode6 (i - p, p, j - q', q', 0, 0)) w st1
    else st1

def addSqrtPosP {d : Nat} (rNum rDen c_scaled : Int) (i j : Nat) :
    Nat → IntTree d × Bool → IntTree d × Bool
  | 0, st => addSqrtPosQ rNum rDen c_scaled i j 0 j st
  | p + 1, st =>
    let st1 := addSqrtPosP rNum rDen c_scaled i j p st
    addSqrtPosQ rNum rDen c_scaled i j (p + 1) j st1

/-- Subtract `c_scaled * rDen * u^i v^j` in exact canonical reduced form:
writing `i = 2*nu + eu`, `j = 2*nv + ev` (`eu, ev ∈ {0, 1}`),
`u^i v^j = (s_u² + d_u²)^nu (s_v² + d_v²)^nv (s_u + w_u)^eu (s_v + w_v)^ev`. -/
def addSqrtNegLeaf {d : Nat} (w : Int) (su du sv dv eu ev : Nat)
    (st : IntTree d × Bool) : IntTree d × Bool :=
  match eu, ev with
  | 0, 0 =>
    IntTree.addChecked (encode6 (su, du, sv, dv, 0, 0)) w st
  | 1, 0 =>
    let st1 := IntTree.addChecked (encode6 (su + 1, du, sv, dv, 0, 0)) w st
    IntTree.addChecked (encode6 (su, du, sv, dv, 1, 0)) w st1
  | 0, 1 =>
    let st1 := IntTree.addChecked (encode6 (su, du, sv + 1, dv, 0, 0)) w st
    IntTree.addChecked (encode6 (su, du, sv, dv, 0, 1)) w st1
  | _, _ =>
    let st1 := IntTree.addChecked (encode6 (su + 1, du, sv + 1, dv, 0, 0)) w st
    let st2 := IntTree.addChecked (encode6 (su + 1, du, sv, dv, 0, 1)) w st1
    let st3 := IntTree.addChecked (encode6 (su, du, sv + 1, dv, 1, 0)) w st2
    IntTree.addChecked (encode6 (su, du, sv, dv, 1, 1)) w st3

def addSqrtNegKv {d : Nat} (neg_c_rDen : Int) (nu nv eu ev ku : Nat) :
    Nat → IntTree d × Bool → IntTree d × Bool
  | 0, st =>
    let w := neg_c_rDen * Int.ofNat (chooseNat nu ku)
    addSqrtNegLeaf w (2 * (nu - ku)) (2 * ku) (2 * nv) 0 eu ev st
  | kv + 1, st =>
    let kv' := kv + 1
    let st1 := addSqrtNegKv neg_c_rDen nu nv eu ev ku kv st
    let w := neg_c_rDen * Int.ofNat (chooseNat nu ku * chooseNat nv kv')
    addSqrtNegLeaf w (2 * (nu - ku)) (2 * ku) (2 * (nv - kv')) (2 * kv') eu ev st1

def addSqrtNegKu {d : Nat} (neg_c_rDen : Int) (nu nv eu ev : Nat) :
    Nat → IntTree d × Bool → IntTree d × Bool
  | 0, st => addSqrtNegKv neg_c_rDen nu nv eu ev 0 nv st
  | ku + 1, st =>
    let st1 := addSqrtNegKu neg_c_rDen nu nv eu ev ku st
    addSqrtNegKv neg_c_rDen nu nv eu ev (ku + 1) nv st1

def addSqrtLhsDelta {d : Nat} (rNum : Int) (rDen lhsScale : Nat)
    (pTerms : List (Nat × Nat × Int)) (st : IntTree d × Bool) : IntTree d × Bool :=
  let rDenI := Int.ofNat rDen
  let scaleI := Int.ofNat lhsScale
  pTerms.foldl (fun acc (i, j, c) =>
    withInt (scaleI * c) fun cs =>
      let st1 := addSqrtPosP rNum rDenI cs i j i acc
      withInt (-(cs * rDenI)) fun ncr =>
        addSqrtNegKu ncr (i / 2) (j / 2) (i % 2) (j % 2) (i / 2) st1) st

/-! ### Subtracting SOS Blocks Mod `I` -/

def subSqrtCCTInner {d : Nat} (multPoly : List (Mon6 × Int)) (cScale : Int)
    (rowI : List Int) (monI : Mon6) :
    List (List Int) → List Mon6 → IntTree d × Bool → IntTree d × Bool
  | rowJ :: rs, monJ :: ms, st =>
    let prod := withInt (dot rowI rowJ) fun dp =>
      withInt (-(2 * cScale * dp)) id
    let st1 := addEvenMultMon6 multPoly (mulMon6Raw monI monJ) prod st
    subSqrtCCTInner multPoly cScale rowI monI rs ms st1
  | _, _, st => st

def subSqrtCCTAndDiag {d : Nat} (multPoly : List (Mon6 × Int)) (cScale rScale : Int) :
    List (List Int) → List Int → List Mon6 → IntTree d × Bool → IntTree d × Bool
  | rowI :: rs, dI :: ds, monI :: ms, st =>
    let diagCoeff := withInt (dot rowI rowI) fun dp =>
      withInt (-(cScale * dp + rScale * dI)) id
    let st1 := addEvenMultMon6 multPoly (mulMon6Raw monI monI) diagCoeff st
    let st2 := subSqrtCCTInner multPoly cScale rowI monI rs ms st1
    subSqrtCCTAndDiag multPoly cScale rScale rs ds ms st2
  | _, _, _, st => st

def getMon6D (basis : List Mon6) (idx : Nat) : Mon6 :=
  basis.getD idx (0, 0, 0, 0, 0, 0)

def subSqrtROff {d : Nat} (multPoly : List (Mon6 × Int)) (rScale : Int) (basis : List Mon6)
    (rOff : List (Nat × Nat × Int)) (st : IntTree d × Bool) : IntTree d × Bool :=
  rOff.foldl (fun acc (i, j, v) =>
    let coeff := withInt (-(2 * rScale * v)) id
    addEvenMultMon6 multPoly (mulMon6Raw (getMon6D basis i) (getMon6D basis j)) coeff acc) st

def checkSqrtBlockStruct (blk : SqrtSOSBlock) : Bool :=
  band (intNonneg blk.cScale)
    (band (intNonneg blk.rScale)
      (band (Nat.beq blk.cRows.length blk.basis.length)
        (band (Nat.beq blk.rDiag.length blk.basis.length)
          (checkDiagDom blk.rDiag blk.rOff))))

def subSqrtSOSBlock {d : Nat} (blk : SqrtSOSBlock) (st : IntTree d × Bool) : IntTree d × Bool :=
  if !st.2 then st
  else if !checkSqrtBlockStruct blk then (st.1, false)
  else
    let multPoly := expandLin6Prod blk.mult
    let st1 := subSqrtCCTAndDiag multPoly blk.cScale blk.rScale blk.cRows blk.rDiag blk.basis st
    subSqrtROff multPoly blk.rScale blk.basis blk.rOff st1

/-! ### 4 Corner Checks & Complete `checkSqrtSOSCert` -/

/-- Evaluate `pDen * P(cu, cv)` at a corner `(cu, cv) ∈ {0, 1}²`. -/
def evalCornerSqrt (pTerms : List (Nat × Nat × Int)) (cu cv : Int) : Int :=
  pTerms.foldl (fun acc (i, j, c) =>
    withInt (acc + c * intPow cu i * intPow cv j) id) 0

def checkSqrtCorners (pDen : Nat) (pTerms : List (Nat × Nat × Int)) : Bool :=
  band (intLe (evalCornerSqrt pTerms 0 0) 0)
    (band (intLe (evalCornerSqrt pTerms 0 1) 0)
      (band (intLe (evalCornerSqrt pTerms 1 0) 0)
        (intLe (evalCornerSqrt pTerms 1 1) (Int.ofNat pDen))))

/-- Complete pure-kernel verifier for a 4D mod-ideal `SqrtSOSCert`. -/
def checkSqrtSOSCert (cert : SqrtSOSCert) : Bool :=
  let okParams :=
    band (Nat.blt 0 cert.rDen)
      (band (intNonneg cert.rNum)
        (band (intLe cert.rNum (Int.ofNat cert.rDen))
          (band (Nat.blt 0 cert.pDen)
            (band (Nat.blt 0 cert.lhsScale)
              (checkSqrtCorners cert.pDen cert.pTerms)))))
  if !okParams then false
  else
    let st0 : IntTree cert.depth × Bool := (IntTree.zero cert.depth, true)
    let st1 := addSqrtLhsDelta cert.rNum cert.rDen cert.lhsScale cert.pTerms st0
    let st2 := cert.blocks.foldl (fun acc blk => subSqrtSOSBlock blk acc) st1
    band st2.2 (IntTree.allZero st2.1)

/-! ## 4. Exact 1D Legendre-Dual Upper Bound Check `checkSqrtU1D` -/

/-- Certificate proving `∀ α ∈ [0, 1], (1 - τ) α - P(√(1 - μ), √α) ≤ U_cert` for a `SqrtSOSCert`,
using an exact rational enclosure `0 ≤ cLoNum / cDen ≤ √(1 - μ) ≤ cHiNum / cDen` and 1D Bernstein
certification in `v = √α ∈ [0, 1]`. -/
structure SqrtU1DCert where
  muNum : Int
  muDen : Nat
  cLoNum : Int
  cHiNum : Int
  cDen : Nat
  tauNum : Int
  tauDen : Nat
  uNum : Int
  uDen : Nat
  deg : Nat
  tree : BTree
  deriving Repr

/-- Check `0 ≤ cLo ≤ cHi` and `cLo² ≤ 1 - μ ≤ cHi²` in exact integers. -/
def checkSqrtMuBounds (u : SqrtU1DCert) : Bool :=
  let muDenI := Int.ofNat u.muDen
  let cDenI := Int.ofNat u.cDen
  let cDen2 := cDenI * cDenI
  let oneSubMuNum := muDenI - u.muNum
  band (intNonneg u.cLoNum)
    (band (intLe u.cLoNum u.cHiNum)
      (band (intLe (u.cLoNum * u.cLoNum * muDenI) (oneSubMuNum * cDen2))
        (intLe (oneSubMuNum * cDen2) (u.cHiNum * u.cHiNum * muDenI))))

/-- Build exact integer lower-bound polynomial `cDen^deg * pDen * P_lo(v)` in `v = √α ∈ [0, 1]`,
replacing `c^i` by `cLo^i` when `coeff ≥ 0` and by `cHi^i` when `coeff < 0`. -/
def sqrtSliceVLo (cLoNum cHiNum : Int) (cDen deg : Nat) (pTerms : List (Nat × Nat × Int)) :
    List Int × Bool :=
  let cDenI := Int.ofNat cDen
  pTerms.foldl (fun (acc, ok) (i, j, c) =>
    if !ok then (acc, false)
    else if Nat.blt deg i || Nat.blt deg j then (acc, false)
    else
      let base := if intNonneg c then cLoNum else cHiNum
      let term := withInt (c * intPow base i * intPow cDenI (deg - i)) id
      (addAtList j term acc, true)) (zerosList (deg + 1), true)

/-- Complete pure-kernel verifier for `∀ α ∈ [0, 1], (1 - τ) α - P(√(1 - μ), √α) ≤ U_cert`. -/
def checkSqrtU1D (cert : SqrtSOSCert) (u : SqrtU1DCert) : Bool :=
  let okP :=
    band (Nat.blt 0 cert.pDen)
      (band (Nat.blt 0 u.muDen)
        (band (Nat.blt 0 u.cDen)
          (band (Nat.blt 0 u.tauDen)
            (band (Nat.blt 0 u.uDen)
              (band (Nat.blt 1 u.deg)
                (checkSqrtMuBounds u))))))
  if !okP then false
  else
    let (pv, okSlice) := sqrtSliceVLo u.cLoNum u.cHiNum u.cDen u.deg cert.pTerms
    if !okSlice then false
    else
      let cPow := intPow (Int.ofNat u.cDen) u.deg
      let pDenI := Int.ofNat cert.pDen
      let tauDenI := Int.ofNat u.tauDen
      let uDenI := Int.ofNat u.uDen
      let q0 := withInt (cPow * pDenI * tauDenI * u.uNum) id
      let q2 := withInt (-(cPow * pDenI * (tauDenI - u.tauNum) * uDenI)) id
      let qPoly := polyAdd (polyScale (tauDenI * uDenI) pv) [q0, 0, q2]
      checkPolyNonneg01 qPoly u.tree

/-! ## 5. Fast Single-Pass GMP `Quad4` Kronecker Checker (`SqrtSOSCertKron`) -/

/-- Canonical 4-component Kronecker-packed element `q00 + q10 w_u + q01 w_v + q11 w_u w_v`
of `ℤ[s_u, d_u, s_v, d_v][w_u, w_v] / ⟨w_u² - (d_u² - 2 s_u w_u), w_v² - (d_v² - 2 s_v w_v)⟩`. -/
structure Quad4 where
  q00 : Int
  q10 : Int
  q01 : Int
  q11 : Int
  deriving Repr

def q4Zero : Quad4 := ⟨0, 0, 0, 0⟩

def q4Eq (a b : Quad4) : Bool :=
  band (intEq a.q00 b.q00)
    (band (intEq a.q10 b.q10)
      (band (intEq a.q01 b.q01)
        (intEq a.q11 b.q11)))

def q4Add (a b : Quad4) : Quad4 :=
  withInt (Int.add a.q00 b.q00) fun r00 =>
  withInt (Int.add a.q10 b.q10) fun r10 =>
  withInt (Int.add a.q01 b.q01) fun r01 =>
  withInt (Int.add a.q11 b.q11) fun r11 =>
    ⟨r00, r10, r01, r11⟩

def q4Scale (c : Int) (a : Quad4) : Quad4 :=
  withInt (Int.mul c a.q00) fun r00 =>
  withInt (Int.mul c a.q10) fun r10 =>
  withInt (Int.mul c a.q01) fun r01 =>
  withInt (Int.mul c a.q11) fun r11 =>
    ⟨r00, r10, r01, r11⟩

def mon6TotDeg (m : Mon6) : Nat :=
  m.1 + m.2.1 + m.2.2.1 + m.2.2.2.1 + m.2.2.2.2.1 + m.2.2.2.2.2

def mon6IsCanon (m : Mon6) : Bool :=
  band (Nat.ble m.2.2.2.2.1 1) (Nat.ble m.2.2.2.2.2 1)

def mon6OddD (m : Mon6) : Bool :=
  Nat.beq (Nat.mod (m.2.1 + m.2.2.2.1) 2) 1

def slot6Base (s1 s2 s3 : Nat) (m : Mon6) : Nat :=
  slot4 s1 s2 s3 (m.1, m.2.1, m.2.2.1, m.2.2.2.1)

/-- Add a canonical (`wu, wv ≤ 1`) monomial `c * m` into a `Quad4`. -/
def q4AddCanonMon (B s1 s2 s3 : Nat) (m : Mon6) (c : Int) (q : Quad4) : Quad4 :=
  if intEq c 0 then q
  else
    let t := intShiftLeft c (Nat.mul B (slot6Base s1 s2 s3 m))
    match m.2.2.2.2.1, m.2.2.2.2.2 with
    | 0, 0 => withInt (Int.add q.q00 t) fun v => ⟨v, q.q10, q.q01, q.q11⟩
    | 1, 0 => withInt (Int.add q.q10 t) fun v => ⟨q.q00, v, q.q01, q.q11⟩
    | 0, 1 => withInt (Int.add q.q01 t) fun v => ⟨q.q00, q.q10, v, q.q11⟩
    | _, _ => withInt (Int.add q.q11 t) fun v => ⟨q.q00, q.q10, q.q01, v⟩

/-- Add a canonical monomial `c * m` into BOTH `(qPos, qNeg)` (negating `(d_u, d_v)` in `qNeg`). -/
def q4AddCanonMonBoth (B s1 s2 s3 : Nat) (m : Mon6) (c : Int) (qp qn : Quad4) : Quad4 × Quad4 :=
  if intEq c 0 then (qp, qn)
  else
    let t := intShiftLeft c (Nat.mul B (slot6Base s1 s2 s3 m))
    let tn := if mon6OddD m then Int.neg t else t
    match m.2.2.2.2.1, m.2.2.2.2.2 with
    | 0, 0 =>
      withInt (Int.add qp.q00 t) fun vp =>
      withInt (Int.add qn.q00 tn) fun vn =>
        (⟨vp, qp.q10, qp.q01, qp.q11⟩, ⟨vn, qn.q10, qn.q01, qn.q11⟩)
    | 1, 0 =>
      withInt (Int.add qp.q10 t) fun vp =>
      withInt (Int.add qn.q10 tn) fun vn =>
        (⟨qp.q00, vp, qp.q01, qp.q11⟩, ⟨qn.q00, vn, qn.q01, qn.q11⟩)
    | 0, 1 =>
      withInt (Int.add qp.q01 t) fun vp =>
      withInt (Int.add qn.q01 tn) fun vn =>
        (⟨qp.q00, qp.q10, vp, qp.q11⟩, ⟨qn.q00, qn.q10, vn, qn.q11⟩)
    | _, _ =>
      withInt (Int.add qp.q11 t) fun vp =>
      withInt (Int.add qn.q11 tn) fun vn =>
        (⟨qp.q00, qp.q10, qp.q01, vp⟩, ⟨qn.q00, qn.q10, qn.q01, vn⟩)

/-- Multiply `(a0 + a1 w_u)(b0 + b1 w_u)` modulo `w_u² = d_u² - 2 s_u w_u`. -/
def mulWuKron (B s1 : Nat) (a0 a1 b0 b1 : Int) : Int × Int :=
  withInt (Int.mul a1 b1) fun p11 =>
  withInt (Int.add (Int.mul a0 b0) (intShiftLeft p11 (Nat.mul (Nat.mul 2 B) s1))) fun r0 =>
  withInt (Int.sub (Int.add (Int.mul a0 b1) (Int.mul a1 b0)) (intShiftLeft (Int.mul 2 p11) B)) fun r1 =>
    (r0, r1)

/-- Multiply two `Quad4` elements modulo `⟨w_u² - (d_u² - 2 s_u w_u), w_v² - (d_v² - 2 s_v w_v)⟩`. -/
def q4Mul (B s1 s2 s3 : Nat) (a b : Quad4) : Quad4 :=
  let (p00_0, p00_1) := mulWuKron B s1 a.q00 a.q10 b.q00 b.q10
  let (p11_0, p11_1) := mulWuKron B s1 a.q01 a.q11 b.q01 b.q11
  let (p01_0, p01_1) := mulWuKron B s1 a.q00 a.q10 b.q01 b.q11
  let (p10_0, p10_1) := mulWuKron B s1 a.q01 a.q11 b.q00 b.q10
  let sdv2 := Nat.mul (Nat.mul 2 B) s3
  let ssv := Nat.mul B s2
  withInt (Int.add p00_0 (intShiftLeft p11_0 sdv2)) fun r00 =>
  withInt (Int.add p00_1 (intShiftLeft p11_1 sdv2)) fun r10 =>
  withInt (Int.sub (Int.add p01_0 p10_0) (intShiftLeft (Int.mul 2 p11_0) ssv)) fun r01 =>
  withInt (Int.sub (Int.add p01_1 p10_1) (intShiftLeft (Int.mul 2 p11_1) ssv)) fun r11 =>
    ⟨r00, r10, r01, r11⟩

/-- Square a `Quad4` element modulo `I` (uses only 3 `mulWuKron` calls = 9 GMP muls!). -/
def q4Sq (B s1 s2 s3 : Nat) (a : Quad4) : Quad4 :=
  let (p00_0, p00_1) := mulWuKron B s1 a.q00 a.q10 a.q00 a.q10
  let (p11_0, p11_1) := mulWuKron B s1 a.q01 a.q11 a.q01 a.q11
  let (p01_0, p01_1) := mulWuKron B s1 a.q00 a.q10 a.q01 a.q11
  let sdv2 := Nat.mul (Nat.mul 2 B) s3
  let ssv := Nat.mul B s2
  withInt (Int.add p00_0 (intShiftLeft p11_0 sdv2)) fun r00 =>
  withInt (Int.add p00_1 (intShiftLeft p11_1 sdv2)) fun r10 =>
  withInt (Int.sub (Int.mul 2 p01_0) (intShiftLeft (Int.mul 2 p11_0) ssv)) fun r01 =>
  withInt (Int.sub (Int.mul 2 p01_1) (intShiftLeft (Int.mul 2 p11_1) ssv)) fun r11 =>
    ⟨r00, r10, r01, r11⟩

/-- Fast Kronecker `SqrtSOS` block storing pre-transposed columns `cCols` and invariance flag `inv`. -/
structure SqrtSOSBlockKron where
  mult : List Lin6
  basis : List Mon6
  inv : Bool
  cScale : Int
  cCols : List (List Int)
  rScale : Int
  rDiag : List Int
  rOff : List (Nat × Nat × Int)
  deriving Repr

/-- Complete fast GMP `Quad4` Kronecker 4D mod-ideal SOS certificate. -/
structure SqrtSOSCertKron where
  deg : Nat
  bits : Nat
  rNum : Int
  rDen : Nat
  pDen : Nat
  lhsScale : Nat
  pTerms : List (Nat × Nat × Int)
  blocks : List SqrtSOSBlockKron
  deriving Repr

def sparse6L1Aux : List (Mon6 × Int) → Nat → Nat
  | [], acc => acc
  | (_, c) :: rest, acc => withNat (acc + c.natAbs) (sparse6L1Aux rest)

def allBasis6Ok (D multLen : Nat) : List Mon6 → Bool
  | [] => true
  | m :: ms =>
    band (mon6IsCanon m)
      (band (Nat.ble (2 * mon6TotDeg m + multLen) D)
        (allBasis6Ok D multLen ms))

def allEvenDMult6 : List (Mon6 × Int) → Bool
  | [] => true
  | (m, _) :: rest => band (!mon6OddD m) (allEvenDMult6 rest)

def allSameParity6 (par : Bool) : List Mon6 → Bool
  | [] => true
  | m :: ms => band (mon6OddD m == par) (allSameParity6 par ms)

def checkSqrtBlockInvOk (multTerms : List (Mon6 × Int)) (basis : List Mon6) : Bool :=
  band (allEvenDMult6 multTerms)
    (match basis with
     | [] => true
     | m0 :: ms => allSameParity6 (mon6OddD m0) ms)

def checkSqrtBlockStructKron (D : Nat) (blk : SqrtSOSBlockKron) (multTerms : List (Mon6 × Int)) : Bool :=
  let m := blk.basis.length
  band (intNonneg blk.cScale)
    (band (intNonneg blk.rScale)
      (band (allColsLen m blk.cCols)
        (band (Nat.beq blk.rDiag.length m)
          (band (checkDiagDom blk.rDiag blk.rOff)
            (band (allBasis6Ok D blk.mult.length blk.basis)
              (if blk.inv then checkSqrtBlockInvOk multTerms blk.basis else true))))))

/-- Conservative `L_1` majorant for `2 * lhsScale * rDen * pDen * Δ_r[P(√a, √b)]` mod `I`. -/
def lhsSqrtL1Aux (scale2RDen : Nat) : List (Nat × Nat × Int) → Nat → Nat
  | [], acc => acc
  | (i, j, c) :: rest, acc =>
    -- Pos part ≤ 2^(i+j), Neg part ≤ 4 * 2^(i/2 + j/2) ≤ 4 * 2^(i+j) -> total ≤ 5 * 2^(i+j)!
    let term := 5 * scale2RDen * c.natAbs * Nat.shiftLeft 1 (i + j)
    withNat (acc + term) (lhsSqrtL1Aux scale2RDen rest)

/-- Conservative `L_1` majorant for one `SqrtSOSBlockKron` (`g(+) Q(+) + g(-) Q(-)` mod `I`). -/
def sqrtBlockKronL1 (multTerms : List (Mon6 × Int)) (blk : SqrtSOSBlockKron) : Nat :=
  let gMaj := sparse6L1Aux multTerms 0
  let cMaj := 9 * blk.cScale.natAbs * sumColL1SqAux blk.cCols 0
  let rMaj := 9 * blk.rScale.natAbs * (listIntL1 blk.rDiag + 2 * rOffL1Aux blk.rOff 0)
  18 * gMaj * (cMaj + rMaj)

/-! ### Evaluating `2 * lhsScale * rDen * pDen * Δ_r[P(√a, √b)]` in `Quad4` -/

def evalSqrtPosKronQ (B s1 s2 s3 : Nat) (rNum rDen c2 : Int) (i j p : Nat) : Nat → Quad4 → Quad4
  | 0, acc =>
    if Nat.beq (Nat.mod p 2) 0 then
      let w := c2 * rDen * Int.ofNat (chooseNat i p)
      q4AddCanonMon B s1 s2 s3 (i - p, p, j, 0, 0, 0) w acc
    else acc
  | q + 1, acc =>
    let q' := q + 1
    let acc1 := evalSqrtPosKronQ B s1 s2 s3 rNum rDen c2 i j p q acc
    let pOdd := Nat.beq (Nat.mod p 2) 1
    let qOdd := Nat.beq (Nat.mod q' 2) 1
    if Bool.and (!pOdd) (!qOdd) then
      let w := c2 * rDen * Int.ofNat (chooseNat i p * chooseNat j q')
      q4AddCanonMon B s1 s2 s3 (i - p, p, j - q', q', 0, 0) w acc1
    else if Bool.and pOdd qOdd then
      let w := c2 * rNum * Int.ofNat (chooseNat i p * chooseNat j q')
      q4AddCanonMon B s1 s2 s3 (i - p, p, j - q', q', 0, 0) w acc1
    else acc1

def evalSqrtPosKronP (B s1 s2 s3 : Nat) (rNum rDen c2 : Int) (i j : Nat) : Nat → Quad4 → Quad4
  | 0, acc => evalSqrtPosKronQ B s1 s2 s3 rNum rDen c2 i j 0 j acc
  | p + 1, acc =>
    let acc1 := evalSqrtPosKronP B s1 s2 s3 rNum rDen c2 i j p acc
    evalSqrtPosKronQ B s1 s2 s3 rNum rDen c2 i j (p + 1) j acc1

def evalSqrtNegKronLeaf (B s1 s2 s3 : Nat) (w : Int) (su du sv dv eu ev : Nat) (acc : Quad4) : Quad4 :=
  match eu, ev with
  | 0, 0 =>
    q4AddCanonMon B s1 s2 s3 (su, du, sv, dv, 0, 0) w acc
  | 1, 0 =>
    let a1 := q4AddCanonMon B s1 s2 s3 (su + 1, du, sv, dv, 0, 0) w acc
    q4AddCanonMon B s1 s2 s3 (su, du, sv, dv, 1, 0) w a1
  | 0, 1 =>
    let a1 := q4AddCanonMon B s1 s2 s3 (su, du, sv + 1, dv, 0, 0) w acc
    q4AddCanonMon B s1 s2 s3 (su, du, sv, dv, 0, 1) w a1
  | _, _ =>
    let a1 := q4AddCanonMon B s1 s2 s3 (su + 1, du, sv + 1, dv, 0, 0) w acc
    let a2 := q4AddCanonMon B s1 s2 s3 (su + 1, du, sv, dv, 0, 1) w a1
    let a3 := q4AddCanonMon B s1 s2 s3 (su, du, sv + 1, dv, 1, 0) w a2
    q4AddCanonMon B s1 s2 s3 (su, du, sv, dv, 1, 1) w a3

def evalSqrtNegKronKv (B s1 s2 s3 : Nat) (neg_c2_rDen : Int) (nu nv eu ev ku : Nat) :
    Nat → Quad4 → Quad4
  | 0, acc =>
    let w := neg_c2_rDen * Int.ofNat (chooseNat nu ku)
    evalSqrtNegKronLeaf B s1 s2 s3 w (2 * (nu - ku)) (2 * ku) (2 * nv) 0 eu ev acc
  | kv + 1, acc =>
    let kv' := kv + 1
    let acc1 := evalSqrtNegKronKv B s1 s2 s3 neg_c2_rDen nu nv eu ev ku kv acc
    let w := neg_c2_rDen * Int.ofNat (chooseNat nu ku * chooseNat nv kv')
    evalSqrtNegKronLeaf B s1 s2 s3 w (2 * (nu - ku)) (2 * ku) (2 * (nv - kv')) (2 * kv') eu ev acc1

def evalSqrtNegKronKu (B s1 s2 s3 : Nat) (neg_c2_rDen : Int) (nu nv eu ev : Nat) :
    Nat → Quad4 → Quad4
  | 0, acc => evalSqrtNegKronKv B s1 s2 s3 neg_c2_rDen nu nv eu ev 0 nv acc
  | ku + 1, acc =>
    let acc1 := evalSqrtNegKronKu B s1 s2 s3 neg_c2_rDen nu nv eu ev ku acc
    evalSqrtNegKronKv B s1 s2 s3 neg_c2_rDen nu nv eu ev (ku + 1) nv acc1

def evalSqrtLhsKron (B s1 s2 s3 : Nat) (rNum : Int) (rDen lhsScale : Nat)
    (pTerms : List (Nat × Nat × Int)) : Quad4 :=
  let rDenI := Int.ofNat rDen
  let scale2 := Int.ofNat (2 * lhsScale)
  pTerms.foldl (fun acc (i, j, c) =>
    withInt (scale2 * c) fun c2 =>
      let a1 := evalSqrtPosKronP B s1 s2 s3 rNum rDenI c2 i j i acc
      withInt (-(c2 * rDenI)) fun ncr =>
        evalSqrtNegKronKu B s1 s2 s3 ncr (i / 2) (j / 2) (i % 2) (j % 2) (i / 2) a1) q4Zero

/-! ### Evaluating `SqrtSOSBlockKron` in `Quad4` -/

def evalSqrtColPosAux (B s1 s2 s3 : Nat) : List Int → List Mon6 → Quad4 → Quad4
  | c :: cs, m :: ms, acc =>
    evalSqrtColPosAux B s1 s2 s3 cs ms (q4AddCanonMon B s1 s2 s3 m c acc)
  | _, _, acc => acc

def sumSqrtColsPosAux (B s1 s2 s3 : Nat) (basis : List Mon6) : List (List Int) → Quad4 → Quad4
  | [], acc => acc
  | col :: cols, acc =>
    let v := evalSqrtColPosAux B s1 s2 s3 col basis q4Zero
    sumSqrtColsPosAux B s1 s2 s3 basis cols (q4Add acc (q4Sq B s1 s2 s3 v))

def evalSqrtColBothAux (B s1 s2 s3 : Nat) : List Int → List Mon6 → Quad4 → Quad4 → Quad4 × Quad4
  | c :: cs, m :: ms, ap, an =>
    let (ap', an') := q4AddCanonMonBoth B s1 s2 s3 m c ap an
    evalSqrtColBothAux B s1 s2 s3 cs ms ap' an'
  | _, _, ap, an => (ap, an)

def sumSqrtColsBothAux (B s1 s2 s3 : Nat) (basis : List Mon6) :
    List (List Int) → Quad4 → Quad4 → Quad4 × Quad4
  | [], sp, sn => (sp, sn)
  | col :: cols, sp, sn =>
    let (vp, vn) := evalSqrtColBothAux B s1 s2 s3 col basis q4Zero q4Zero
    sumSqrtColsBothAux B s1 s2 s3 basis cols
      (q4Add sp (q4Sq B s1 s2 s3 vp)) (q4Add sn (q4Sq B s1 s2 s3 vn))

/-- Add a reduced list `reduceTerm6 mRaw c` into `Quad4` (`pos` only). -/
def q4AddReducedPos (B s1 s2 s3 : Nat) (terms : List (Mon6 × Int)) (acc : Quad4) : Quad4 :=
  terms.foldl (fun a (m, c) => q4AddCanonMon B s1 s2 s3 m c a) acc

/-- Add a reduced list `reduceTerm6 mRaw c` into `(qPos, qNeg)`. -/
def q4AddReducedBoth (B s1 s2 s3 : Nat) (terms : List (Mon6 × Int)) (ap an : Quad4) : Quad4 × Quad4 :=
  terms.foldl (fun (p, n) (m, c) => q4AddCanonMonBoth B s1 s2 s3 m c p n) (ap, an)

def evalSqrtRDiagPosAux (B s1 s2 s3 : Nat) : List Int → List Mon6 → Quad4 → Quad4
  | d :: ds, m :: ms, acc =>
    if intEq d 0 then evalSqrtRDiagPosAux B s1 s2 s3 ds ms acc
    else
      let acc' := q4AddReducedPos B s1 s2 s3 (reduceTerm6 (mulMon6Raw m m) d) acc
      evalSqrtRDiagPosAux B s1 s2 s3 ds ms acc'
  | _, _, acc => acc

def evalSqrtROffPosAux (B s1 s2 s3 : Nat) (basis : List Mon6) :
    List (Nat × Nat × Int) → Quad4 → Quad4
  | [], acc => acc
  | (i, j, v) :: rest, acc =>
    if intEq v 0 then evalSqrtROffPosAux B s1 s2 s3 basis rest acc
    else
      let mRaw := mulMon6Raw (getMon6D basis i) (getMon6D basis j)
      let acc' := q4AddReducedPos B s1 s2 s3 (reduceTerm6 mRaw (Int.mul 2 v)) acc
      evalSqrtROffPosAux B s1 s2 s3 basis rest acc'

def evalSqrtROffBothAux (B s1 s2 s3 : Nat) (basis : List Mon6) :
    List (Nat × Nat × Int) → Quad4 → Quad4 → Quad4 × Quad4
  | [], ap, an => (ap, an)
  | (i, j, v) :: rest, ap, an =>
    if intEq v 0 then evalSqrtROffBothAux B s1 s2 s3 basis rest ap an
    else
      let mRaw := mulMon6Raw (getMon6D basis i) (getMon6D basis j)
      let (ap', an') := q4AddReducedBoth B s1 s2 s3 (reduceTerm6 mRaw (Int.mul 2 v)) ap an
      evalSqrtROffBothAux B s1 s2 s3 basis rest ap' an'

def evalSqrtBlockKron (B s1 s2 s3 : Nat) (multTerms : List (Mon6 × Int)) (blk : SqrtSOSBlockKron) :
    Quad4 :=
  if blk.inv then
    let gp := q4AddReducedPos B s1 s2 s3 multTerms q4Zero
    let cp := sumSqrtColsPosAux B s1 s2 s3 blk.basis blk.cCols q4Zero
    let rd := evalSqrtRDiagPosAux B s1 s2 s3 blk.rDiag blk.basis q4Zero
    let ro := evalSqrtROffPosAux B s1 s2 s3 blk.basis blk.rOff q4Zero
    let qp := q4Add (q4Scale blk.cScale cp) (q4Scale blk.rScale (q4Add rd ro))
    q4Scale 2 (q4Mul B s1 s2 s3 gp qp)
  else
    let (gp, gn) := q4AddReducedBoth B s1 s2 s3 multTerms q4Zero q4Zero
    let (cp, cn) := sumSqrtColsBothAux B s1 s2 s3 blk.basis blk.cCols q4Zero q4Zero
    let rd := evalSqrtRDiagPosAux B s1 s2 s3 blk.rDiag blk.basis q4Zero
    let (rop, ron) := evalSqrtROffBothAux B s1 s2 s3 blk.basis blk.rOff q4Zero q4Zero
    let qp := q4Add (q4Scale blk.cScale cp) (q4Scale blk.rScale (q4Add rd rop))
    let qn := q4Add (q4Scale blk.cScale cn) (q4Scale blk.rScale (q4Add rd ron))
    q4Add (q4Mul B s1 s2 s3 gp qp) (q4Mul B s1 s2 s3 gn qn)

def checkAndEvalSqrtBlocksKron (D B s1 s2 s3 : Nat) :
    List SqrtSOSBlockKron → Quad4 → Nat → Quad4 × Nat × Bool
  | [], accVal, accMaj => (accVal, accMaj, true)
  | blk :: rest, accVal, accMaj =>
    let multTerms := expandLin6Prod blk.mult
    if !checkSqrtBlockStructKron D blk multTerms then (accVal, accMaj, false)
    else
      let bv := evalSqrtBlockKron B s1 s2 s3 multTerms blk
      let bm := sqrtBlockKronL1 multTerms blk
      let v' := q4Add accVal bv
      withNat (accMaj + bm) fun m' =>
        checkAndEvalSqrtBlocksKron D B s1 s2 s3 rest v' m'

/-- Complete pure-kernel fast GMP `Quad4` Kronecker verifier for a 4D mod-ideal `SqrtSOSCertKron`. -/
def checkSqrtSOSCertKron (cert : SqrtSOSCertKron) : Bool :=
  let okParams :=
    band (Nat.blt 0 cert.rDen)
      (band (intNonneg cert.rNum)
        (band (intLe cert.rNum (Int.ofNat cert.rDen))
          (band (Nat.blt 0 cert.pDen)
            (band (Nat.blt 0 cert.lhsScale)
              (band (Nat.blt 0 cert.bits)
                (band (allPTermsDegOk cert.deg cert.pTerms)
                  (checkSqrtCorners cert.pDen cert.pTerms)))))))
  if !okParams then false
  else
    let base := cert.deg + 1
    let s1 := base
    let s2 := s1 * base
    let s3 := s2 * base
    let (rhsVal, rhsMaj, okBlks) := checkAndEvalSqrtBlocksKron cert.deg cert.bits s1 s2 s3 cert.blocks q4Zero 0
    if !okBlks then false
    else
      let lhsMaj := lhsSqrtL1Aux (2 * cert.lhsScale * cert.rDen) cert.pTerms 0
      if !Nat.blt (lhsMaj + rhsMaj) (Nat.shiftLeft 1 cert.bits) then false
      else
        let lhsVal := evalSqrtLhsKron cert.bits s1 s2 s3 cert.rNum cert.rDen cert.lhsScale cert.pTerms
        q4Eq lhsVal rhsVal

/-- Exact 1D Legendre-dual upper bound verifier for a `SqrtSOSCertKron`. -/
def checkSqrtU1DKron (cert : SqrtSOSCertKron) (u : SqrtU1DCert) : Bool :=
  let okP :=
    band (Nat.blt 0 cert.pDen)
      (band (Nat.blt 0 u.muDen)
        (band (Nat.blt 0 u.cDen)
          (band (Nat.blt 0 u.tauDen)
            (band (Nat.blt 0 u.uDen)
              (band (Nat.blt 1 u.deg)
                (checkSqrtMuBounds u))))))
  if !okP then false
  else
    let (pv, okSlice) := sqrtSliceVLo u.cLoNum u.cHiNum u.cDen u.deg cert.pTerms
    if !okSlice then false
    else
      let cPow := intPow (Int.ofNat u.cDen) u.deg
      let pDenI := Int.ofNat cert.pDen
      let tauDenI := Int.ofNat u.tauDen
      let uDenI := Int.ofNat u.uDen
      let q0 := withInt (cPow * pDenI * tauDenI * u.uNum) id
      let q2 := withInt (-(cPow * pDenI * (tauDenI - u.tauNum) * uDenI)) id
      let qPoly := polyAdd (polyScale (tauDenI * uDenI) pv) [q0, 0, q2]
      checkPolyNonneg01 qPoly u.tree

end YuQ9.Ell.SqrtIdealSOSEval


