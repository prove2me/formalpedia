-- Prove2me | solution 1 for GlobalTheory.TorsionForm.Gauge.NablaConj.nablaE_gauge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T22:04:54.246302+00:00
-- url     : https://prove2.me/submissions/59bdce83-fd3a-42c5-827b-df07fe8acec3

import Mathlib
import Definitions.hex_d0.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameAtApply
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_1c.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapComp
import Definitions.hex_50.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodMapMoebiusDenomUnit
import Definitions.hex_bd.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameMapContraction
import Definitions.hex_3e.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameMapWedgeCompat
import Definitions.hex_5d.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReframeVerticalDerivative
import Definitions.hex_b7.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FderivReframeHorizontalStatement
import Definitions.hex_2f.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MoebImaginaryPartTransformStatement
import Definitions.hex_c6.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaGaugeReframeCompat
import Theorems.hex_95.hex_a5.Thm_GlobalTheory_TorsionForm_Gauge_NablaConj_extMap_der
import Theorems.hex_f5.hex_f2.Thm_GlobalTheory_TorsionForm_Gauge_NablaConj_extMap_fderiv
import Theorems.hex_f9.hex_60.Thm_GlobalTheory_TorsionForm_Gauge_NablaConj_mder_mul
import Theorems.hex_d9.hex_80.Thm_GlobalTheory_TorsionForm_Gauge_NablaConj_diff_mul
import Theorems.hex_6d.hex_97.Thm_GlobalTheory_TorsionForm_Gauge_NablaConj_mder_conjTranspose
import Theorems.hex_22.hex_98.Thm_GlobalTheory_TorsionForm_Gauge_NablaConj_fibMat_mul_fibZero
import Theorems.hex_c8.hex_2c.Thm_GlobalTheory_TorsionForm_Gauge_NablaConj_fibZero_mul_fibMat
import Theorems.hex_c2.hex_fe.Thm_GlobalTheory_TorsionForm_Gauge_NablaConj_der_fibZero
import Theorems.hex_68.hex_49.Thm_GlobalTheory_TorsionForm_Gauge_NablaConj_der_fibZero_add
import Theorems.hex_ff.hex_80.Thm_GlobalTheory_TorsionForm_Gauge_NablaConj_der_fibZero_smul
import Theorems.hex_dc.hex_27.Thm_GlobalTheory_TorsionForm_Gauge_NablaConj_diff_fibMat
import Theorems.hex_86.hex_ef.Thm_GlobalTheory_TorsionForm_Gauge_NablaConj_mder_fibMat
import Theorems.hex_4c.hex_03.Thm_GlobalTheory_TorsionForm_Gauge_NablaConj_mder_fst
import Theorems.hex_f6.hex_c3.Thm_GlobalTheory_TorsionForm_Gauge_NablaConj_mder_congr
import Theorems.hex_01.hex_8c.Thm_GlobalTheory_TorsionForm_Gauge_NablaConj_mder_I
import Theorems.hex_cc.hex_71.Thm_GlobalTheory_TorsionForm_Gauge_NablaConj_dmat_eq
import Theorems.hex_ff.hex_3c.Thm_GlobalTheory_TorsionForm_Gauge_NablaConj_d01_comp_continuousLinearMap
import Theorems.hex_9e.hex_ad.Thm_GlobalTheory_TorsionForm_Gauge_NablaConj_d10_comp_continuousLinearMap
import Theorems.hex_16.hex_f5.Thm_GlobalTheory_TorsionForm_Gauge_NablaConj_d10_comp_of_differentiableAt
import Theorems.hex_5d.hex_5b.Thm_GlobalTheory_TorsionForm_Gauge_NablaConj_alg1
import Theorems.hex_34.hex_37.Thm_GlobalTheory_TorsionForm_Gauge_NablaConj_alg2
import Theorems.hex_53.hex_c2.Thm_GlobalTheory_ReframeVert_differentiableAt_den_apply
import Theorems.hex_e6.hex_fc.Thm_GlobalTheory_ReframeVert_differentiableAt_inv_apply
import Theorems.hex_63.hex_cc.Thm_GlobalTheory_ReframeVert_reframe_vert
import Theorems.hex_6a.hex_25.Thm_GlobalTheory_SiegelAction_den_isUnit_of_isPeriodMap
import Theorems.hex_52.hex_dd.Thm_GlobalTheory_T_fderiv_reframe_horizontal
import Theorems.hex_24.hex_5b.Thm_GlobalTheory_T_moeb_imaginary_part_transform
import Theorems.hex_10.hex_2b.Thm_GlobalTheory_TorsionForm_FrameWedge_frameMap_wedge
import Theorems.hex_20.hex_40.Thm_GlobalTheory_TorsionForm_Pullback_nablaE_eq_sum


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge
open scoped ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge GlobalTheory.TorsionForm.Gauge.NablaConj
open GlobalTheory.ExtFunctor
namespace GlobalTheory.TorsionForm.Gauge.NablaConj
theorem _root_.solution : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {g n : ℕ} (B : Set E) (τ : E → Matrix (Fin g) (Fin g) ℂ) (γ : Sp g) (h : Pt E g → ℝ)
    (β : Fin n → E) (s : Pt E g → Ext (n + n + g)), IsPeriodMap B τ →
    IsPeriodMap B (fun b => moeb γ (τ b)) → ContDiffOn ℝ ∞ h (cov B g) →
    (∀ P ∈ cov B g, 0 < h P) → DifferentiableOn ℝ s (cov B g) →
    ∀ P ∈ cov B g, nablaE τ (fun Q => h (reframe τ γ Q)) β (gauge n τ γ s) P =
      frameAt n τ γ P.1 (nablaE (fun b => moeb γ (τ b)) h β s (reframe τ γ P)) := by
  intro E _ _ _ g n B τ γ h β s hτ hτ' hh hpos hs P hP
  have hb : P.1 ∈ B := hP.1
  have hcovOpen : IsOpen (cov B g) := hτ.1.prod isOpen_univ
  have hRP : reframe τ γ P ∈ cov B g := ⟨hb, trivial⟩
  have hDu : ∀ b ∈ B, IsUnit (den γ (τ b)) := GlobalTheory.SiegelAction.den_isUnit_of_isPeriodMap B τ γ hτ'
  have hD : IsUnit (den γ (τ P.1)) := hDu P.1 hb
  have hDd : IsUnit (den γ (τ P.1)).det := (Matrix.isUnit_iff_isUnit_det _).1 hD
  obtain ⟨hRc, -⟩ := GlobalTheory.ReframeVert.reframe_vert B τ γ hτ hτ' P hP
  have hsR : DifferentiableAt ℝ s (reframe τ γ P) := hs.differentiableAt (hcovOpen.mem_nhds hRP)
  have hu : DifferentiableAt ℝ (fun Q => s (reframe τ γ Q)) P := hsR.comp P (hRc.restrictScalars ℝ)
  have hhR : DifferentiableAt ℝ h (reframe τ γ P) :=
    ((hh.contDiffAt (hcovOpen.mem_nhds hRP)).differentiableAt (by simp))
  have hlog : DifferentiableAt ℝ (fun Q => (Real.log (h Q) : ℂ)) (reframe τ γ P) :=
    Complex.ofRealCLM.differentiableAt.comp _ (hhR.log (hpos _ hRP).ne')

  set b := P.1 with hbdef
  set τ' : E → Matrix (Fin g) (Fin g) ℂ := fun b => moeb γ (τ b) with hτ'def
  set Dinv : E → Matrix (Fin g) (Fin g) ℂ := fun b => (den γ (τ b))⁻¹ with hDinv
  set φ : E → Matrix (Fin g) (Fin g) ℂ := fun b => (Dinv b)ᴴ with hφdef
  set Φ := frameAt n τ γ b with hΦ
  have hΦe : Φ = extMap (fibMat n (φ b)) := rfl
  have hDi : ∀ i k, DifferentiableAt ℂ (fun b => Dinv b i k) b := fun i k =>
    GlobalTheory.ReframeVert.differentiableAt_inv_apply _ b
      (fun i j => GlobalTheory.ReframeVert.differentiableAt_den_apply B τ γ hτ hb i j) hD i k
  have hDiR : ∀ i k, DifferentiableAt ℝ (fun b => Dinv b i k) b := fun i k => (hDi i k).restrictScalars ℝ
  have hφd : ∀ i k, DifferentiableAt ℝ (fun b => φ b i k) b := fun i k => (hDiR k i).star
  have hφQ : ∀ i k, DifferentiableAt ℝ (fun Q : Pt E g => φ Q.1 i k) P := fun i k =>
    DifferentiableAt.comp (g := fun b => φ b i k) (f := Prod.fst) P (hφd i k) differentiableAt_fst
  have hφu : IsUnit (φ b).det := by
    simp only [hφdef, Matrix.det_conjTranspose, isUnit_star]
    exact (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.isUnit_nonsing_inv_det _ hDd |>
      (Matrix.isUnit_iff_isUnit_det _).2)

  set K : E → Matrix (Fin g) (Fin g) ℂ := fun v => (φ b)⁻¹ * mder φ b v with hK
  have hφI : ∀ v, mder φ b (Complex.I • v) = (-Complex.I) • mder φ b v := by
    intro v
    simp only [hφdef]
    rw [mder_conjTranspose _ _ _ hDiR, mder_conjTranspose _ _ _ hDiR, mder_I _ _ _ hDi,
      Matrix.conjTranspose_smul]
    simp [Complex.star_def]
  have hKI : ∀ v, K (Complex.I • v) = (-Complex.I) • K v := by
    intro v; simp only [hK, hφI, Matrix.mul_smul]
  have hG : ∀ w : Pt E g, fderiv ℝ (gauge n τ γ s) P w =
      der (fibZero n (K w.1)) (Φ (s (reframe τ γ P))) +
        Φ (fderiv ℝ (fun Q => s (reframe τ γ Q)) P w) := by
    intro w
    have e : gauge n τ γ s = fun Q => extMap (fibMat n (φ Q.1)) (s (reframe τ γ Q)) := rfl
    have hM : mder (fun Q : Pt E g => fibMat n (φ Q.1)) P w = fibMat n (φ b) * fibZero n (K w.1) := by
      have h1 := mder_fibMat n (fun Q : Pt E g => φ Q.1) P w
      rw [h1, mder_fst _ _ _ hφd, fibMat_mul_fibZero, hK, ← Matrix.mul_assoc,
        Matrix.mul_nonsing_inv _ hφu, Matrix.one_mul]
    rw [e, extMap_fderiv (fun Q : Pt E g => fibMat n (φ Q.1)) _ P (diff_fibMat n _ P hφQ) hu w _ hM]
    rfl

  have hd10 : ∀ x : Pt E g, d10 (gauge n τ γ s) P x = Φ (d10 (fun Q => s (reframe τ γ Q)) P x) := by
    intro x
    have ex : (Complex.I • x).1 = Complex.I • x.1 := rfl
    simp only [d10]
    rw [hG, hG, ex, hKI, der_fibZero_smul]
    simp only [map_add, map_sub, map_smul]
    match_scalars <;> ring_nf <;> simp only [Complex.I_sq] <;> ring
  have hd01 : ∀ x : Pt E g, d01 (gauge n τ γ s) P x =
      der (fibZero n (K x.1)) (Φ (s (reframe τ γ P))) + Φ (d01 (fun Q => s (reframe τ γ Q)) P x) := by
    intro x
    have ex : (Complex.I • x).1 = Complex.I • x.1 := rfl
    simp only [d01]
    rw [hG, hG, ex, hKI, der_fibZero_smul]
    simp only [map_add, map_smul]
    match_scalars <;> ring_nf <;> simp only [Complex.I_sq] <;> ring
  have hHol : ∀ v, Pullback.nabHol τ (fun Q => h (reframe τ γ Q)) (gauge n τ γ s) P v =
      Φ (Pullback.nabHol τ' h s (reframe τ γ P) v) := by
    intro v
    simp only [Pullback.nabHol, pointDifference]
    rw [hd10, d10_comp_continuousLinearMap s _ P _ hRc hsR,
      d10_comp_of_differentiableAt (fun Q => (Real.log (h Q) : ℂ)) _ P _ hRc hlog,
      GlobalTheory.T.fderiv_reframe_horizontal B τ γ hτ hτ' P hP v, map_add, map_smul]
    rfl

  have hYd : ∀ (T : E → Matrix (Fin g) (Fin g) ℂ), IsPeriodMap B T →
      ∀ i k, DifferentiableAt ℝ (fun b => imPart T b i k) b := by
    intro T hT i k
    have hTd : DifferentiableAt ℝ (fun b => T b i k) b :=
      ((hT.2.1 i k).differentiableAt (hT.1.mem_nhds hb)).restrictScalars ℝ
    exact Complex.ofRealCLM.differentiableAt.comp _ (Complex.imCLM.differentiableAt.comp _ hTd)
  have hYu : IsUnit (imPart τ b).det := by
    have e : imPart τ b = (Complex.ofRealHom).mapMatrix ((τ b).map Complex.im) := by
      ext i k; simp [imPart]
    rw [e, ← RingHom.map_det, isUnit_iff_ne_zero]
    exact Complex.ofReal_ne_zero.2 (hτ.2.2 b hb).2.det_pos.ne'
  have hev : (imPart τ') =ᶠ[𝓝 b] fun b' => φ b' * imPart τ b' * Dinv b' := by
    filter_upwards [hτ.1.mem_nhds hb] with b' hb'
    exact GlobalTheory.T.moeb_imaginary_part_transform γ (τ b') (hτ.2.2 b' hb').1 (hDu b' hb')
  have hDiu : IsUnit (Dinv b).det := Matrix.isUnit_nonsing_inv_det _ hDd
  have hmY' : ∀ u, mder (imPart τ') b u =
      (mder φ b u * imPart τ b + φ b * mder (imPart τ) b u) * Dinv b +
        φ b * imPart τ b * mder Dinv b u := by
    intro u
    rw [mder_congr hev, mder_mul _ _ _ _ (diff_mul _ _ _ hφd (hYd τ hτ)) hDiR,
      mder_mul _ _ _ _ hφd (hYd τ hτ)]
  have hA : ∀ v, ((Matrix.of fun a e => d01 (fun b' => imPart τ' b' a e) b v) * (imPart τ' b)⁻¹) * φ b =
      mder φ b v + φ b * ((Matrix.of fun a e => d01 (fun b' => imPart τ b' a e) b v) * (imPart τ b)⁻¹) := by
    intro v
    have e1 : (Matrix.of fun a e => d01 (fun b' => imPart τ' b' a e) b v) =
        mder φ b v * imPart τ b * Dinv b +
          φ b * (Matrix.of fun a e => d01 (fun b' => imPart τ b' a e) b v) * Dinv b := by
      rw [dmat_eq (imPart τ'), dmat_eq (imPart τ), hmY', hmY', hφI, mder_I _ _ _ hDi]
      exact alg1 _ _ _ _ _ _ _
    have e2 : (imPart τ' b)⁻¹ = (Dinv b)⁻¹ * (imPart τ b)⁻¹ * (φ b)⁻¹ := by
      rw [hev.eq_of_nhds, Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.mul_assoc]
    rw [e1, e2]
    exact alg2 _ _ _ _ _ _ _ _ (Matrix.mul_nonsing_inv _ hDiu) (Matrix.mul_nonsing_inv _ hYu)
      (Matrix.nonsing_inv_mul _ hφu)

  have hconn : ∀ (T : E → Matrix (Fin g) (Fin g) ℂ) (v : E) (w : Ext (n + n + g)), connForm T b v w =
      der (fibZero n ((Matrix.of fun a e => d01 (fun b' => imPart T b' a e) b v) * (imPart T b)⁻¹)) w := by
    intro T v w; rw [der_fibZero]; rfl
  have hAnti : ∀ v, Pullback.nabAnti τ (gauge n τ γ s) P v =
      Φ (Pullback.nabAnti τ' s (reframe τ γ P) v) := by
    intro v
    have hx1 : (hor τ P v).1 = v := rfl
    have hR1 : (reframe τ γ P).1 = b := rfl
    simp only [Pullback.nabAnti]
    rw [hd01, hx1, d01_comp_continuousLinearMap s _ P _ hRc hsR, GlobalTheory.T.fderiv_reframe_horizontal B τ γ hτ hτ' P hP v, map_add, hR1,
      hconn τ, hconn τ']
    have hfix : fibZero n ((Matrix.of fun a e => d01 (fun b' => imPart τ' b' a e) b v) *
          (imPart τ' b)⁻¹) * fibMat n (φ b) =
        fibMat n (φ b) * fibZero n (K v +
          (Matrix.of fun a e => d01 (fun b' => imPart τ b' a e) b v) * (imPart τ b)⁻¹) := by
      rw [fibZero_mul_fibMat, fibMat_mul_fibZero, hA, Matrix.mul_add]
      congr 2
      show _ = φ b * ((φ b)⁻¹ * mder φ b v)
      rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hφu, Matrix.one_mul]
    rw [hΦe, extMap_der _ _ _ hfix, der_fibZero_add, ← hΦe]
    change _ + _ + der _ (Φ (s (reframe τ γ P))) = _
    abel
  rw [Pullback.nablaE_eq_sum, Pullback.nablaE_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pullback.nabPiece]
  have hw := fun w => (GlobalTheory.TorsionForm.FrameWedge.frameMap_wedge n (den γ (τ b)) w).2 i
  rw [hHol, hAnti, map_add]
  exact congrArg₂ (· + ·) (hw _).1.symm (hw _).2.symm
end GlobalTheory.TorsionForm.Gauge.NablaConj
