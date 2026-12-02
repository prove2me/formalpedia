-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P5.zeta_entries
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T10:35:23.56815+00:00
-- url     : https://prove2.me/submissions/4b0a7de4-f68f-4f1e-8a99-384ad51dd127

import Definitions.hex_5b.hex_e8.Def_Formalism_HermitianCurvature_TopEntryWaveEquation
import Definitions.hex_57.hex_9f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TopTwistDensOfWaveQQ
import Definitions.hex_84.hex_6b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HasFDerivAtFsvSelf
import Definitions.hex_c0.hex_90.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TopTwistDensOfZeta
import Theorems.hex_39.hex_0a.Thm_Formalism_FourierDecayAlt_P5_pr_add_fst
import Theorems.hex_fc.hex_b0.Thm_Formalism_FourierDecayAlt_P5_pr_add_snd
import Theorems.hex_8d.hex_2d.Thm_Formalism_FourierDecayAlt_P5_pr_alg_fst
import Theorems.hex_ad.hex_f7.Thm_Formalism_FourierDecayAlt_P5_pr_alg_snd
import Theorems.hex_a6.hex_6c.Thm_Formalism_FourierDecayAlt_P5_pr_mul_fst
import Theorems.hex_be.hex_21.Thm_Formalism_FourierDecayAlt_P5_pr_mul_snd
import Theorems.hex_e0.hex_3f.Thm_Formalism_FourierDecayAlt_P5_pr_neg_fst
import Theorems.hex_b6.hex_24.Thm_Formalism_FourierDecayAlt_P5_pr_neg_snd
import Theorems.hex_fd.hex_e9.Thm_Formalism_FourierDecayAlt_P5_pr_one_fst
import Theorems.hex_d0.hex_7b.Thm_Formalism_FourierDecayAlt_P5_pr_one_snd
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_c1.hex_05.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_const_mul
import Theorems.hex_4d.hex_be.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_mul
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id
import Theorems.hex_a4.hex_ae.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_sub
import Theorems.hex_65.hex_8a.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_mul
import Theorems.hex_1d.hex_54.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_sub
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_23.hex_07.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_ext
import Theorems.hex_4f.hex_f2.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_mul
import Theorems.hex_f7.hex_c0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_sub
import Theorems.hex_33.hex_81.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_mul
import Theorems.hex_be.hex_ea.Thm_Formalism_FourierDecayAlt_P_Wd6_EC_mul
import Theorems.hex_8d.hex_d6.Thm_P2M_Formalism_FourierDecayAlt_P5_mkPair_fst__c1fc473b1221
import Theorems.hex_bd.hex_29.Thm_P2M_Formalism_FourierDecayAlt_P5_mkPair_snd__1d131e24d74e
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FourierDecayAlt.P5.pr_add_fst
attribute [local simp] Formalism.FourierDecayAlt.P5.pr_add_snd
attribute [local simp] Formalism.FourierDecayAlt.P5.pr_alg_fst
attribute [local simp] Formalism.FourierDecayAlt.P5.pr_alg_snd
attribute [local simp] Formalism.FourierDecayAlt.P5.pr_mul_fst
attribute [local simp] Formalism.FourierDecayAlt.P5.pr_mul_snd
attribute [local simp] Formalism.FourierDecayAlt.P5.pr_one_fst
attribute [local simp] Formalism.FourierDecayAlt.P5.pr_one_snd
attribute [local simp] P2M_Formalism_FourierDecayAlt_P5_mkPair_fst__c1fc473b1221
attribute [local simp] P2M_Formalism_FourierDecayAlt_P5_mkPair_snd__1d131e24d74e



set_option autoImplicit false
open Matrix MeasureTheory
open scoped ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.YangianSpanCharacter.T
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
namespace Formalism.FourierDecayAlt.P5
theorem _root_.solution (hZ : NF.ActualZetaSmooth) {P : M.Par} {z z' : Fin (2 * P.r + P.k + 1) → ℂ}
    {π : Mx P.k P.r → (Wp →L[ℂ] Wp)} {π' : Mx P.k P.r → (Wq →L[ℂ] Wq)} (hP : IsPlace P z z' π π')
    (X : ActualOps P.k P.r z z' π π') (st : Fr.Start (Pr (RadSp P.k P.r z z' π π'))) (l0 : ℕ)
    (hQQ : ∀ Y, st.QQ Y = M.sgn P l0 • X.QQ Y) (s : ℂ) (Wv Wv' : Module.End ℂ (RadSp P.k P.r z z' π π'))
    (hW : multiplicationOperator Wv (fun _ g => fsv s (zeta P.k P.r z z' g)))
    (hW' : multiplicationOperator Wv' (fun _ g => fsv (-s) (zeta P.k P.r z z' g))) :
    (∀ Y, mkP Wv' Wv * st.QQ Y 1 1 * mkP Wv Wv' = st.QQ Y 1 1) ∧
    (∀ Y, mkP Wv' Wv * st.QQ Y 1 0 * mkP Wv Wv' = st.QQ Y 1 0 - st.QQ Y 1 1 * algebraMap ℂ _ s) := by

  have hmz : ∀ (W : Module.End ℂ (RadSp P.k P.r z z' π π')) (m : ℂ → ℂ),
      multiplicationOperator W (fun _ g => m (zeta P.k P.r z z' g)) → NF.IsMulZ W m := by
    intro W m hWm Φ
    obtain ⟨h0, -, -⟩ := Φ.2
    funext c g
    rw [hWm Φ c g]
    show _ = (Q.DomR P.k P.r z z').indicator
      (fun x => m (Q.zetaL P.k P.r z z' (Fin.last P.r) x.2) • (Φ : Q.Fn P.k P.r (Wq →L[ℂ] Wp)) x.1 x.2) (c, g)
    by_cases hx : (c, g) ∈ Q.DomR P.k P.r z z'
    · rw [Set.indicator_of_mem hx]
      rfl
    · have hz : (Φ : Q.Fn P.k P.r (Wq →L[ℂ] Wp)) c g = 0 := h0 (c, g) hx
      simp [Set.indicator_apply, hx, hz]

  have hfun : (fun ζ : ℂ => fsv s ζ) =
      (fun y : ℂ => Complex.exp (s * id y - conj s * Complex.conjCLE y)) := funext fun y => rfl
  have hfun2 : (fun ζ : ℂ => Complex.exp (s * ζ - conj s * conj ζ)) =
      (fun y : ℂ => Complex.exp (s * id y - conj s * Complex.conjCLE y)) := funext fun y => rfl
  have hder : ∀ ζ : ℂ, HasFDerivAt (fun y : ℂ => Complex.exp (s * id y - conj s * Complex.conjCLE y))
      (Complex.exp (s * id ζ - conj s * Complex.conjCLE ζ) •
        (s • ContinuousLinearMap.id ℝ ℂ - conj s • (Complex.conjCLE : ℂ →L[ℝ] ℂ))) ζ := fun ζ =>
    (((hasFDerivAt_id ζ).const_mul s).sub ((Complex.conjCLE.hasFDerivAt).const_mul (conj s))).cexp
  have hv1 : ∀ ζ : ℂ, fderiv ℝ (fun y : ℂ => Complex.exp (s * y - conj s * conj y)) ζ 1 =
      Complex.exp (s * ζ - conj s * conj ζ) * (s - conj s) := by
    intro ζ
    rw [hfun2, (hder ζ).fderiv]
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.coe_id',
        id_eq, Complex.conjCLE_apply, map_one, Complex.conj_I, smul_eq_mul, ContinuousLinearMap.coe_coe,
        ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, map_one, Complex.conj_I]
    ring
  have hvI : ∀ ζ : ℂ, fderiv ℝ (fun y : ℂ => Complex.exp (s * y - conj s * conj y)) ζ Complex.I =
      Complex.exp (s * ζ - conj s * conj ζ) * ((s + conj s) * Complex.I) := by
    intro ζ
    rw [hfun2, (hder ζ).fderiv]
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.coe_id',
        id_eq, Complex.conjCLE_apply, map_one, Complex.conj_I, smul_eq_mul, ContinuousLinearMap.coe_coe,
        ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply, map_one, Complex.conj_I]
    ring
  have hdZ : ∀ ζ, NF.dZ (fun ζ : ℂ => fsv s ζ) ζ = s * fsv s ζ := by
    intro ζ
    unfold NF.dZ fsv
    rw [hv1, hvI]
    linear_combination (-(1 / 2 : ℂ) * Complex.exp (s * ζ - conj s * conj ζ) * (s + conj s)) * Complex.I_sq
  have hdZb : ∀ ζ, NF.dZb (fun ζ : ℂ => fsv s ζ) ζ = -conj s * fsv s ζ := by
    intro ζ
    unfold NF.dZb fsv
    rw [hv1, hvI]
    linear_combination ((1 / 2 : ℂ) * Complex.exp (s * ζ - conj s * conj ζ) * (s + conj s)) * Complex.I_sq
  have hsm : ∀ (c : ℂ) (m : ℂ → ℂ), (∀ ζ, m ζ = c * fsv s ζ) →
      multiplicationOperator (c • Wv) (fun _ g => m (zeta P.k P.r z z' g)) := by
    intro c m hm Φ c' g
    simp only [LinearMap.smul_apply, Submodule.coe_smul, Pi.smul_apply]
    rw [hW Φ c' g, smul_smul, hm]
  have hA : ∀ Y, X.t Y 1 0 * Wv = Wv * X.t Y 1 0 - (s • Wv) * X.t Y 1 1 ∧
      X.t Y 1 1 * Wv = Wv * X.t Y 1 1 ∧
      X.t Y 0 1 * Wv = Wv * X.t Y 0 1 + ((-conj s) • Wv) * X.t Y 1 1 := fun Y =>
    hZ Wp Wq P z z' π π' hP X (fun ζ => fsv s ζ)
      (by rw [hfun]; exact ((((contDiff_const.mul contDiff_id).sub
        (contDiff_const.mul Complex.conjCLE.contDiff)).cexp).contDiffOn)) Wv (s • Wv) ((-conj s) • Wv)
      (hmz Wv (fun ζ => fsv s ζ) hW) (hmz _ _ (hsm s _ hdZ)) (hmz _ _ (hsm (-conj s) _ hdZb)) Y

  have hWW : Wv' * Wv = 1 := by
    apply LinearMap.ext
    intro Φ
    apply Subtype.ext
    show ((Wv' (Wv Φ) : RadSp P.k P.r z z' π π') : Q.Fn P.k P.r (Wq →L[ℂ] Wp)) = (Φ : Q.Fn P.k P.r (Wq →L[ℂ] Wp))
    funext c g
    rw [hW' (Wv Φ) c g, hW Φ c g, smul_smul]
    have h1 : fsv (-s) (zeta P.k P.r z z' g) * fsv s (zeta P.k P.r z z' g) = 1 := by
      unfold fsv
      rw [← Complex.exp_add]
      convert Complex.exp_zero using 2
      rw [map_neg]
      ring
    rw [h1, one_smul]
  have hcore : ∀ A B : Module.End ℂ (RadSp P.k P.r z z' π π'),
      mkP Wv' Wv * mkP A B * mkP Wv Wv' = mkP (Wv' * A * Wv) (Wv' * B * Wv) := by
    intro A B
    apply Prod.ext
    · simp only [pr_mul_fst, mkPair_fst', mul_assoc]
    · apply MulOpposite.unop_injective
      simp only [pr_mul_snd, mkPair_snd', mul_assoc]
  have e11 : ∀ Y, Wv' * X.t Y 1 1 * Wv = X.t Y 1 1 := by
    intro Y
    rw [mul_assoc, (hA Y).2.1, ← mul_assoc, hWW, one_mul]
  have e10 : ∀ Y, Wv' * X.t Y 1 0 * Wv = X.t Y 1 0 - s • X.t Y 1 1 := by
    intro Y
    rw [mul_assoc, (hA Y).1, mul_sub, ← mul_assoc, hWW, one_mul, smul_mul_assoc, mul_smul_comm,
      ← mul_assoc, hWW, one_mul]
  have e01 : ∀ Y, Wv' * X.t Y 0 1 * Wv = X.t Y 0 1 + (-conj s) • X.t Y 1 1 := by
    intro Y
    rw [mul_assoc, (hA Y).2.2, mul_add, ← mul_assoc, hWW, one_mul, smul_mul_assoc, mul_smul_comm,
      ← mul_assoc, hWW, one_mul]
  refine ⟨fun Y => ?_, fun Y => ?_⟩
  · rw [hQQ Y, Matrix.smul_apply, mul_smul_comm, smul_mul_assoc]
    congr 1
    simp only [ActualOps.QQ, Matrix.of_apply]
    rw [hcore, e11 Y, e11 (star Y)]
  · rw [hQQ Y, Matrix.smul_apply, Matrix.smul_apply, mul_smul_comm, smul_mul_assoc, smul_mul_assoc, ← smul_sub]
    congr 1
    simp only [ActualOps.QQ, Matrix.of_apply]
    rw [hcore, e10 Y, e01 (star Y)]
    apply Prod.ext
    · simp only [mkPair_fst', sub_eq_add_neg, pr_add_fst, pr_neg_fst, pr_mul_fst, pr_alg_fst]
      rw [← Algebra.commutes, ← Algebra.smul_def]
    · apply MulOpposite.unop_injective
      simp only [mkPair_snd', sub_eq_add_neg, pr_add_snd, pr_neg_snd, pr_mul_snd, pr_alg_snd]
      rw [← Algebra.smul_def, neg_smul]
end Formalism.FourierDecayAlt.P5
