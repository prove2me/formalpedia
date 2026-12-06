-- Prove2me | solution 1 for GlobalTheory.BCT.KapMul.exists_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-05T18:44:03.703415+00:00
-- url     : https://prove2.me/submissions/aefa5206-f094-4af4-a1e5-dd919a1a0571

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_4f.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsMulCommutativeCentRealUJ
import Definitions.hex_64.hex_28.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistedCentralizerIsNormOneTorus
import Definitions.hex_e7.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsNormalisedThetaSub
import Definitions.hex_4a.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KappaConstantMulOfCoprimeEllipticPolynomials
import Theorems.hex_ec.hex_9c.Thm_GlobalTheory_BCT_KapMul_charpoly_inv_conjTranspose_complex
import Theorems.hex_55.hex_b3.Thm_GlobalTheory_BCT_KapMul_exists_nrm_eq
import Theorems.hex_d1.hex_bd.Thm_GlobalTheory_BCT_KapMul_infinite_quot
import Theorems.hex_32.hex_c8.Thm_GlobalTheory_BCT_KapMul_exists_charpoly_eq
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_42.hex_1e.Thm_GlobalTheory_AdeleBaseChange_map_injective
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_3b.hex_d8.Thm_GlobalTheory_CuspRep_thetaGL_val
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.BCT GlobalTheory.BCT.KapMul
namespace GlobalTheory.BCT.KapMul
theorem _root_.solution (E : Type) [Field E] [NumberField E] [IsCMField E] {n : ℕ} {P : E[X]} (hP : P ∈ Ell E n) :
    ∃ δ : GL (Fin n) E, (δ * thE E n δ).val.charpoly = P := by
  obtain ⟨hm, hn, hs, hr⟩ := hP
  obtain ⟨N, hN⟩ : ∃ N : Matrix (Fin n) (Fin n) E, N.charpoly = P := hn ▸ exists_charpoly_eq P hm
  letI : StarRing E :=
    { star := IsCMField.complexConj E
      star_involutive := IsCMField.complexConj_apply_apply E
      star_mul := fun x y => by rw [mul_comm x y]; exact map_mul (IsCMField.complexConj E) y x
      star_add := map_add (IsCMField.complexConj E) }
  obtain ⟨τ⟩ : Nonempty (E →+* ℂ) := inferInstance
  have hA : (N.map τ).charpoly = P.map τ := by rw [Matrix.charpoly_map, hN]
  obtain ⟨h1, h2⟩ := charpoly_inv_conjTranspose_complex (N.map τ) (by rw [hA]; exact hs.map) (by rw [hA]; exact hr τ)
  have hd : IsUnit N.det := by
    rw [isUnit_iff_ne_zero] at h1 ⊢
    intro h0
    apply h1
    rw [show N.map τ = τ.mapMatrix N from rfl, ← RingHom.map_det, h0, map_zero]
  have hi : (N.map τ)⁻¹ = (N⁻¹).map τ :=
    Matrix.inv_eq_right_inv (by rw [← Matrix.map_mul, Matrix.mul_nonsing_inv _ hd, Matrix.map_one _ τ.map_zero τ.map_one])
  have h3 : (N⁻¹)ᴴ.charpoly = N.charpoly := by
    apply Polynomial.map_injective τ τ.injective
    rw [← Matrix.charpoly_map, ← Matrix.charpoly_map, ← h2, hi]
    congr 1
    ext i j
    exact IsCMField.complexEmbedding_complexConj E τ _
  obtain ⟨z, hz⟩ : ∃ z : E, star z ≠ z := by
    by_contra h
    push_neg at h
    exact IsCMField.complexConj_ne_one E (AlgEquiv.ext h)
  obtain ⟨δ, hδ⟩ := exists_nrm_eq (infinite_quot z hz) N (by rw [hN]; exact hs) hd h3
  refine ⟨δ, ?_⟩
  have e : thE E n = thetaGL n (starRingEnd E) := rfl
  rw [e, Units.val_mul, thetaGL_val]
  exact (congrArg Matrix.charpoly hδ).trans hN
end GlobalTheory.BCT.KapMul
