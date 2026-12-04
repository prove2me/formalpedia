-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GGPS.conj_unipGL_eq_archExp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T18:04:55.740482+00:00
-- url     : https://prove2.me/submissions/96672fec-6d68-45cf-b35d-26314768e233

import Mathlib
import Definitions.hex_29.hex_37.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspRapidDecaySiegelGL_ef5aadc944433f57
import Definitions.hex_6c.hex_a0.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspFormsHeight
import Definitions.hex_a0.hex_0f.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_DecayUniform
import Definitions.hex_a7.hex_c8.Def_GroundTheory_AutomorphicForms_AutomorphicFormSpaces_GKStable
import Definitions.hex_69.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothAutomorphicOpenInvariant
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_d2.hex_d0.Thm_GroundTheory_Automorphic_AutomorphicForm_infEmb_mul_finEmb
import Theorems.hex_01.hex_27.Thm_GroundTheory_Automorphic_CuspidalSpectrum_coe_conj_unipGL
import Theorems.hex_41.hex_48.Thm_GroundTheory_Automorphic_CuspidalSpectrum_coe_expG_top
import Theorems.hex_54.hex_f6.Thm_GroundTheory_Automorphic_CuspidalSpectrum_conjArch_mul_conjArch
import Theorems.hex_4e.hex_be.Thm_GroundTheory_Automorphic_CuspidalSpectrum_exp_eq_one_add_of_mul_self_eq_zero
import Theorems.hex_56.hex_7e.Thm_GroundTheory_Automorphic_CuspidalSpectrum_prodEquiv_conj_snd
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.Reduction
open scoped NumberField.AdeleRing
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GGPS
open MeasureTheory Set Filter Topology Function IsDedekindDomain
open AutomorphicForm CuspidalSpectrum
open scoped Pointwise
noncomputable section
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
namespace GlobalTheory.CompanionTheory.GGPS
theorem _root_.solution {r : ℕ} (x : AdelicGLn.AdelicGL K n) (P : UPos n r → 𝔸[K])
    (hP : ∀ p, (P p).2 = 0) :
    x⁻¹ * unipGL P * x = archExp (conjArch K n x P) := by
  have h1 := infEmb_mul_finEmb (K := K) (n := n) (x⁻¹ * unipGL P * x)
  rw [prodEquiv_conj_snd x P hP, map_one, mul_one] at h1
  refine h1.symm.trans ?_
  rw [archExp]
  congr 1
  refine Subtype.ext (Units.ext ?_)
  rw [coe_expG_top, exp_eq_one_add_of_mul_self_eq_zero (conjArch_mul_conjArch x P P)]
  change archMat K n ((x⁻¹ * unipGL P * x : AdelicGLn.AdelicGL K n) :
    Matrix (Fin n) (Fin n) 𝔸[K]) = _
  rw [coe_conj_unipGL, map_add, map_one]
  rfl
end GlobalTheory.CompanionTheory.GGPS
