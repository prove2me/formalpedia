-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HasseGp.gpd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:39:13.749252+00:00
-- url     : https://prove2.me/submissions/2da1c262-f7f2-416e-811e-d1fe4fc3531a

import Mathlib
import Definitions.hex_50.hex_6b.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_ConstantTermModerateGrowth
import Definitions.hex_d4.hex_f6.Def_GroundTheory_AutomorphicForms_HermitianExistenceSymbol
import Definitions.hex_14.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_QuadraticFormIdeleValuesMemNhdsOne
import Definitions.hex_b6.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsBasisOfIsQuadraticExtension
import Definitions.hex_40.hex_6a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasseNormGroupProperty
import Theorems.hex_b6.hex_51.Thm_GlobalTheory_CompanionTheory_HasseGp_det_fin
import Theorems.hex_b0.hex_7c.Thm_GlobalTheory_CompanionTheory_HasseGp_det_real
import Theorems.hex_ed.hex_27.Thm_GlobalTheory_CompanionTheory_HasseGp_pri_eq
import Theorems.hex_fa.hex_e1.Thm_GlobalTheory_CompanionTheory_HasseGp_isOpen_range
import Theorems.hex_04.hex_22.Thm_GlobalTheory_CompanionTheory_HasseGp_neg_delta
import Theorems.hex_eb.hex_1d.Thm_GlobalTheory_CompanionTheory_HasseGp_inf_iff
import Theorems.hex_a4.hex_e1.Thm_GlobalTheory_CompanionTheory_HasseGp_plus_iff
import Theorems.hex_72.hex_4a.Thm_GlobalTheory_QuadSymbol_exists_basis_of_isQuadraticExtension
import Theorems.hex_79.hex_78.Thm_GroundTheory_Automorphic_IsCongr_symm
import Theorems.hex_fd.hex_c2.Thm_GroundTheory_Automorphic_LocCongr_symm
import Theorems.hex_e4.hex_42.Thm_GroundTheory_Automorphic_SqNorm_symm
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_15.hex_e5.Thm_GroundTheory_Global_IdeleNorm_mem_range_ideleNorm_iff_forall
import Theorems.hex_da.hex_34.Thm_GroundTheory_Global_mem_range_norm_iff_diagonal_mem_range_ideleNorm_of_finrank_eq_two


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open GroundTheory.Automorphic.GLnLocal (integralGL)
open Ad3.R (G2 Jd md KA LInv IsLoc2 pt pri dia2)
open scoped NumberField.AdeleRing ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HasseGp
open GlobalTheory.QuadSymbol Matrix
open GroundTheory.Automorphic.Reduction (finEval infEval)
open GroundTheory.Global.AdicLiesOver
open AdeleBaseChange SemiLocal
variable {K : Type} [Field K] [NumberField K]
namespace GlobalTheory.CompanionTheory.HasseGp
theorem _root_.solution : ∀ (K : Type) [Field K] [NumberField K], Ad3.K.QuadraticBaseChangeGL3.Th.GPD K := by
  intro K _ _ h2 hcx c M hM
  haveI : Algebra.IsQuadraticExtension ℚ K := ⟨h2⟩
  obtain ⟨δ, e, hsq, h0, h1⟩ := exists_basis_of_isQuadraticExtension ℚ K
  have hδ0 : δ ≠ 0 := fun h => hsq (h ▸ IsSquare.zero)
  have hneg := neg_delta e h0 h1 hδ0 hcx
  refine ⟨(ideleNorm ℚ K).range, isOpen_range e h0 h1 hδ0, ?_, fun β => ?_⟩
  · ext g
    show ((∀ v, (M v).plus (finAt v g)) ∧ 0 < ((GL2Classical.realPart g).val).det) ↔
      GeneralLinearGroup.det g ∈ (ideleNorm ℚ K).range
    rw [IdeleNorm.mem_range_ideleNorm_iff_forall K, inf_iff e h0 h1 hneg, det_real]
    refine and_congr_left' (forall_congr' fun v => ?_)
    exact plus_iff h2 (M v) (hM.1 v) _ _ (det_fin v g)
  · rw [pri_eq]
    exact (mem_range_norm_iff_diagonal_mem_range_ideleNorm_of_finrank_eq_two h2 β).symm
end GlobalTheory.CompanionTheory.HasseGp
