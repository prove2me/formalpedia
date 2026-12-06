-- Prove2me | solution 1 for GlobalTheory.IdeleArchBound.exists_mem_stab
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T04:01:54.655754+00:00
-- url     : https://prove2.me/submissions/c1349cf0-ec1a-4018-8a37-ec5690395006

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_d0.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DecayNonneg
import Definitions.hex_e5.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsInfEqOne
import Definitions.hex_cc.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdeleDecayMeasurable
import Definitions.hex_a4.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdeleStabilizerIsOpen
import Definitions.hex_d5.hex_22.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MinkowskiIdealBound_MinkReal
import Definitions.hex_ef.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdeleStabilizerDecayIntegralFinite
import Theorems.hex_a9.hex_a3.Thm_GlobalTheory_IdeleArchBound_isUnit_of_norm
import Theorems.hex_1b.hex_0c.Thm_GlobalTheory_IdeleArchBound_sum_vec_mat
import Theorems.hex_d8.hex_45.Thm_GlobalTheory_IdeleArchBound_det_mat
import Theorems.hex_79.hex_7e.Thm_GlobalTheory_IdeleArchBound_repr_mul_snd
import Theorems.hex_70.hex_69.Thm_Formalism_IndefR_FWT_IsChosenExtremalVector_norm
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_c9.hex_e8.Thm_GlobalTheory_IsSymplecticBasisOfType_isUnit
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_8b.hex_04.Thm_GlobalTheory_Mem_PosDirichlet_congr
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.IdeleArchBound
open scoped ENNReal
open scoped Classical
open mixedEmbedding GlobalTheory.IdeleDecay GlobalTheory.IdeleTate
variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {F E}
namespace GlobalTheory.IdeleArchBound
theorem _root_.solution (v : Fin (Module.finrank F E) → mixedSpace F)
    (hv : Algebra.norm ℝ (∑ i, v i • mat F E (bas F E i)).det ≠ 0) :
    ∃ h ∈ stab F E, vec F E h.1 = v := by
  let e := InfiniteAdeleRing.ringEquiv_mixedSpace F
  let x : AE F E := (bas F E).equivFun.symm fun i => (e.symm (v i), ((bas F E).repr 1 i).2)
  have hx : ∀ i, (bas F E).repr x i = (e.symm (v i), ((bas F E).repr 1 i).2) := fun i =>
    congrFun ((bas F E).equivFun.apply_symm_apply _) i
  have hvec : vec F E x = v := funext fun i => by
    rw [vec, hx]; exact e.apply_symm_apply _
  have hsnd := repr_mul_snd (x := x) fun i => by rw [hx]
  haveI := Module.Free.of_basis (bas F E)
  haveI := Module.Finite.of_basis (bas F E)
  have hu : IsUnit x := by
    refine isUnit_of_norm (R := AF F) (Prod.isUnit_iff.2 ⟨?_, ?_⟩)
    · rw [← hvec, sum_vec_mat, det_mat] at hv
      exact (MulEquiv.isUnit_map e).1 (isUnit_of_norm (R := ℝ) hv.isUnit)
    · have : sndA F (Algebra.norm (AF F) x) = 1 := by
        rw [Algebra.norm_eq_matrix_det (bas F E), AlgHom.map_det, ← Matrix.det_one (n := Fin (Module.finrank F E))]
        congr 1
        refine Matrix.ext fun i j => ?_
        rw [AlgHom.mapMatrix_apply, Matrix.map_apply, Algebra.leftMulMatrix_eq_repr_mul]
        refine (hsnd _ i).trans ?_
        rw [Module.Basis.repr_self, Finsupp.single_apply, Matrix.one_apply]
        by_cases h : i = j
        · rw [if_pos h, if_pos h.symm]; rfl
        · rw [if_neg h, if_neg (Ne.symm h)]; rfl
      exact IsUnit.of_mul_eq_one 1 ((mul_one _).trans this)
  refine ⟨hu.unit, fun z => forall_congr' fun i => forall_congr' fun w => ?_, hvec⟩
  have : evFin F w (coord F E (x * z) i) = evFin F w (coord F E z i) :=
    congrArg (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.evalV F w) (hsnd z i)
  rw [IsUnit.unit_spec, this]
end GlobalTheory.IdeleArchBound
