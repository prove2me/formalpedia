-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.TBij.Adp.symplecticForm_coordinates
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-09T00:01:28.35283+00:00
-- url     : https://prove2.me/submissions/4b95c998-6eb4-4d50-bbd7-6ccf8df213a7

import Definitions.hex_31.hex_01.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_ThetaBijections_SySmulRight
import Definitions.hex_91.hex_c4.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_ThetaBijections_SymplecticFormCoordinates
import Theorems.hex_52.hex_87.Thm_PositivityTheory_SiegelWeilFormula_TBij_Adp_dot_sv
import Theorems.hex_3e.hex_fb.Thm_PositivityTheory_SiegelWeilFormula_TBij_Adp_coordinates_apply
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_35.hex_3d.Thm_GlobalTheory_DoubleCosetAdjoint_Rel_symm
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_67.hex_ea.Thm_PositivityTheory_SiegelWeilFormula_TBij_Adp_sy_split
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.TBij
attribute [-instance] CStarMatrix.instHMulOfFintypeOfMulOfAddCommMonoid
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open PositivityTheory.SiegelWeilFormula.TBij.Adp
variable (d : SD σ)
namespace PositivityTheory.SiegelWeilFormula.TBij.Adp
theorem _root_.solution {κ : Type} [Fintype κ] (τ : κ ≃ Ix d) (w w' : Matrix (Fin d.m) (Fin d.n ⊕ Fin d.n) (AE F E)) :
    om (c0 d τ w) (c0 d τ w') = sy d w w' := by
  rw [coordinates_apply, coordinates_apply, om, dot_sv, dot_sv]
  exact (sy_split d w w').symm
end PositivityTheory.SiegelWeilFormula.TBij.Adp
