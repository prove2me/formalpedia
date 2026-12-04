-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.Afc.continuous_unipotentPoint
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T15:08:24.666612+00:00
-- url     : https://prove2.me/submissions/e506da21-870f-4d6f-82d1-908188db31a8

import Definitions.hex_2e.hex_ea.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LowerRankDatum
import Definitions.hex_c5.hex_ac.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_FourierCompactness_SigmaSigmaOfGood
import Definitions.hex_79.hex_25.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_CayleyTransform_RDIota
import Definitions.hex_c9.hex_df.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DenseRationalsPlusSinglePlaceAdelesStatement
import Definitions.hex_1b.hex_06.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_EisensteinSeriesG2_G2HaarMeasure_UnipotentLeDiagonalStabiliser
import Definitions.hex_85.hex_19.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AdelicFormCongruences_ProjectedBlockUpperSum
import Theorems.hex_b0.hex_58.Thm_PositivityTheory_SiegelWeilFormula_Afc_continuous_uZ
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
open scoped TensorProduct NNReal Matrix Pointwise
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl GlobalTheory.Cont PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Afc
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {d : SD σ} (L : LD d)
namespace PositivityTheory.SiegelWeilFormula.Afc
theorem _root_.solution : Continuous (unipotentPoint (σ := σ) L) := by
  refine Continuous.subtype_mk (Units.continuous_iff.2 ⟨?_, ?_⟩) _
  · exact (continuous_const.matrix_mul (continuous_uZ L)).matrix_mul continuous_const
  · exact (continuous_const.matrix_mul ((continuous_uZ L).comp continuous_neg)).matrix_mul continuous_const
end PositivityTheory.SiegelWeilFormula.Afc
