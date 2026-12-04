-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.EisUnfold.Core.continuous_quad
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T18:07:08.926399+00:00
-- url     : https://prove2.me/submissions/83ed421a-1dfc-4424-8bbd-5903b24be5dc

import Mathlib
import Definitions.hex_af.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ColJoinColLColR
import Definitions.hex_27.hex_38.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CharacterIntegralOrthogonalityStatement
import Definitions.hex_2c.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PeriodizationIntegralUnfoldingStatement
import Definitions.hex_55.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EisensteinCoefficientBlockUnfolding
import Theorems.hex_fb.hex_2d.Thm_GlobalTheory_CompanionTheory_EisUnfold_Core_continuous_halfTr_AE
import Theorems.hex_83.hex_b4.Thm_GlobalTheory_CompanionTheory_EisUnfold_Core_continuous_inner_pair
import Theorems.hex_2e.hex_3b.Thm_Formalism_HermitianLattices_CumulantEstimateDefs_CumulantEstimates_inner
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_33.hex_4e.Thm_GlobalTheory_Doubling_isTopologicalRing_tens
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.EC GlobalTheory.CompanionTheory.EisUnfold
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EisUnfold
open GlobalTheory.CompanionTheory.EisUnfold.Core
variable {D : D7}
namespace GlobalTheory.CompanionTheory.EisUnfold.Core
theorem _root_.solution (ψ : AddChar (AF D.host.F) ℂ) (hψ : IsCharAF D.host.F ψ) (V : HSp D) {r : ℕ}
    (b : Matrix (Fin r) (Fin r) D.host.E) :
    Continuous fun t : Mx D V.rank r =>
      ψ (halfTr (Matrix.trace (HMul.hMul (rat b) (inner V t t) : Mx D r r))) := by
  haveI := isTopologicalRing_tens (F := D.host.F) (E := D.host.E) (R := AF D.host.F)
  exact hψ.1.comp (continuous_halfTr_AE.comp
    (continuous_const.matrix_mul (continuous_inner_pair V continuous_id continuous_id)).matrix_trace)
end GlobalTheory.CompanionTheory.EisUnfold.Core
