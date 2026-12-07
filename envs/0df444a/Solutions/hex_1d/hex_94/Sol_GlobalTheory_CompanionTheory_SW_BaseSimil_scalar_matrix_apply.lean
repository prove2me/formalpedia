-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.BaseSimil.scalar_matrix_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:09:18.746726+00:00
-- url     : https://prove2.me/submissions/c9f8b73e-be7c-4b78-acb4-0a5945683b0f

import Mathlib
import Definitions.hex_0b.hex_13.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_BaseOneSide_PsiSide
import Definitions.hex_c4.hex_e3.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_SiegelWeilMeasureOfCongruentForm
import Definitions.hex_e0.hex_7c.Def_Development_WeilBound_CoreStatements_ThetaDilations_EulerMove
import Definitions.hex_35.hex_11.Def_Development_WeilBound_CoreStatements_ThetaDilations_SdTransport
import Definitions.hex_e1.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SimilitudeInvariance
import Definitions.hex_4f.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaMeasureIndependentChoices
import Definitions.hex_2b.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaMeasureSimilitude
import Definitions.hex_cb.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SimilitudeOfScalarFormula

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.BaseSimil
open PositivityTheory.Rg.Base1 PositivityTheory.SiegelWeilFormula.Densx
variable {F E : Type} [Field F] [Field E] [Algebra F E]
namespace GlobalTheory.CompanionTheory.SW.BaseSimil
theorem _root_.solution (x : E) (hx : x ≠ 0) (i j : Fin 1) :
    ((g1 x hx : GL (Fin 1) E) : Matrix (Fin 1) (Fin 1) E) i j = x := rfl
end GlobalTheory.CompanionTheory.SW.BaseSimil
