-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CxAvg.continuous_clm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:06:05.392322+00:00
-- url     : https://prove2.me/submissions/b3afb094-2ab4-46ef-9490-ed073c1e5215

import Mathlib
import Definitions.hex_50.hex_76.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_SwapLaws
import Definitions.hex_49.hex_13.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeightBoundFacts
import Definitions.hex_dc.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousCoeffRowAct
import Definitions.hex_81.hex_f6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GelfandPairConvolution_Unimod
import Definitions.hex_80.hex_68.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondCountableUnitary
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ComplexConjugate Kronecker InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CxAvg
open PositivityTheory.RgTw (Mat hb)
open PositivityTheory.RgBcC
variable {n : ℕ}
local notation "KU" n => Matrix.unitaryGroup (Fin n) ℂ
namespace GlobalTheory.CompanionTheory.CxAvg
theorem _root_.solution (lam : Fin n → ℤ) : Continuous (clm (n := n) lam) :=
  (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Ix n lam)).toAlgEquiv.toLinearMap.continuous_of_finiteDimensional
end GlobalTheory.CompanionTheory.CxAvg
