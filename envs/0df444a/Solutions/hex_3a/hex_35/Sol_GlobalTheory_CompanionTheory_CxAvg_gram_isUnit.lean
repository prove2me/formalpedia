-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CxAvg.gram_isUnit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T04:38:23.235988+00:00
-- url     : https://prove2.me/submissions/8eccc84d-ee01-4e8d-b3a7-ad238b15090d

import Mathlib
import Definitions.hex_50.hex_76.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_SwapLaws
import Definitions.hex_49.hex_13.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeightBoundFacts
import Definitions.hex_dc.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousCoeffRowAct
import Definitions.hex_81.hex_f6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GelfandPairConvolution_Unimod
import Definitions.hex_80.hex_68.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondCountableUnitary
import Theorems.hex_b2.hex_aa.Thm_GlobalTheory_CompanionTheory_CxAvg_gram_injective
import Theorems.hex_23.hex_2b.Thm_Formalism_L2_Col_LocOp_adjoint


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
variable {K E : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [CompleteSpace E]
  (μ : Measure K) [μ.IsHaarMeasure] (F : K →* (E →L[ℂ] E))
local notation "adj" => ContinuousLinearMap.adjoint
variable {F}
namespace GlobalTheory.CompanionTheory.CxAvg
theorem _root_.solution (hF : Continuous F) : IsUnit (gram μ F) := by
  rw [ContinuousLinearMap.isUnit_iff_bijective]
  have hi := gram_injective μ hF
  exact ⟨hi, LinearMap.injective_iff_surjective (f := (gram μ F : E →ₗ[ℂ] E)).1 hi⟩
end GlobalTheory.CompanionTheory.CxAvg
