-- Prove2me | Definitions.hex_65.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ContDiffFderivMul
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_ContDiffFderivMul
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T16:01:42.197885+00:00
-- url     : https://prove2.me/theorems/65a28423-55fc-5082-b51f-f7d368d732b6
-- title:
--   Cont Diff Fderiv Mul
-- statement:
--   Definitions and structural lemmas for Cont Diff Fderiv Mul, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ContDiffFderivMul.lean

import Mathlib
import Definitions.hex_ee.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ActSingleNeZero
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_eb.hex_7f.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_FirstSlotSliceSlotMixedCasimirZero
import Definitions.hex_1f.hex_9c.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IsCompactInvariantOrthogonalInf
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_76.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FixedVectorDifferentiable
import Definitions.hex_f4.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DerivativesCoefficientsConvolutionFixedVector
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.DSId GlobalTheory.Jet
open scoped InnerProductSpace ComplexOrder ContDiff Topology Pointwise
namespace GlobalTheory.GardingStep
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ} {ε : Fin n → Bool}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
end GlobalTheory.GardingStep


