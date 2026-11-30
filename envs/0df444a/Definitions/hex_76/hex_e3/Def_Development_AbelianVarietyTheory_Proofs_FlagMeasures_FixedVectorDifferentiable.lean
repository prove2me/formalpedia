-- Prove2me | Definitions.hex_76.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FixedVectorDifferentiable
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_FixedVectorDifferentiable
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T10:16:23.978279+00:00
-- url     : https://prove2.me/theorems/76e38dcd-baf3-55cd-bde0-e32fa23f4dbd
-- title:
--   Fixed Vector Differentiable
-- statement:
--   Definitions and structural lemmas for Fixed Vector Differentiable, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/FixedVectorDifferentiable.lean

import Mathlib
import Definitions.hex_ba.hex_eb.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_ConvolutionSmoothL2
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_EigenfunctionFiniteCoefficients
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_59.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DFactsHolds
import Definitions.hex_47.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsContDiffExtensionOfIsClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.DSId
open Filter Topology
open scoped InnerProductSpace ComplexOrder ContDiff
noncomputable section
namespace GlobalTheory.GardingVec
section
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
  Matrix.linftyOpNormedSpace
end
end GlobalTheory.GardingVec


