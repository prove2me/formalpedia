-- Prove2me | Definitions.hex_21.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutomorphicKernelConvergenceProperties
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_AutomorphicKernelConvergenceProperties
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T15:22:10.627042+00:00
-- url     : https://prove2.me/theorems/2150ceb1-d261-50ac-b201-157370e13890
-- title:
--   Automorphic Kernel Convergence Properties
-- statement:
--   Definitions and structural lemmas for Automorphic Kernel Convergence Properties, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/AutomorphicKernelConvergenceProperties.lean

import Mathlib
import Definitions.hex_ba.hex_eb.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_ConvolutionSmoothL2
import Definitions.hex_4d.hex_49.Def_Development_AbelianVarietyTheory_Statements_CuspFrameWeights_DiscreteSpectrumKFiniteDecomposition
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_9d.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalUnitaryPointsDiscreteFundamentalDomain
import Definitions.hex_ee.hex_da.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DiscreteSeriesKernelSummableWithBoundStatement
import Definitions.hex_8a.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ContinuousAutomorphicKernelDiscreteSeriesTestStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec
open scoped InnerProductSpace ComplexOrder ContDiff
namespace GlobalTheory.KernelConv
end GlobalTheory.KernelConv


