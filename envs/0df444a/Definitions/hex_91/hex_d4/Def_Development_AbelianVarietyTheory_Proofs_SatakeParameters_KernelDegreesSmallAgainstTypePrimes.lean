-- Prove2me | Definitions.hex_91.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelDegreesSmallAgainstTypePrimes
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelDegreesSmallAgainstTypePrimes
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T19:06:01.363787+00:00
-- url     : https://prove2.me/theorems/91d4fbcc-9513-5a13-b85d-16eafe56ff97
-- title:
--   Kernel Degrees Small Against Type Primes
-- statement:
--   Definitions and structural lemmas for Kernel Degrees Small Against Type Primes, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/KernelDegreesSmallAgainstTypePrimes.lean

import Definitions.hex_82.hex_15.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_JetSplitAmb
import Definitions.hex_fd.hex_10.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_JetOpIntegral
import Definitions.hex_a6.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_JetsInIffStepField
import Definitions.hex_aa.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ValidForConstructedPointClassesEventuallyWorking
import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_3d.hex_41.Def_Formalism_LocalRingCardinality_ColumnWeightSpreadOffTop
import Definitions.hex_44.hex_84.Def_Formalism_LocalRingCardinality_CoeNeZeroOfNotMem
import Definitions.hex_75.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NuRowZeroLeThreeMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Ker GlobalTheory.AtG
noncomputable section
namespace GlobalTheory.AtG.KernelSizes
variable {D : D7} {L : SizeData₂ D}
end GlobalTheory.AtG.KernelSizes


