-- Prove2me | Definitions.hex_d5.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ClassC0PrimeExceedsSplitBound
-- name    : Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ClassC0PrimeExceedsSplitBound
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T14:01:19.201442+00:00
-- url     : https://prove2.me/theorems/d52e08ca-17c9-40fe-9066-3bb3bd41c73c
-- title:
--   Class C0 Prime Exceeds Split Bound
-- statement:
--   Definitions and structural lemmas for Class C0 Prime Exceeds Split Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ClassC0PrimeExceedsSplitBound.lean

import Mathlib
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_9b.hex_3e.Def_Formalism_LocalToGlobal_GlobalTheory_IsResidueClassZero
import Definitions.hex_44.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_SmallOrderPrimes
import Definitions.hex_52.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PairRowIffQdRows
import Definitions.hex_9e.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_DisjointExceptional
import Definitions.hex_ce.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ThinScalesIffHostBound
import Definitions.hex_20.hex_27.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LogCondLeThree
import Definitions.hex_17.hex_94.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_AuxiliaryPrimeMemAvoidedPrimes
import Definitions.hex_3e.hex_08.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsRefill
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
import Definitions.hex_0c.hex_c3.Def_Development_AutomorphicArithmetic_ThickFrames_topsBase
import Theorems.hex_5c.hex_9d.Thm_UpperTheory_BernoulliSumsFrobeniusOrbits_topsBase

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.GlobalTheoryTheory GlobalTheory.EX NumberField
namespace GlobalTheory.EX.TopsOfHost
end GlobalTheory.EX.TopsOfHost
end


