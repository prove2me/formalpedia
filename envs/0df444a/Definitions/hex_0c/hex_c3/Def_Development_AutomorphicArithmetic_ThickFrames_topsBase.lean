-- Prove2me | Definitions.hex_0c.hex_c3.Def_Development_AutomorphicArithmetic_ThickFrames_topsBase
-- name    : Development_AutomorphicArithmetic_ThickFrames_topsBase
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T04:21:59.173551+00:00
-- url     : https://prove2.me/theorems/0cc36b13-69c2-55bf-8338-4a91a84d802e
-- title:
--   tops Base
-- statement:
--   Definitions and structural lemmas for tops Base, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThickFrames/topsBase.lean

import Definitions.hex_33.hex_ea.Def_Development_AutomorphicArithmetic_ThickFrames_MarkedLow
import Definitions.hex_9b.hex_3e.Def_Formalism_LocalToGlobal_GlobalTheory_IsResidueClassZero
import Definitions.hex_1f.hex_c3.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_ExplicitFormulaErrorOfHostConditions
import Definitions.hex_dd.hex_52.Def_Development_AutomorphicArithmetic_ThickFrames_topsFrame
import Theorems.hex_60.hex_81.Thm_UpperTheory_BernoulliSumsFrobeniusOrbits_topsFrame

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset UpperTheory.BernoulliSumsFrobeniusOrbits Formalism.G0
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.GlobalTheoryTheory Classical


