-- Prove2me | Definitions.hex_ab.hex_63.Def_Development_AutomorphicArithmetic_OrbitLabellings_GalEArithFrobEqIotaHP
-- name    : Development_AutomorphicArithmetic_OrbitLabellings_GalEArithFrobEqIotaHP
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T17:20:13.313125+00:00
-- url     : https://prove2.me/theorems/ab637dd8-e90a-504d-b4d5-670b7e04992e
-- title:
--   Gal EArith Frob Eq Iota HP
-- statement:
--   Definitions and structural lemmas for Gal EArith Frob Eq Iota HP, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/OrbitLabellings/GalEArithFrobEqIotaHP.lean

import Mathlib
import Definitions.hex_bd.hex_05.Def_Formalism_SharpRestriction_GrowthBounds_IsResidueClassZero
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Definitions.hex_f1.hex_71.Def_Formalism_LocalRingCardinality_HostCls
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Classical


