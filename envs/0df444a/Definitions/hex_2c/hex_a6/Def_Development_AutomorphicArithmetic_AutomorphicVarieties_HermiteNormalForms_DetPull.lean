-- Prove2me | Definitions.hex_2c.hex_a6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_DetPull
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_DetPull
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T12:18:45.199023+00:00
-- url     : https://prove2.me/theorems/2ca62da0-73c2-548e-b536-1bfea45e8755
-- title:
--   Det Pull
-- statement:
--   Definitions and structural lemmas for Det Pull, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HermiteNormalForms/DetPull.lean

import Definitions.hex_01.hex_31.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_SmulNeZeroLat
import Definitions.hex_2b.hex_5c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Rypos
import Definitions.hex_ab.hex_21.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Detlow
import Definitions.hex_cd.hex_14.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Hadam
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix UpperTheory.V UpperTheory.V.KT
open scoped ComplexOrder


