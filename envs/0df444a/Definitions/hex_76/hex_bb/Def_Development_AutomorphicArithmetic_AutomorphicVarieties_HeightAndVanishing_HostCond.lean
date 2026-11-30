-- Prove2me | Definitions.hex_76.hex_bb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_HostCond
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_HostCond
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T14:06:31.285423+00:00
-- url     : https://prove2.me/theorems/76bb92bd-a12c-5587-9cf6-fc56d28b493c
-- title:
--   Host Cond
-- statement:
--   Definitions and structural lemmas for Host Cond, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeightAndVanishing/HostCond.lean

import Definitions.hex_0c.hex_a7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_LayerLe
import Definitions.hex_cc.hex_4b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_HostLevel
import Definitions.hex_c7.hex_72.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_LevChange
import Definitions.hex_1f.hex_59.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_LevGal
import Definitions.hex_a7.hex_8e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_ClsOnto
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.Base UpperTheory.Top UpperTheory.V.HV


