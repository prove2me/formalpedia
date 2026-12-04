-- Prove2me | Definitions.hex_e8.hex_50.Def_Development_AutomorphicArithmetic_CharacterBoxes_HostOfField
-- name    : Development_AutomorphicArithmetic_CharacterBoxes_HostOfField
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T14:47:31.20433+00:00
-- url     : https://prove2.me/theorems/e850d9ed-1d3d-5428-8a24-4c9ebee193d2
-- title:
--   Host Of Field
-- statement:
--   Definitions and structural lemmas for Host Of Field, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/CharacterBoxes/HostOfField.lean

import Definitions.hex_25.hex_54.Def_Development_AutomorphicArithmetic_ShortNorms_Primes
import Definitions.hex_c4.hex_2b.Def_Development_AutomorphicArithmetic_ShortNorms_hostOfFieldOf
import Definitions.hex_11.hex_d1.Def_Development_AutomorphicArithmetic_ShortNorms_supplyOfAdmOf
import Definitions.hex_7e.hex_e8.Def_Development_AutomorphicArithmetic_ShortNorms_hostExOneOf
import Theorems.hex_31.hex_cf.Thm_UpperTheory_T3_hostExOneOf
import Theorems.hex_a6.hex_62.Thm_UpperTheory_T3_hostOfFieldOf
import Theorems.hex_d7.hex_1d.Thm_UpperTheory_T3_supplyOfAdmOf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.HC GlobalTheory.EX UpperTheory.Top HostParam.Seam


