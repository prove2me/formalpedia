-- Prove2me | Definitions.hex_0f.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShintaniLiftKillsCuspOfDegreeNotDvd
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShintaniLiftKillsCuspOfDegreeNotDvd
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T16:23:20.497981+00:00
-- url     : https://prove2.me/theorems/0f89cddd-efe7-453b-a399-c44e06ba4f25
-- title:
--   Shintani Lift Kills Cusp Of Degree Not Dvd
-- statement:
--   Definitions and structural lemmas for Shintani Lift Kills Cusp Of Degree Not Dvd, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ShintaniLiftKillsCuspOfDegreeNotDvd.lean

import Mathlib
import Definitions.hex_30.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShintaniLiftCuspidalVanishing
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical


