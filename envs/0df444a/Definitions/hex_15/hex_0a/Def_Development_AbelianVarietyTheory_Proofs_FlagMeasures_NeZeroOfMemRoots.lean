-- Prove2me | Definitions.hex_15.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NeZeroOfMemRoots
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_NeZeroOfMemRoots
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T05:24:14.066076+00:00
-- url     : https://prove2.me/theorems/150ac9ad-7e64-404d-bc6d-ca9effa66463
-- title:
--   Ne Zero Of Mem Roots
-- statement:
--   Definitions and structural lemmas for Ne Zero Of Mem Roots, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/NeZeroOfMemRoots.lean

import Mathlib
import Definitions.hex_c4.hex_48.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DetCharacterMemPrincipalCongruenceFixedVectors
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.GLq GlobalTheory.GLp GlobalTheory.SerSys
noncomputable section
namespace GlobalTheory.SerSys.LabLoc
open scoped Classical
variable {g : ℕ} [Fact g.Prime]
end GlobalTheory.SerSys.LabLoc


