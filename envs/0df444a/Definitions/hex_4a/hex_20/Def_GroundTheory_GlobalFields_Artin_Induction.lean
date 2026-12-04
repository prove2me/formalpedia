-- Prove2me | Definitions.hex_4a.hex_20.Def_GroundTheory_GlobalFields_Artin_Induction
-- name    : GroundTheory_GlobalFields_Artin_Induction
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T23:08:54.708241+00:00
-- url     : https://prove2.me/theorems/4a203892-7ae7-59bf-aac1-1166274f9d0b
-- title:
--   Induction
-- statement:
--   Definitions and structural lemmas for Induction, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/Artin/Induction.lean

import Mathlib
import Definitions.hex_7d.hex_00.Def_GroundTheory_GlobalFields_Artin_InductionLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open scoped Pointwise
open NumberField IsDedekindDomain IntermediateField GroundTheory.LocalField
namespace GroundTheory.Global.Artin
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L] (H : Subgroup Gal(L/K))
end GroundTheory.Global.Artin


