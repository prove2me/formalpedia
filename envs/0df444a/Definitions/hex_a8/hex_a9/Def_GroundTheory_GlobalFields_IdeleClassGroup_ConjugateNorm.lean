-- Prove2me | Definitions.hex_a8.hex_a9.Def_GroundTheory_GlobalFields_IdeleClassGroup_ConjugateNorm
-- name    : GroundTheory_GlobalFields_IdeleClassGroup_ConjugateNorm
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T15:44:44.371054+00:00
-- url     : https://prove2.me/theorems/a8a9b424-4e5a-5be8-919d-09955790c64e
-- title:
--   Conjugate Norm
-- statement:
--   Definitions and structural lemmas for Conjugate Norm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/IdeleClassGroup/ConjugateNorm.lean

import Mathlib
import Definitions.hex_82.hex_5c.Def_GroundTheory_GlobalFields_IdeleGroups_GaloisOnAdeles_Action
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
namespace GroundTheory.Global
open IsDedekindDomain NumberField AdeleBaseChange
open scoped NumberField.AdeleRing
noncomputable section
variable {K L M : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Field M]
  [NumberField M] [Algebra K L] [Algebra L M] [Algebra K M] [IsScalarTower K L M]
  {ι : Type*} [Fintype ι]
end
end GroundTheory.Global


