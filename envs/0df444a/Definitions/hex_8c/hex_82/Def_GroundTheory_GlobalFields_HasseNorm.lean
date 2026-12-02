-- Prove2me | Definitions.hex_8c.hex_82.Def_GroundTheory_GlobalFields_HasseNorm
-- name    : GroundTheory_GlobalFields_HasseNorm
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-02T10:22:53.94206+00:00
-- url     : https://prove2.me/theorems/8c823bca-e2bf-5efd-8ff6-d46c1f2988f6
-- title:
--   Hasse Norm
-- statement:
--   Definitions and structural lemmas for Hasse Norm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/HasseNorm.lean

import Mathlib
import Definitions.hex_ec.hex_04.Def_GroundTheory_GlobalFields_SecondInequality_Cyclic
import Definitions.hex_65.hex_77.Def_GroundTheory_GlobalFields_IdeleGroups_LocalNormsEverywhere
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
open NumberField GroundTheory.GroupCoh Module IsDedekindDomain AdeleBaseChange
universe u
section
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]
end
section Quadratic
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
end Quadratic
end GroundTheory.Global


