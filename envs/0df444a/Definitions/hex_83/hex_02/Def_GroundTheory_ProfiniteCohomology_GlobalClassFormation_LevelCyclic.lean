-- Prove2me | Definitions.hex_83.hex_02.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LevelCyclic
-- name    : GroundTheory_ProfiniteCohomology_GlobalClassFormation_LevelCyclic
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-02T18:05:15.393068+00:00
-- url     : https://prove2.me/theorems/83029d7d-67c6-5257-808b-1187f1270d21
-- title:
--   Level Cyclic
-- statement:
--   Definitions and structural lemmas for Level Cyclic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/LevelCyclic.lean

import Mathlib
import Definitions.hex_fe.hex_c0.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LevelDefs
import Definitions.hex_ec.hex_04.Def_GroundTheory_GlobalFields_SecondInequality_Cyclic
import Definitions.hex_47.hex_7f.Def_GroundTheory_TateCohomology_HerbrandTate
import Definitions.hex_40.hex_6a.Def_GroundTheory_TateCohomology_Herbrand
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.ProfCoh
open CategoryTheory CategoryTheory.Limits GroundTheory.Global NumberField Module
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]
variable [IsCyclic Gal(L/K)]
end GroundTheory.ProfCoh


