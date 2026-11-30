-- Prove2me | solution 1 for P2M_GroundTheory_ProfCoh_ideleClassRep___apply_7a9b0b51af30
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:47:41.376807+00:00
-- url     : https://prove2.me/submissions/2f441e7c-d187-4e54-a9f5-b9f436449679

import Mathlib
import Definitions.hex_82.hex_5c.Def_GroundTheory_GlobalFields_IdeleGroups_GaloisOnAdeles_Action
import Definitions.hex_fe.hex_c0.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LevelDefs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open GroundTheory.Global NumberField
variable (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
variable {K L}
omit [NumberField K]
namespace GroundTheory.ProfCoh
theorem _root_.solution (σ : Gal(L/K)) (x : Additive (IdeleClassGroup L)) :
    (ideleClassRep K L).ρ σ x = Additive.ofMul (σ • Additive.toMul x) :=
  rfl
end GroundTheory.ProfCoh
