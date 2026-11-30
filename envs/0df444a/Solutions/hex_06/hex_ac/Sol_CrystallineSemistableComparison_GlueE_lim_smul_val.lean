-- Prove2me | solution 1 for CrystallineSemistableComparison.GlueE.lim_smul_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T18:56:00.151252+00:00
-- url     : https://prove2.me/submissions/69ad21ff-80a4-4de9-9cdd-76b61879154d

import Mathlib
import Definitions.hex_79.hex_22.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_InstAddCommGroup
import Definitions.hex_bd.hex_42.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AtlasGroupActions_TowerSmulZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory
universe u v w
open CrystallineSemistableComparison CrystallineSemistableComparison.GlueE
namespace CrystallineSemistableComparison.GlueE
theorem _root_.solution {R : Type} [CommRing R] (S : Sys.{w} R) (c : R) (x : S.lim) (n : ℕ) : (c • x).1 n = c • x.1 n := rfl
end CrystallineSemistableComparison.GlueE
