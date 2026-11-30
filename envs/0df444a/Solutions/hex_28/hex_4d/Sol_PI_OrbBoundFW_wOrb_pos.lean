-- Prove2me | solution 1 for PI.OrbBoundFW.wOrb_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T15:32:28.484471+00:00
-- url     : https://prove2.me/submissions/9ebecccc-3c27-47dd-8292-bd3e9733ce04

import Definitions.hex_fc.hex_ad.Def_Formalism_SharpRestriction_Divisibility_OrbitPlaces
import Definitions.hex_9b.hex_e3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_OrbitValuationBounds_HidaSetting

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open NumberField IsDedekindDomain Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.G Formalism.MainNotions.OrbitPlaces
open PI PI.OrbBoundFW
variable {D : D7} {L : SizeData₂ D}
namespace PI.OrbBoundFW
theorem _root_.solution {X : Inst D L} {E : Ent D} (hS : Shape D L X E) (p : ℕ) {i : ℕ} (hi : i < D.R.m) (z : Pl D)
    (s : ZMod (nP D p)) : 0 < wOrb D p i z s := by
  unfold wOrb
  exact hS.wpos i hi _
end PI.OrbBoundFW
