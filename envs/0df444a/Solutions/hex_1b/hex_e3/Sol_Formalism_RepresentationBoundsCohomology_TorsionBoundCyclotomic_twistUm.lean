-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic.twistUm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T23:02:30.263804+00:00
-- url     : https://prove2.me/submissions/b423c750-70fa-4d34-8702-b2aa60c2ed33

import Definitions.hex_d8.hex_f3.Def_Formalism_WachLatticeTwists_HodgeTateChains_GammaIterateMatrixCongruence
import Definitions.hex_f4.hex_4e.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_FrobeniusPowerCongruenceHolds
import Definitions.hex_63.hex_71.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_UnitCongruenceGivesPerturbation
import Definitions.hex_a2.hex_52.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_MemSmulTopOf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
open Matrix
namespace Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
theorem _root_.solution : StatTwistUm := by
  intro R _ t c r Um hc hU i j
  have e : (c • Um - 1) i j = (c - 1) * Um i j + (Um - 1) i j := by
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
  rw [e]
  exact dvd_add (Dvd.dvd.mul_right hc _) (hU i j)
end Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
