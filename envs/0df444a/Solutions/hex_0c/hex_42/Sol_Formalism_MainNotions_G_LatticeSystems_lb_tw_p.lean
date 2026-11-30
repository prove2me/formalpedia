-- Prove2me | solution 1 for Formalism.MainNotions.G.LatticeSystems.lb_tw_p
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T12:36:20.405996+00:00
-- url     : https://prove2.me/submissions/16497d0c-dec5-4dd9-9116-f3c5b4a78c1e

import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_cb.hex_46.Def_Formalism_SharpRestriction_GrowthBounds_SelectionLemmas
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems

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
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.LatticeSystems
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility MvPolynomial
variable {p : ℕ}
namespace Formalism.MainNotions.G.LatticeSystems
theorem _root_.solution (G : GAtP p) (v : Fin G.P.nV) (s : ℕ) (x : Fin (G.P.m + 1) → G.P.Qq v) (i : Fin (G.P.m + 1)) :
    twistVec (G.P.ι v) (G.P.σ v) s ((p : G.P.W v) • x) i = (p : G.Kf) * G.P.ι v ((G.P.σ v ^ s) (x i)) := by
  show G.P.ι v ((G.P.σ v ^ s) ((p : G.P.W v) • x i)) = _
  rw [Algebra.smul_def, map_natCast, map_mul, map_mul, map_natCast, map_natCast]
end Formalism.MainNotions.G.LatticeSystems
