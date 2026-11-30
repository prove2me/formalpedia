-- Prove2me | solution 1 for Formalism.L2.finrank_Mt_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T09:33:10.292142+00:00
-- url     : https://prove2.me/submissions/df75ea3e-71ec-41fa-84bf-d9b7aa9378f8

import Definitions.hex_33.hex_93.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_HeckeStdTwOfStd
import Definitions.hex_b3.hex_41.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocsCoverTw
import Definitions.hex_36.hex_6c.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverThm
import Theorems.hex_e9.hex_8d.Thm_Formalism_L2_finrank_eq_of_semilinear

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Module Module.End
open Formalism Formalism.L2
variable {D : D7} {M : MtFam D}
namespace Formalism.L2
theorem _root_.solution (T : NormalizedLocalCompatibility D M) {j : ℕ} {w : D.what₂.places.Pl} {i : D.nd.Loc} (h : i ∈ D.nd.locs j w) :
    finrank (D.nd.O i) (D.nd.Mt i) =
      finrank (FractionRing (T.B.Oc j w)) (NCov.part (heckeAlg T.B j w) (T.mx j w i)) := by
  rw [← Module.finrank_baseChange (R := FractionRing (D.nd.O i)) (S := D.nd.O i) (M' := D.nd.Mt i)]
  exact finrank_eq_of_semilinear (T.phK j w i h) (T.Psi j w i h) _ (T.Psi_inj j w i h) (T.Psi_range j w i h)
end Formalism.L2
