-- Prove2me | solution 1 for LateralTheory.EWeil.ArtinCut.goal_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T10:36:18.352918+00:00
-- url     : https://prove2.me/submissions/ae32c8ae-db30-4613-b0e5-d669f4ce6a03

import Definitions.hex_f1.hex_da.Def_Development_EtaleCohomology_WeilConjectures_FermatCount
import Definitions.hex_8a.hex_e6.Def_Development_EtaleCohomology_EtaleSheaves_EtaleBaseChangeFractionFieldIndEtaleOverPolynomi
import Definitions.hex_4a.hex_78.Def_Development_EtaleCohomology_WeilConjectures_ArtinCut

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory.E.t_E3Cut (Et IE SHExists IEComp pC)
open LateralTheory LateralTheory.EWeil LateralTheory.EWeil.ArtinCut
namespace LateralTheory.EWeil.ArtinCut
theorem _root_.solution (h1 : Low) (h2 : Step) (h3 : Final) : Artin := by
  refine h3 fun hb d => ?_
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    match d, ih with
    | 0, _ => exact (h1 hb).1
    | 1, _ => exact (h1 hb).2
    | e + 2, ih => exact h2 hb (e + 1) (by omega) fun b hb' => ih b (by omega)
end LateralTheory.EWeil.ArtinCut
