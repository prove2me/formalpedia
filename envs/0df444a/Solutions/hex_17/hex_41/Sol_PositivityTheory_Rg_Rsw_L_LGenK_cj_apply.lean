-- Prove2me | solution 1 for PositivityTheory.Rg.Rsw.L.LGenK.cj_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:11:45.483273+00:00
-- url     : https://prove2.me/submissions/32b8a7ef-4677-4d6d-8ed1-9025e889a04b

import Mathlib
import Definitions.hex_b2.hex_b2.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_LGenKA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L PositivityTheory.Rg.Rsw.L.LGenK
open Matrix
variable {n : Type} [Fintype n] [DecidableEq n]
namespace PositivityTheory.Rg.Rsw.L.LGenK
theorem _root_.solution {R : Type} [CommRing R] (s : R →+* R) {m p : Type} (M : Matrix m p R) (i : p) (j : m) :
    cj s M i j = s (M j i) := rfl
end PositivityTheory.Rg.Rsw.L.LGenK
