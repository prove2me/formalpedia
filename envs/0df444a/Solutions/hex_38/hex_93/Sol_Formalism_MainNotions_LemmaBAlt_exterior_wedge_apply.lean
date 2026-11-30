-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.exterior_wedge_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T06:53:40.890848+00:00
-- url     : https://prove2.me/submissions/663986ec-e2dc-41be-87da-98a0e5ffcb23

import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_f2.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_DividedPowerZeroOfGlActionZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
variable {n : ℕ} {P : Type*} [CommRing P]
namespace Formalism.MainNotions.LemmaBAlt
theorem _root_.solution (m : Fin n) (K : Finset (Fin n) → P) (J : Finset (Fin n)) :
    exteriorWedge P m K J = if m ∈ J then exteriorSign P J m * K (J.erase m) else 0 := rfl
end Formalism.MainNotions.LemmaBAlt
