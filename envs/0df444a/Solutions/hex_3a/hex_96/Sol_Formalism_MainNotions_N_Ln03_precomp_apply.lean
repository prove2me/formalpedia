-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln03.precomp_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T17:18:34.821541+00:00
-- url     : https://prove2.me/submissions/1794e43a-cb62-4f30-b7fd-0d2b61495e5f

import Definitions.hex_22.hex_2a.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingEveryOrdering
import Definitions.hex_98.hex_ed.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Graded
import Definitions.hex_96.hex_01.Def_Formalism_SharpRestriction_LevelLetterCocycles_CyclotomicPowerSeries_LinkRing
import Definitions.hex_76.hex_a4.Def_Formalism_SharpRestriction_LevelLetterCocycles_MapEvalPsPi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln03
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br Formalism.ExponentWindows Formalism.ExponentWindows.G TensorProduct
variable (LL : Type) [Field LL] (l : ℕ) [Fact l.Prime]
namespace Formalism.MainNotions.N.Ln03
theorem _root_.solution (s : ℕ) (a : (ZMod (l ^ (s + 1)))ˣ) (f : LevelStatements.Link.Ks LL l s) (ζ : Rs LL l s) :
    precomp LL l s a f ζ = f (powR LL l s a ζ) := rfl
end Formalism.MainNotions.N.Ln03
