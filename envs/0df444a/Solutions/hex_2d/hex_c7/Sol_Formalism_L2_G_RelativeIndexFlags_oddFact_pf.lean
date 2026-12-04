-- Prove2me | solution 1 for Formalism.L2.G.RelativeIndexFlags.oddFact_pf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T21:22:51.128397+00:00
-- url     : https://prove2.me/submissions/3e9828bb-51d3-453c-9955-ce31be079361

import Definitions.hex_bf.hex_af.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_WeylLatticeDescentOfIntegralModels
import Definitions.hex_f5.hex_8e.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_OddDualWeyl
import Definitions.hex_8b.hex_6c.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_WeylLatticeDescentHolds
import Theorems.hex_5b.hex_5a.Thm_oddDualWeyl


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.RelativeIndexFlags
open Formalism.L2.G.Cmp
namespace Formalism.L2.G.RelativeIndexFlags
theorem _root_.solution {K : Type} [Field K] (O : Type) [CommRing O] [Algebra O K] (m : ℕ) (lam : Fin (m + 1) → ℤ) :
    OddFact (K := K) O m lam := oddDualWeyl O m lam
end Formalism.L2.G.RelativeIndexFlags
