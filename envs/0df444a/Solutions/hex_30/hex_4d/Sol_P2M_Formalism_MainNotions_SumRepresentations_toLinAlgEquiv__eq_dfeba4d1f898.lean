-- Prove2me | solution 1 for P2M_Formalism_MainNotions_SumRepresentations_toLinAlgEquiv__eq_dfeba4d1f898
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T04:42:39.16105+00:00
-- url     : https://prove2.me/submissions/1fb255de-2625-4537-a90a-5967a0fef23c

import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_53.hex_f9.Def_Formalism_PadicSubsetSums_StableGradedCounts_CardLtAddCardGtAddCardEq
import Definitions.hex_88.hex_4f.Def_Formalism_PadicSubsetSums_StableGradedCounts_ContinuousCoeffCharpolyRev
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.SumRepresentations
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions.N Polynomial NumberField IsDedekindDomain ReciprocityTheory.Gal Topology
namespace Formalism.MainNotions.SumRepresentations
theorem _root_.solution {K : Type} [CommRing K] {n : ℕ} (M : Matrix (Fin n) (Fin n) K) :
    (Matrix.toLinAlgEquiv' M : Module.End K (Fin n → K)) = Matrix.toLin' M := rfl
end Formalism.MainNotions.SumRepresentations
