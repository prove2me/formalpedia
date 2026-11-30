-- Prove2me | solution 1 for Formalism.MainNotions.SumRepresentations.T_closed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T22:27:25.522586+00:00
-- url     : https://prove2.me/submissions/56cf0b8d-c8e2-4b36-a7c5-d980d851b279

import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_53.hex_f9.Def_Formalism_PadicSubsetSums_StableGradedCounts_CardLtAddCardGtAddCardEq
import Definitions.hex_88.hex_4f.Def_Formalism_PadicSubsetSums_StableGradedCounts_ContinuousCoeffCharpolyRev
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Theorems.hex_34.hex_1c.Thm_Formalism_MainNotions_SumRepresentations_closed_of_adic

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
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂)
namespace Formalism.MainNotions.SumRepresentations
theorem _root_.solution (i : N.Loc) : IsClosed ((N.T i : Set (N.X i → N.O i))) :=
  closed_of_adic (N.O_adic i) (Subalgebra.toSubmodule (N.T i))
end Formalism.MainNotions.SumRepresentations
