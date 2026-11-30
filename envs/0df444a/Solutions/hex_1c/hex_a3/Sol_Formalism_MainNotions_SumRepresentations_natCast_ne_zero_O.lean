-- Prove2me | solution 1 for Formalism.MainNotions.SumRepresentations.natCast_ne_zero_O
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T18:59:14.931337+00:00
-- url     : https://prove2.me/submissions/5a1c02ec-762d-487d-acf4-95d9a21853f7

import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_53.hex_f9.Def_Formalism_PadicSubsetSums_StableGradedCounts_CardLtAddCardGtAddCardEq
import Definitions.hex_88.hex_4f.Def_Formalism_PadicSubsetSums_StableGradedCounts_ContinuousCoeffCharpolyRev
import Definitions.hex_8e.hex_73.Def_Formalism_SharpRestriction_LevelLetterCocycles_ExistsInertiaCharpolyFactorOfTameType
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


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
theorem _root_.solution (i : N.Loc) (n : ℕ) (hn : n ≠ 0) : ((n : ℕ) : N.O i) ≠ 0 := by
  intro h
  have h1 : ((n : ℕ) : what₂.LL) ≠ 0 := by
    intro h0
    have h2 := congrArg what₂.embLL h0
    rw [map_natCast, map_zero] at h2
    exact hn (by exact_mod_cast h2)
  have h3 : N.embK i ((n : ℕ) : what₂.LL) = 0 := by
    rw [map_natCast, ← map_natCast (algebraMap (N.O i) (FractionRing (N.O i))), h, map_zero]
  exact h1 ((map_eq_zero (N.embK i)).mp h3)
end Formalism.MainNotions.SumRepresentations
