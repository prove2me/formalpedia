-- Prove2me | solution 1 for GlobalTheory.T.surjective_hMap_zero_of_staircase
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:09:16.937441+00:00
-- url     : https://prove2.me/submissions/e84c77da-5fbb-454e-b247-8867c8da820c

import Mathlib
import Definitions.hex_d9.hex_bb.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PermRepSingle
import Definitions.hex_0e.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_QuillenStaircaseStepSurjective
import Definitions.hex_6d.hex_12.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_ExistsSyzygyFactorization
import Definitions.hex_6a.hex_98.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_HomologicalStability_LinkExactnessStability_SurjectiveHMapZeroOfStaircase
import Theorems.hex_18.hex_fd.Thm_GlobalTheory_HomStab_Staircase_main
import Theorems.hex_7f.hex_e2.Thm_GlobalTheory_HomStab_TruncFirstCycles_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits GlobalTheory.HomStab
open CategoryTheory CategoryTheory.Limits GlobalTheory.HomStab
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k G : Type) [CommRing k] [Group G] (i : ℕ) (C : ℕ → Rep k G) (d : ∀ p, C (p + 1) ⟶ C p), (∀ p, d (p + 1) ≫ d p = 0) → Function.Surjective (d 0).hom → (∀ p, p + 1 ≤ i → Function.Exact (d (p + 1)).hom (d p).hom) → (∀ p q, 1 ≤ p → p + q = i → Function.Exact (hMap (d (p + 1)) q).hom (hMap (d p) q).hom) → Function.Surjective (hMap (d 0) i).hom := by
  first
  | exact @GlobalTheory.HomStab.Staircase.main
end _root_.GlobalTheory.T
