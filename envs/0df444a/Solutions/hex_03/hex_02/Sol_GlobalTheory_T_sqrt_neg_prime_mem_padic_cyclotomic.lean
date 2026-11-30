-- Prove2me | solution 1 for GlobalTheory.T.sqrt_neg_prime_mem_padic_cyclotomic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T07:26:42.694612+00:00
-- url     : https://prove2.me/submissions/fe274676-4362-45ee-b1b0-cf9e46da81ef

import Mathlib
import Definitions.hex_85.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SqrtNegPrimeMemPadicCyclotomic
import Mathlib
import Definitions.hex_b6.hex_bd.Def_Formalism_SharpRestriction_LevelLetterCocycles_EmbeddingTypeJumps
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_77.hex_bb.Def_Formalism_SharpRestriction_LevelLetterCocycles_LargeLevelLemmas
import Definitions.hex_27.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_CommutingEndomorphismCondition
import Definitions.hex_2c.hex_c9.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedConclusionOfUsedInputs
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_43.hex_ff.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__RationalDualityOfAllCoefficients_8c9efc4f333ec483
import Definitions.hex_77.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SqrtNegPrimeMemPadicCyclotomicStatement
import Theorems.hex_9d.hex_d5.Thm_GlobalTheory_sqrt_neg_l_mem_adjoin_roots_of_unity


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime], l % 4 = 3 → ∀ y : Om l, y ^ 2 = -(l : Om l) → y ∈ IntermediateField.adjoin ℚ_[l] {x : Om l | x ^ (l ^ 1) = 1} := by
  first | exact @GlobalTheory.sqrt_neg_l_mem_adjoin_roots_of_unity | exact GlobalTheory.sqrt_neg_l_mem_adjoin_roots_of_unity | (intros; apply GlobalTheory.sqrt_neg_l_mem_adjoin_roots_of_unity <;> assumption)
end _root_.GlobalTheory.T
