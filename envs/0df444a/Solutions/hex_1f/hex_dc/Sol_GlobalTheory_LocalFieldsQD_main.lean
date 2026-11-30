-- Prove2me | solution 1 for GlobalTheory.LocalFieldsQD.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T15:27:41.97966+00:00
-- url     : https://prove2.me/submissions/cd875a25-3f89-447e-bc21-9425aed6fa1d

import Mathlib
import Definitions.hex_b6.hex_bd.Def_Formalism_SharpRestriction_LevelLetterCocycles_EmbeddingTypeJumps
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_77.hex_bb.Def_Formalism_SharpRestriction_LevelLetterCocycles_LargeLevelLemmas
import Definitions.hex_27.hex_e8.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_CommutingEndomorphismCondition
import Definitions.hex_2c.hex_c9.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedConclusionOfUsedInputs
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_43.hex_ff.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__RationalDualityOfAllCoefficients_8c9efc4f333ec483
import Definitions.hex_02.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RamificationTwoAndConjugationAtQAndDStatement
import Definitions.hex_7c.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CompletionOverQOrDEqUnramifiedSupSqrtStatement
import Definitions.hex_77.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SqrtNegPrimeMemPadicCyclotomicStatement
import Definitions.hex_d2.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SqrtNegPrimeNotMemMaxUnramifiedStatement
import Definitions.hex_f6.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_StructureUnramifiedAdjoinSqrtNegPrimeStatement
import Definitions.hex_49.hex_67.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalFieldsAtAuxiliaryPrimes
import Theorems.hex_02.hex_49.Thm_GlobalTheory_T_aux_statement
import Theorems.hex_77.hex_94.Thm_GlobalTheory_T_completion_over_q_or_d_eq_unramified_sup_sqrt
import Theorems.hex_03.hex_02.Thm_GlobalTheory_T_sqrt_neg_prime_mem_padic_cyclotomic
import Theorems.hex_de.hex_96.Thm_GlobalTheory_T_sqrt_neg_prime_not_mem_max_unramified
import Theorems.hex_f1.hex_57.Thm_GlobalTheory_T_structure_unramified_adjoin_sqrt_neg_prime


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.LocalFieldsQD
namespace GlobalTheory.LocalFieldsQD
theorem _root_.solution : ∀ D : D7, EmbeddingTypeJumps.Conclusion0 D ∧ EmbeddingTypeJumps.Conclusion1 D := by
  intro D
  refine ⟨fun i hi w hw => ?_, GlobalTheory.T.aux_statement D⟩
  obtain ⟨M, hM, y, hy, hK⟩ := GlobalTheory.T.completion_over_q_or_d_eq_unramified_sup_sqrt D i hi w hw
  obtain ⟨-, -, hq8, hd16, -⟩ := D.host.hyp
  have h4 : D.nd.l i % 4 = 3 := by rcases hi with h | h <;> rw [h] <;> omega
  have h2 : D.nd.l i ≠ 2 := by omega
  obtain ⟨e1, e2, e3, e4⟩ := GlobalTheory.T.structure_unramified_adjoin_sqrt_neg_prime (D.nd.l i) h2 (D.nbr i w hw).Kw M y hM hy
    (GlobalTheory.T.sqrt_neg_prime_not_mem_max_unramified _ y hy) (GlobalTheory.T.sqrt_neg_prime_mem_padic_cyclotomic _ h4 y hy) hK
  exact ⟨⟨y, hy, e1⟩, e2, e3, e4⟩
end GlobalTheory.LocalFieldsQD
