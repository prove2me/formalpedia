-- Prove2me | solution 1 for GlobalTheory.T.subquotient_scalar_action_mod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T05:51:28.438937+00:00
-- url     : https://prove2.me/submissions/2e8db782-4379-42dd-b3d2-62e163e1eff8

import Mathlib
import Definitions.hex_01.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubquotientScalarActionMod
import Definitions.hex_62.hex_8c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_SquareIntegrableTempered_CasselmanCriterion_Zj
import Definitions.hex_9f.hex_41.Def_GroundTheory_AutomorphicForms_SupercuspidalCoefficients
import Definitions.hex_e4.hex_53.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubquotientScalarActionModStatement
import Theorems.hex_0b.hex_6a.Thm_GlobalTheory_CompanionTheory_SubQuotScalar_sub_smul_mem_of_equiv_subQuot


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {M W X : Type} [Group M] [AddCommGroup W] [Module ℂ W] [AddCommGroup X] [Module ℂ X] (ρ : Representation ℂ M W) (σ : Representation ℂ M X) (S T : Subrepresentation ρ), Nonempty ((subQuot S T).Equiv σ) → ∀ (g : M) (c : ℂ), (∀ x, σ g x = c • x) → ∀ s ∈ S.toSubmodule, ρ g s - c • s ∈ T.toSubmodule := by
  first | exact @GlobalTheory.CompanionTheory.SubQuotScalar.sub_smul_mem_of_equiv_subQuot | exact GlobalTheory.CompanionTheory.SubQuotScalar.sub_smul_mem_of_equiv_subQuot | (intros; apply GlobalTheory.CompanionTheory.SubQuotScalar.sub_smul_mem_of_equiv_subQuot <;> assumption)
end _root_.GlobalTheory.T
