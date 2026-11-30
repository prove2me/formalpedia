-- Prove2me | solution 1 for GlobalTheory.CartanExists.exists_isCartan
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T19:44:58.493372+00:00
-- url     : https://prove2.me/submissions/dcdf3ca5-8446-4f6e-83d4-6932bdf796ad

import Mathlib
import Definitions.hex_0f.hex_8b.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_SingularValueFrame
import Definitions.hex_13.hex_17.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_PolarJmConjTranspose
import Definitions.hex_97.hex_15.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_ExpInPPosDef
import Definitions.hex_9f.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCartanDecomposition
import Theorems.hex_25.hex_d7.Thm_GlobalTheory_CartanExists_isInK_of_mem
import Theorems.hex_35.hex_78.Thm_GlobalTheory_CartanExists_isInP_of_inP
import Theorems.hex_15.hex_8d.Thm_ReciprocityTheory_ChartRestriction_DS_polar_UJ


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.RealRankSubgroupMembership
open GlobalTheory GlobalTheory.CartanExists
variable {n : ℕ} (ε : Fin n → Bool)
namespace GlobalTheory.CartanExists
theorem _root_.solution : ∀ (n : ℕ) (ε : Fin n → Bool) (g : Matrix (Fin n) (Fin n) ℂ), IsInU ε g →
    ∃ X, IsCartan ε g X := by
  intro n ε g hg
  obtain ⟨k, hk, Y, hY, rfl⟩ := ReciprocityTheory.ChartRestriction.DS.polar_UJ (ε := ε) (g := g) hg
  refine ⟨Y, isInP_of_inP ε hY, k, 1, isInK_of_mem ε hk,
    ⟨one_mem _, fun _ _ h => Matrix.one_apply_ne fun e => h (congrArg ε e)⟩, by rw [Matrix.mul_one]⟩
end GlobalTheory.CartanExists
