-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BZInd.leviTo_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T16:17:24.437698+00:00
-- url     : https://prove2.me/submissions/1ded6111-ec59-4f74-85e1-59c0da713cf7

import Mathlib
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_c6.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InductionFiniteLength
import Definitions.hex_1c.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviBlocksParabolicInductionFiniteLength
import Definitions.hex_ae.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIrreducibleSecondFactorOfIrreducibleProduct
import Definitions.hex_96.hex_fa.Def_GroundTheory_AutomorphicForms_FiniteLength
import Definitions.hex_29.hex_75.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ParabolicInductionFiniteLength
import Theorems.hex_ed.hex_3e.Thm_GlobalTheory_JacquetBlocks_leviEmb_apply_of_blk_ne
import Theorems.hex_41.hex_d2.Thm_GlobalTheory_JacquetBlocks_leviProj_eq_of_coe_eq
import Theorems.hex_4d.hex_01.Thm_GlobalTheory_Parabolic_mem_levi


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZInd
open GroundTheory.Automorphic.Parabolic (levi levi_le_blockUpper mem_levi sqrtModular invSqrtModular leviIncl
  parabolicInd parabolicIndSpace)
open GroundTheory.Automorphic.Iwasawa (blockUpper)
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {r : ℕ} {d : Fin r → ℕ} {W : Type} [AddCommGroup W] [Module ℂ W]
namespace GlobalTheory.CompanionTheory.BZInd
theorem _root_.solution : Function.Surjective (leviTo k d) := by
  intro g
  have hmem : GlobalTheory.SmGL.leviEmb k (stdE d) g ∈ levi k (∑ a, d a) (pos d) := by
    rw [mem_levi]
    intro i j hij
    exact GlobalTheory.JacquetBlocks.leviEmb_apply_of_blk_ne (stdE d) g (fun h => hij (congrArg Fin.val h))
  refine ⟨⟨_, hmem⟩, ?_⟩
  exact GlobalTheory.JacquetBlocks.leviProj_eq_of_coe_eq (stdE d) _ g rfl
end GlobalTheory.CompanionTheory.BZInd
