-- Prove2me | solution 1 for GlobalTheory.T.levi_embedding_mem_levi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T05:53:34.223655+00:00
-- url     : https://prove2.me/submissions/10d53780-07f2-495e-a995-956aa479d79b

import Mathlib
import Definitions.hex_79.hex_57.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviEmbeddingMemLevi
import Definitions.hex_62.hex_8c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_SquareIntegrableTempered_CasselmanCriterion_Zj
import Definitions.hex_9f.hex_41.Def_GroundTheory_AutomorphicForms_SupercuspidalCoefficients
import Definitions.hex_24.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviEmbeddingMemLeviStatement
import Theorems.hex_04.hex_b2.Thm_GlobalTheory_CompanionTheory_LeviBlockIdx_leviEmb_mem_levi_blockIdx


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
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k], ∀ (h N : ℕ) (d : Fin h → ℕ) (hd : ∑ a, d a = N) (g : Levi k (fun a => Fin (d a))), leviEmb k (stdBlocks d hd) g ∈ GroundTheory.Automorphic.Parabolic.levi k N (Zl.JC.blockIdx d hd) := by
  first | exact @GlobalTheory.CompanionTheory.LeviBlockIdx.leviEmb_mem_levi_blockIdx | exact GlobalTheory.CompanionTheory.LeviBlockIdx.leviEmb_mem_levi_blockIdx | (intros; apply GlobalTheory.CompanionTheory.LeviBlockIdx.leviEmb_mem_levi_blockIdx <;> assumption)
end _root_.GlobalTheory.T
