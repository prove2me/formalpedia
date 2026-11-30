-- Prove2me | solution 1 for GlobalTheory.T.mulVec_mid_block_decomp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:31:43.433295+00:00
-- url     : https://prove2.me/submissions/5fa38cf8-07f8-48f0-95bf-7cddc834e775

import Mathlib
import Definitions.hex_ff.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MulVecMidBlockDecomp
import Mathlib
import Definitions.hex_95.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUMOfMem
import Definitions.hex_0d.hex_57.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MulVecMidBlockDecompStatement
import Theorems.hex_6d.hex_8d.Thm_GlobalTheory_CompanionTheory_BZPsiPG_qp_mulVec_midV_exists_top


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib GlobalTheory.CompanionTheory.Rodier GlobalTheory.CompanionTheory.BZPsiPG
open scoped TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (i t : ℕ) (q : Qp k i t) (v : Fin t → k), ∃ x : Fin i → k, ((q : GL (Fin (i + t)) k) : Matrix (Fin (i + t)) (Fin (i + t)) k).mulVec (midV k i t v) = topV k i t x + midV k i t ((((qBlocks k i t q).2 : GL (Fin t) k) : Matrix (Fin t) (Fin t) k).mulVec v) := by
  first | exact @GlobalTheory.CompanionTheory.BZPsiPG.qp_mulVec_midV_exists_top | exact GlobalTheory.CompanionTheory.BZPsiPG.qp_mulVec_midV_exists_top | (intros; apply GlobalTheory.CompanionTheory.BZPsiPG.qp_mulVec_midV_exists_top <;> assumption)
end _root_.GlobalTheory.T
