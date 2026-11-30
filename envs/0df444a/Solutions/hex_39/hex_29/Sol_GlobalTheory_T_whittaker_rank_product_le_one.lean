-- Prove2me | solution 1 for GlobalTheory.T.whittaker_rank_product_le_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:32:13.41173+00:00
-- url     : https://prove2.me/submissions/8ae59072-95ee-46e5-89f9-2f3a32146041

import Mathlib
import Definitions.hex_69.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerRankProductLeOne
import Mathlib
import Definitions.hex_3f.hex_21.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_GenericUnlinkedGL_UnlinkedRealize
import Definitions.hex_a1.hex_df.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TensorProductRankLeOneStatement
import Definitions.hex_86.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerRankProductLeOneStatement
import Theorems.hex_38.hex_38.Thm_GlobalTheory_CompanionTheory_RgGu_rank_twJacquet_prodIrr_le_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.RgGu
open scoped TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k], GlobalTheory.BZMir.Leib.WhitHeredity k → GlobalTheory.BZSeg.WhitRankIrr k → ∀ (ψ : AddChar k Circle), Continuous ψ → ψ ≠ 1 → ∀ (h N : ℕ) (x : Fin h → IrrGL k) (hd : ∑ a, (x a).1 = N), Module.rank ℂ (TwJacquet (prodIrr x hd) (unipB k (Fin N)) (whitChar ψ N)) ≤ 1 := by
  first | exact @GlobalTheory.CompanionTheory.RgGu.rank_twJacquet_prodIrr_le_one | exact GlobalTheory.CompanionTheory.RgGu.rank_twJacquet_prodIrr_le_one | (intros; apply GlobalTheory.CompanionTheory.RgGu.rank_twJacquet_prodIrr_le_one <;> assumption)
end _root_.GlobalTheory.T
