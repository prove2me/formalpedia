-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RealCount.LemmaH.sum_range_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T18:07:25.237843+00:00
-- url     : https://prove2.me/submissions/45cf59e9-2f89-4cba-8f85-68066e5ad5bb

import Definitions.hex_62.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCliff
import Definitions.hex_2d.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DominantEqOfNormGe
import Theorems.hex_95.hex_e3.Thm_GlobalTheory_CompanionTheory_RealCount_LemmaH_map_filter_lt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Finset
open scoped InnerProductSpace
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealCount GlobalTheory.CompanionTheory.RealCount.LemmaH
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.RealCount.LemmaH
theorem _root_.solution (f : Fin n → ℝ) (G : ℕ → ℝ) {k : ℕ} (hk : k ≤ n)
    (hG : ∀ a : Fin n, G a = f a) :
    ∑ i ∈ Finset.range k, G i = ∑ a ∈ univ.filter (fun a : Fin n => (a : ℕ) < k), f a := by
  rw [← map_filter_lt hk, Finset.sum_map]
  exact Finset.sum_congr rfl fun a _ => hG a
end GlobalTheory.CompanionTheory.RealCount.LemmaH
