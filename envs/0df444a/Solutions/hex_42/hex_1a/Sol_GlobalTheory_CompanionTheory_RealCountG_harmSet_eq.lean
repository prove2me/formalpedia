-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RealCountG.harmSet_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T18:32:42.276242+00:00
-- url     : https://prove2.me/submissions/804cb152-9d64-4def-83ee-6ff67ee06f5f

import Mathlib
import Definitions.hex_62.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCliff
import Definitions.hex_9d.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WtRInjective
import Theorems.hex_4b.hex_25.Thm_GlobalTheory_CompanionTheory_RealCountG_wtR_muZ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealCountG
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount
variable {n : ℕ}
open Classical
namespace GlobalTheory.CompanionTheory.RealCountG
theorem _root_.solution (lam : Fin n → ℤ) : harmSet lam = (harmZ lam).image wtR := by
  unfold harmSet harmZ
  rw [Finset.image_image]
  refine Finset.image_congr fun lev _ => ?_
  exact (wtR_muZ lam _).symm
end GlobalTheory.CompanionTheory.RealCountG
