-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ArtinTower.stable_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T18:57:20.081632+00:00
-- url     : https://prove2.me/submissions/305d05e7-c68e-4823-a551-348563da7e1a

import Mathlib
import Definitions.hex_79.hex_22.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_InstAddCommGroup
import Definitions.hex_93.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArtinianLimitLiftOfCompatible
import Theorems.hex_f8.hex_5c.Thm_GlobalTheory_CompanionTheory_ArtinTower_coset_chain
import Theorems.hex_47.hex_73.Thm_GlobalTheory_CompanionTheory_ArtinTower_imgSub_succ_le
import Theorems.hex_5f.hex_ba.Thm_GlobalTheory_CompanionTheory_ArtinTower_imgPt_step

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CrystallineSemistableComparison
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ArtinTower
universe w
variable {W : Type} [CommRing W] (S : Sys.{w} W) (N : ∀ n, Submodule W (S.M n))
  (y : ∀ n, S.M n)
variable {S N y}
namespace GlobalTheory.CompanionTheory.ArtinTower
theorem _root_.solution (hN : ∀ n x, x ∈ N (n + 1) → S.r n x ∈ N n)
    (hy : ∀ n, S.r n (y (n + 1)) - y n ∈ N n) (n : ℕ) [IsArtinian W (S.M n)] :
    ∃ x, x ∈ stable S N y n := by
  obtain ⟨x, hx⟩ := coset_chain (fun k => imgSub S N k n) (fun k => imgSub_succ_le hN k n)
    (fun k => imgPt S y k n) (fun k => imgPt_step hy k n)
  exact ⟨x, hx⟩
end GlobalTheory.CompanionTheory.ArtinTower
