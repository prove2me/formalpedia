-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TowerExt.baseChange_pr_pow_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:59:45.86613+00:00
-- url     : https://prove2.me/submissions/cc1aed1a-2dcb-404b-94b9-3858e76e05c5

import Mathlib
import Definitions.hex_14.hex_3f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_TwistedRepresentations_Tens
import Definitions.hex_eb.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdicCompleteTensorFiniteStatement
import Definitions.hex_34.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlatBaseChangeLimitSystem
import Theorems.hex_0c.hex_5e.Thm_GlobalTheory_CompanionTheory_TowerExt_pow_smul_eq_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct CrystallineSemistableComparison CrystallineSemistableComparison.Tw
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TowerExt
variable {W : Type} [CommRing W] (l : ℕ) (S : Sys.{1} W) (A : Type) [CommRing A] [Algebra W A]
namespace GlobalTheory.CompanionTheory.TowerExt
theorem _root_.solution (n : ℕ) (hkill : ∀ (x : S.M n), ((l : W) ^ n) • x = 0)
    (u : A ⊗[W] S.lim) : (pr S n).baseChange A (((l : A) ^ n) • u) = 0 := by
  rw [map_smul]
  exact pow_smul_eq_zero l n hkill _
end GlobalTheory.CompanionTheory.TowerExt
