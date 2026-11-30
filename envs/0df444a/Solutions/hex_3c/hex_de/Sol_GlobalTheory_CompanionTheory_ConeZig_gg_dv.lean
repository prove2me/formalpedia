-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ConeZig.gg_dv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T21:03:36.987874+00:00
-- url     : https://prove2.me/submissions/8ac7da86-73df-455d-9974-52baa3e9c7b5

import Mathlib
import Definitions.hex_44.hex_75.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_CechDefs
import Definitions.hex_08.hex_b0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_TotPairing
import Definitions.hex_9b.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DvMemOf
import Definitions.hex_45.hex_14.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeZigzagCompat
import Definitions.hex_9a.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NegOneSmulCancel
import Theorems.hex_09.hex_d2.Thm_GlobalTheory_CompanionTheory_ConeZig_d_resB
import Theorems.hex_b3.hex_c1.Thm_GlobalTheory_CompanionTheory_ConeZig_dv_apply
import Theorems.hex_94.hex_9a.Thm_GlobalTheory_CompanionTheory_ConeZig_cupPow_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConeZig
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] {A : C ⥤ CommAlgCat.{0} R}
variable {N : ℕ} {W : Fin N → ObjectProperty C} (b : ∀ α, Ch A (W α) 1)
variable {V : ObjectProperty C} (hWV : ∀ α, W α ≤ V) (z : Ch A V 2)
namespace GlobalTheory.CompanionTheory.ConeZig
theorem _root_.solution (hz : CH.d _ 2 z = 0) (hb : ∀ α, resB A (hWV α) z = CH.d _ 1 (b α)) (k : ℕ) :
    (KK A W).dv 0 (2 * k + 1) (gg b hWV z k) = aa hWV z (k + 1) := by
  funext i
  rw [dv_apply]
  change CH.d _ _ ((CH.mulP _).cupC _ _ _) = _
  rw [CrystallineSemistableComparison.P.leibniz, d_resB, cupPow_d _ z hz, d_resB, ← hb]
  have e : ((-1 : ℤ) ^ (2 * k)) = 1 := by rw [pow_mul]; simp
  rw [e, one_smul]
  have h0 : resB A (capV hWV i) (0 : Ch A V (2 * k + 1)) = 0 := map_zero ((rM A (capV hWV i)).pullC _)
  rw [h0, map_zero, LinearMap.zero_apply]
  exact zero_add _
end GlobalTheory.CompanionTheory.ConeZig
