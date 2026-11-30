-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ConeZig.BB_dv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T21:05:15.785136+00:00
-- url     : https://prove2.me/submissions/7665eb6e-0a0a-4b70-a4cd-9661a2836c11

import Mathlib
import Definitions.hex_44.hex_75.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_ConeSectionRestriction_CechDefs
import Definitions.hex_08.hex_b0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_TotPairing
import Definitions.hex_9b.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DvMemOf
import Definitions.hex_45.hex_14.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeZigzagCompat
import Definitions.hex_9a.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NegOneSmulCancel
import Theorems.hex_09.hex_d2.Thm_GlobalTheory_CompanionTheory_ConeZig_d_resB
import Theorems.hex_b3.hex_c1.Thm_GlobalTheory_CompanionTheory_ConeZig_dv_apply
import Theorems.hex_37.hex_74.Thm_GlobalTheory_CompanionTheory_ConeZig_bm_apply
import Theorems.hex_17.hex_44.Thm_GlobalTheory_CompanionTheory_ConeZig_BB_apply
import Theorems.hex_18.hex_15.Thm_GlobalTheory_CompanionTheory_ConeZig_d_LL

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
theorem _root_.solution (hb : ∀ α, resB A (hWV α) z = CH.d _ 1 (b α)) (p q : ℕ) (x : (KK A W).X p q) :
    (KK A W).dv (p + 1) (q + 1) (BB b p q x) = BB b p (q + 1) ((KK A W).dv p q x) := by
  funext i
  rw [dv_apply, BB_apply, BB_apply, bm_apply, bm_apply, CrystallineSemistableComparison.P.leibniz, d_LL b hWV z hb, map_zero, smul_zero, add_zero,
    d_resB]
  rfl
end GlobalTheory.CompanionTheory.ConeZig
