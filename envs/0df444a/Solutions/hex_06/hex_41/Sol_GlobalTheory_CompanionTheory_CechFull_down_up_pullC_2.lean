-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.CechFull.down_up_pullC
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:06:18.101079+00:00
-- url     : https://prove2.me/submissions/984db5d9-369a-467a-a269-9c38c426317b

import Mathlib
import Definitions.hex_dd.hex_39.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GlobalSerreRelations_CechAugRowU
import Definitions.hex_4e.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechCohomologyFullSubcategoryIso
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
universe u v w
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CechFull
variable {R : Type} [CommRing R] {C : Type u} [Category.{v} C]
variable (F : C ⥤ ModuleCat.{w} R) (Q : ObjectProperty C) {ι : Type} (W : ι → ObjectProperty C)
variable {Q W}
theorem solution (hW : ∀ α, W α ≤ Q) {n : ℕ} (i : Fin (n + 1) → ι) (m : ℕ)
    (f : CH.Cn ((capT (subFam Q W) i).ι ⋙ Q.ι ⋙ F) m) :
    (downM F i).pullC m ((upM F hW i).pullC m f) = f := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
