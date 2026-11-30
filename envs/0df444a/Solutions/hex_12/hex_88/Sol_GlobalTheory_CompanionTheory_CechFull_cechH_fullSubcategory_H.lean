-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CechFull.cechH_fullSubcategory_H
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T20:36:56.015133+00:00
-- url     : https://prove2.me/submissions/19c043a9-e948-46b8-a696-58825460ef79

import Mathlib
import Definitions.hex_dd.hex_39.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_GlobalSerreRelations_CechAugRowU
import Definitions.hex_4e.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CechCohomologyFullSubcategoryIso
import Theorems.hex_d8.hex_93.Thm_GlobalTheory_CompanionTheory_CechFull_pull_pull_of_inv
import Theorems.hex_06.hex_41.Thm_GlobalTheory_CompanionTheory_CechFull_down_up_pullC
import Theorems.hex_89.hex_c9.Thm_GlobalTheory_CompanionTheory_CechFull_up_down_pullC
import Theorems.hex_17.hex_6d.Thm_P2M_GlobalTheory_CompanionTheory_CechFull_upX___ccf5ce459506
import Theorems.hex_06.hex_8a.Thm_P2M_GlobalTheory_CompanionTheory_CechFull_downX___cc3e1b77777a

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
namespace GlobalTheory.CompanionTheory.CechFull
theorem _root_.solution : ∀ {R : Type} [CommRing R] {C : Type u} [Category.{v} C] (F : C ⥤ ModuleCat.{w} R)
    (Q : ObjectProperty C) {ι : Type} (W : ι → ObjectProperty C), (∀ α, W α ≤ Q) → ∀ q p,
    Nonempty ((cechH (Q.ι ⋙ F) (fun α (T : Q.FullSubcategory) => W α T.obj) q).cx.H p ≃ₗ[R] (cechH F W q).cx.H p) := by
  intro R _ C _ F Q ι W hW q p
  exact ⟨equivH (cosHom (upX F hW q) (upX_δ F hW q)) (cosHom (downX (Q := Q) F q) (downX_δ F q))
    (fun n x => funext fun i => pull_pull_of_inv (upM F hW i) (downM F i) (down_up_pullC F hW i) q (x i))
    (fun n x => funext fun i => pull_pull_of_inv (downM F i) (upM F hW i) (up_down_pullC F hW i) q (x i)) p⟩
end GlobalTheory.CompanionTheory.CechFull
