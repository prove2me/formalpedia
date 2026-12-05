-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CatPrism.val_top
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:29:47.067301+00:00
-- url     : https://prove2.me/submissions/8d09b5e2-fd29-4de0-b852-5dd9b5e9fc1d

import Mathlib
import Definitions.hex_bd.hex_5f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalSystemQuotients_ModFSW
import Definitions.hex_1d.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PullEqOfNatTrans
import Theorems.hex_52.hex_af.Thm_GlobalTheory_CompanionTheory_CatPrism_chain_top
import Theorems.hex_96.hex_d9.Thm_GlobalTheory_CompanionTheory_CatPrism_cochain_congr
import Theorems.hex_41.hex_2f.Thm_GlobalTheory_CompanionTheory_CatPrism_up_top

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
open CategoryTheory CrystallineSemistableComparison
open GlobalTheory.CatH (face toLast)
universe w w' v u v' u'
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CatPrism
variable {R R' : Type} [CommRing R] [CommRing R'] {σ : R →+* R'} {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']
  {F : C ⥤ ModuleCat.{w} R} {F' : C' ⥤ ModuleCat.{w'} R'}
variable {n p : ℕ}
variable (m₂ : CH.Mor F F' σ) {G₁ : C' ⥤ C} (α : G₁ ⟶ m₂.G)
theorem solution (s : ComposableArrows C' n) (f : CH.Cn F n) :
    val m₂ α s f (monotone_const : Monotone fun _ : Fin (n + 1) => Fin.last 1) monotone_id = m₂.pullC n f s := by
  refine congrArg (m₂.τ _) ((cochain_congr f (chain_top α s) _ (𝟙 _) ?_).trans ?_)
  · refine Eq.trans ?_ (Category.comp_id _).symm
    refine Eq.trans ?_ (eqToHom_refl _ rfl).symm
    change (cyl α).map (up s (Fin.last 1) (Fin.last n)) = 𝟙 _
    rw [up_top, (cyl α).map_id]
  · rw [F.map_id]; rfl
