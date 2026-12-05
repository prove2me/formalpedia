-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CatPrism.val_bot
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:31:47.086399+00:00
-- url     : https://prove2.me/submissions/9c63ce96-5caf-48e7-b044-5fac45cb7cc5

import Mathlib
import Definitions.hex_bd.hex_5f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalSystemQuotients_ModFSW
import Definitions.hex_1d.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PullEqOfNatTrans
import Theorems.hex_bf.hex_5a.Thm_GlobalTheory_CompanionTheory_CatPrism_chain_bot
import Theorems.hex_96.hex_d9.Thm_GlobalTheory_CompanionTheory_CatPrism_cochain_congr
import Theorems.hex_b1.hex_ad.Thm_GlobalTheory_CompanionTheory_CatPrism_cyl_step
import Theorems.hex_dc.hex_01.Thm_GlobalTheory_CompanionTheory_CatPrism_up_bot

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
theorem solution (m₁ : CH.Mor F F' σ) (α : m₁.G ⟶ m₂.G)
    (hτ : ∀ (T : C') (x : F.obj (m₁.G.obj T)), m₂.τ T ((F.map (α.app T)).hom x) = m₁.τ T x)
    (s : ComposableArrows C' n) (f : CH.Cn F n) :
    val m₂ α s f (monotone_const : Monotone fun _ : Fin (n + 1) => (0 : Fin 2)) monotone_id = m₁.pullC n f s := by
  refine Eq.trans (congrArg (m₂.τ _) (cochain_congr f (chain_bot α s) _ (α.app _) ?_)) (hτ _ _)
  refine Eq.trans ?_ (congrArg (· ≫ α.app _) (eqToHom_refl _ rfl)).symm
  refine Eq.trans ?_ (Category.id_comp _).symm
  change (cyl α).map (up s 0 (Fin.last n)) = _
  rw [up_bot, cyl_step α]
  rfl
