-- Prove2me | solution 1 for CrystallineSemistableComparison.Auxfc.tm_bot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T08:21:39.233713+00:00
-- url     : https://prove2.me/submissions/9cfa9526-49f0-4a33-8fdc-2756356a90b8

import Mathlib
import Definitions.hex_74.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_CechAugRow
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_92.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PiHBijective
import Definitions.hex_52.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CochainExt
import Definitions.hex_ed.hex_51.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ElementsBijectiveOfBijectiveAppStatement
import Definitions.hex_29.hex_60.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InitialObjectAugmentedResolutionStatement
import Definitions.hex_85.hex_8c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_FaceMapCompSuccAboveCastSucc
import Theorems.hex_91.hex_ba.Thm_CrystallineSemistableComparison_Auxfc_cylinder_map_lower_heq
import Theorems.hex_6e.hex_93.Thm_CrystallineSemistableComparison_Auxfc_cylinder_map_across_heq
import Theorems.hex_d2.hex_7b.Thm_CrystallineSemistableComparison_Auxfc_app_congr
import Theorems.hex_36.hex_1f.Thm_CrystallineSemistableComparison_Auxfc_map_self

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Opposite CrystallineSemistableComparison CrystallineSemistableComparison.CH
open GlobalTheory.CatH (face toLast)
universe w w' w'' t t' v u v' u' v'' u''
open CrystallineSemistableComparison CrystallineSemistableComparison.Auxfc
variable {R R' : Type} [CommRing R] [CommRing R'] {σ : R →+* R'} {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C']
  {F : C ⥤ ModuleCat.{w} R} {F' : C' ⥤ ModuleCat.{w'} R'}
namespace CrystallineSemistableComparison.Auxfc
theorem _root_.solution (m m' : Mor F F' σ) (η : m.G ⟶ m'.G) (hτ : ∀ T x, m'.τ T ((F.map (η.app T)).hom x) = m.τ T x)
    {n : ℕ} (s : ComposableArrows C' n) (f : Cn F n) :
    tm m' η s f id (fun _ => 0) = m.pullC n f s := by
  unfold tm
  rw [dif_pos ⟨monotone_id, monotone_const⟩]
  have e : ch s monotone_id (monotone_const (β := Fin 2) (c := 0)) ⋙ Th η = s ⋙ m.G := by
    refine CategoryTheory.Functor.ext (fun _ => rfl) (fun i j φ => ?_)
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    exact eq_of_heq ((cylinder_map_lower_heq η _ _ rfl rfl).trans (heq_of_eq (congrArg (fun ψ => m.G.map (s.map ψ)) (Subsingleton.elim _ _))))
  change m'.τ _ ((F.map _).hom (f (ch s monotone_id (monotone_const (β := Fin 2) (c := 0)) ⋙ Th η))) = m.τ _ (f (s ⋙ m.G))
  rw [← hτ]
  congr 1
  apply app_congr f e
  refine (cylinder_map_across_heq η _ _ rfl rfl).trans (heq_of_eq ?_)
  rw [map_self, CategoryTheory.Functor.map_id, Category.id_comp]
end CrystallineSemistableComparison.Auxfc
