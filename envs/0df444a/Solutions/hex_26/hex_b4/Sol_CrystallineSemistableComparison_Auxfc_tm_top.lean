-- Prove2me | solution 1 for CrystallineSemistableComparison.Auxfc.tm_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T08:09:43.741839+00:00
-- url     : https://prove2.me/submissions/e788cb23-eab2-4268-97ea-1e5fe1e22e61

import Mathlib
import Definitions.hex_74.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_CechAugRow
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_92.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PiHBijective
import Definitions.hex_52.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CochainExt
import Definitions.hex_ed.hex_51.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ElementsBijectiveOfBijectiveAppStatement
import Definitions.hex_29.hex_60.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InitialObjectAugmentedResolutionStatement
import Definitions.hex_85.hex_8c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_FaceMapCompSuccAboveCastSucc
import Theorems.hex_a7.hex_02.Thm_CrystallineSemistableComparison_Auxfc_cylinder_map_upper_heq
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
theorem _root_.solution (m' : Mor F F' σ) {G : C' ⥤ C} (η : G ⟶ m'.G) {n : ℕ} (s : ComposableArrows C' n) (f : Cn F n) :
    tm m' η s f id (fun _ => 1) = m'.pullC n f s := by
  unfold tm
  rw [dif_pos ⟨monotone_id, monotone_const⟩]
  have e : ch s monotone_id (monotone_const (β := Fin 2) (c := 1)) ⋙ Th η = s ⋙ m'.G := by
    refine CategoryTheory.Functor.ext (fun _ => rfl) (fun i j φ => ?_)
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    exact eq_of_heq ((cylinder_map_upper_heq η _ _ rfl rfl).trans (heq_of_eq (congrArg (fun ψ => m'.G.map (s.map ψ)) (Subsingleton.elim _ _))))
  show _ = m'.τ _ (f (s ⋙ m'.G))
  rw [show f (s ⋙ m'.G) = (F.map (𝟙 _)).hom (f (s ⋙ m'.G)) by simp]
  congr 1
  apply app_congr f e
  refine (cylinder_map_upper_heq η _ _ rfl rfl).trans (heq_of_eq ?_)
  rw [map_self, CategoryTheory.Functor.map_id]; rfl
end CrystallineSemistableComparison.Auxfc
