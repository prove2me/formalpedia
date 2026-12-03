-- Prove2me | solution 1 for CrystallineSemistableComparison.Auxfc.tm_face
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T08:01:30.471155+00:00
-- url     : https://prove2.me/submissions/0807fd3d-8aa3-44bd-9807-a56499673826

import Mathlib
import Definitions.hex_74.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_CechAugRow
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_92.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PiHBijective
import Definitions.hex_52.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CochainExt
import Definitions.hex_ed.hex_51.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ElementsBijectiveOfBijectiveAppStatement
import Definitions.hex_29.hex_60.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InitialObjectAugmentedResolutionStatement
import Definitions.hex_85.hex_8c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_FaceMapCompSuccAboveCastSucc
import Theorems.hex_c7.hex_61.Thm_CrystallineSemistableComparison_Auxfc_cylinder_map_upper
import Theorems.hex_24.hex_20.Thm_CrystallineSemistableComparison_Auxfc_Fmc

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
theorem _root_.solution (m' : Mor F F' σ) {G : C' ⥤ C} (η : G ⟶ m'.G) {n k : ℕ} (s : ComposableArrows C' (n+1)) (j : Fin (n+2))
    (f : Cn F k) (a : Fin (k+1) → Fin (n+1)) (b : Fin (k+1) → Fin 2) :
    (F'.map (toLast j s)).hom (tm m' η (face j s) f a b) = tm m' η s f (j.succAbove ∘ a) b := by
  unfold tm
  by_cases h : Monotone a ∧ Monotone b
  · have h' : Monotone (j.succAbove ∘ a) ∧ Monotone b := ⟨(Fin.strictMono_succAbove j).monotone.comp h.1, h.2⟩
    rw [dif_pos h, dif_pos h', ← m'.nat]
    erw [Fmc]
    rw [← cylinder_map_upper η _ (𝟙 _), ← Functor.map_comp]
    congr 5
    apply Prod.ext
    · change s.map _ ≫ s.map _ = _
      rw [← s.map_comp]; rfl
    · apply Subsingleton.elim
  · have h' : ¬ (Monotone (j.succAbove ∘ a) ∧ Monotone b) := fun h' =>
      h ⟨fun x y hxy => (Fin.strictMono_succAbove j).le_iff_le.1 (h'.1 hxy), h'.2⟩
    rw [dif_neg h, dif_neg h', map_zero]
end CrystallineSemistableComparison.Auxfc
