-- Prove2me | solution 1 for CrystallineSemistableComparison.P.adj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T09:48:37.506025+00:00
-- url     : https://prove2.me/submissions/f599bf66-954d-41a3-a257-5f72c8602840

import Mathlib
import Definitions.hex_74.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_CechAugRow
import Definitions.hex_0c.hex_49.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_MapHComp
import Definitions.hex_92.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PiHBijective
import Definitions.hex_52.hex_54.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CochainExt
import Definitions.hex_ed.hex_51.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ElementsBijectiveOfBijectiveAppStatement
import Definitions.hex_29.hex_60.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InitialObjectAugmentedResolutionStatement
import Definitions.hex_85.hex_8c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_FaceMapCompSuccAboveCastSucc
import Theorems.hex_85.hex_3b.Thm_CrystallineSemistableComparison_P_pull_comp
import Theorems.hex_be.hex_51.Thm_CrystallineSemistableComparison_P_prism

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
namespace CrystallineSemistableComparison.P
theorem _root_.solution : ∀ {R : Type} [CommRing R] {C : Type u} [Category.{v} C] {C' : Type u'} [Category.{v'} C'] (F : C ⥤ ModuleCat.{w} R) (L : C' ⥤ C) (U : C ⥤ C') (a : L ⊣ U) (n : ℕ), Function.Bijective ((Mor.restrict F L).pull n) := by
  intro R _ C _ C' _ F L U a n
  let m : Mor (L ⋙ F) F (RingHom.id R) := ⟨U, fun T => (F.map (a.counit.app T)).hom, fun {T T'} φ x => by
    change (F.map (L.map (U.map φ)) ≫ F.map (a.counit.app T')).hom x = (F.map (a.counit.app T) ≫ F.map φ).hom x
    rw [← F.map_comp, ← F.map_comp]
    exact congrArg (fun f => (F.map f).hom x) (a.counit_naturality φ)⟩
  have h1 : ∀ x, m.pull n ((Mor.restrict F L).pull n x) = x := fun x => by
    rw [← (CrystallineSemistableComparison.P.pull_comp (σ'' := RingHom.id R) (Mor.restrict F L) m n x).1,
      CrystallineSemistableComparison.P.prism ((Mor.restrict F L).comp m) (Mor.id F) a.counit (fun _ _ => rfl) n x]
    exact (CrystallineSemistableComparison.P.pull_comp (σ'' := RingHom.id R) (Mor.restrict F L) m n x).2
  have h2 : ∀ x, (Mor.restrict F L).pull n (m.pull n x) = x := fun x => by
    rw [← (CrystallineSemistableComparison.P.pull_comp (σ'' := RingHom.id R) m (Mor.restrict F L) n x).1,
      ← CrystallineSemistableComparison.P.prism (Mor.id (L ⋙ F)) (m.comp (Mor.restrict F L)) a.unit (fun T x => by
        change (F.map (L.map (a.unit.app T)) ≫ F.map (a.counit.app (L.obj T))).hom x = x
        rw [← F.map_comp]
        exact (congrArg (fun f => (F.map f).hom x) (a.left_triangle_components T)).trans
          (congrArg (fun f => ModuleCat.Hom.hom f x) (F.map_id _))) n x]
    exact (CrystallineSemistableComparison.P.pull_comp (σ'' := RingHom.id R) m (Mor.restrict F L) n x).2
  exact ⟨Function.LeftInverse.injective h1, Function.RightInverse.surjective h2⟩
end CrystallineSemistableComparison.P
