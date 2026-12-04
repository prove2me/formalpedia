-- Prove2me | solution 1 for CrystallineSemistableComparison.B.zar_main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T13:06:13.421284+00:00
-- url     : https://prove2.me/submissions/c53512e1-cb60-48e8-95c8-a28594b277a4

import Mathlib
import Definitions.hex_8d.hex_1e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_XSmulSucc
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_72.hex_19.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_FCechLoc
import Definitions.hex_5e.hex_b8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_FibInit
import Definitions.hex_93.hex_0a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_FRiCalc
import Definitions.hex_9e.hex_46.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_ZariskiCocycleRefinement
import Theorems.hex_37.hex_5b.Thm_CrystallineSemistableComparison_B_zar_d_aug
import Theorems.hex_63.hex_0f.Thm_CrystallineSemistableComparison_B_zariski_cocycle_refinement
import Theorems.hex_11.hex_9f.Thm_CrystallineSemistableComparison_Auxfb_hom_ext
import Theorems.hex_1d.hex_f9.Thm_CrystallineSemistableComparison_Auxff_assoc
import Theorems.hex_da.hex_fc.Thm_CrystallineSemistableComparison_B_ClD_e2
import Theorems.hex_f2.hex_d1.Thm_CrystallineSemistableComparison_B_P_fib
import Theorems.hex_41.hex_ee.Thm_CrystallineSemistableComparison_P_res_transfer


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Polynomial CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.B
universe w w' v u v' u' v'' u''
open CrystallineSemistableComparison CrystallineSemistableComparison.B
namespace CrystallineSemistableComparison.B
theorem _root_.solution {R : Type} [CommRing R] {C : Type u} [Category.{v} C] (F : C ⥤ ModuleCat.{w} R)
    (Q : C → Prop) (hZ : ZarCov F Q) (n : ℕ) : RI 1 n F (ObjectProperty.ι (Q : ObjectProperty C)) := by
  classical
  obtain ⟨hQm, hcov⟩ := hZ
  let ιQ := ObjectProperty.ι (Q : ObjectProperty C)
  have key : ∀ T : C, (cx (StructuredArrow.proj T ιQ ⋙ ιQ ⋙ F)).ResUpTo 1
      (aug (StructuredArrow.proj T ιQ ⋙ ιQ ⋙ F) fun x => (F.map x.hom).hom) := by
    intro T
    obtain ⟨m, V, hV, hVQ, hloc⟩ := hcov T
    let FK : StructuredArrow T ιQ ⥤ ModuleCat.{w} R := StructuredArrow.proj T ιQ ⋙ ιQ ⋙ F
    let P' : ObjectProperty (StructuredArrow T ιQ) := fun x => ∃ k, V k x.hom
    let incl := P'.ι
    have z2 : ∀ x : StructuredArrow T ιQ, (cx (StructuredArrow.proj x incl ⋙ incl ⋙ FK)).ResUpTo 1
        (aug (StructuredArrow.proj x incl ⋙ incl ⋙ FK) fun y => (FK.map y.hom).hom) := by
      intro x
      obtain ⟨Lc, lam, h1, h2, ⟨hL⟩⟩ := hloc x.right.obj x.hom
      have hQS : ∀ S : {S : Finset (Fin m) // S.Nonempty}, Q (Lc S.1) := fun S =>
        hVQ S.2.choose _ (h1 S.1 _ S.2.choose_spec)
      let obj : {S : Finset (Fin m) // S.Nonempty} → StructuredArrow x incl := fun S =>
        StructuredArrow.mk (Y := (⟨StructuredArrow.mk
            (Y := (⟨Lc S.1, hQS S⟩ : ObjectProperty.FullSubcategory (Q : ObjectProperty C))) (x.hom ≫ lam S.1),
            ⟨S.2.choose, h1 S.1 _ S.2.choose_spec⟩⟩ : P'.FullSubcategory))
          (StructuredArrow.homMk (ObjectProperty.homMk (lam S.1)) rfl)
      refine CrystallineSemistableComparison.B.zariski_cocycle_refinement F (StructuredArrow.proj x incl ⋙ incl ⋙ StructuredArrow.proj T ιQ ⋙ ιQ) x.hom
        (fun e => e.hom.right.hom) (fun {e e'} f => ?_) V hV (fun e => ?_) Lc lam h1 h2 hL
        (fun e e' χ h => ?_) obj (fun S => rfl) (fun S => ?_)
      · exact congrArg (fun g => g.right.hom) (StructuredArrow.w f)
      · obtain ⟨k, hk⟩ := e.right.property
        have w1 : x.hom ≫ e.hom.right.hom = e.right.obj.hom := StructuredArrow.w e.hom
        exact ⟨k, by rw [w1]; exact hk⟩
      · have w1 : x.hom ≫ e.hom.right.hom = e.right.obj.hom := StructuredArrow.w e.hom
        have w2 : x.hom ≫ e'.hom.right.hom = e'.right.obj.hom := StructuredArrow.w e'.hom
        have w' : e.right.obj.hom ≫ ιQ.map (ObjectProperty.homMk χ) = e'.right.obj.hom := by
          rw [← w1, ← w2, Category.assoc]
          exact congrArg (fun g => x.hom ≫ g) h
        refine ⟨StructuredArrow.homMk (ObjectProperty.homMk (StructuredArrow.homMk (ObjectProperty.homMk χ) w')) ?_, rfl⟩
        exact StructuredArrow.hom_ext _ _ (ObjectProperty.hom_ext _ h)
      · simp only [eqToHom_refl, Category.comp_id]
        rfl
    have hup : ∀ j, UpTo (1 : R) ((Mor.restrict FK incl).hom.mapH j) := fun j => by
      have := CrystallineSemistableComparison.B.P.fib (Mor.restrict FK incl) 1 (fun x => z2 x) j j le_rfl
      rwa [one_pow] at this
    obtain ⟨Lc, lam, h1, h2, ⟨hL⟩⟩ := hloc T (𝟙 T)
    have hQS : ∀ S : {S : Finset (Fin m) // S.Nonempty}, Q (Lc S.1) := fun S =>
      hVQ S.2.choose _ (h1 S.1 _ S.2.choose_spec)
    have h1' : ∀ S, ∀ k ∈ S, V k (lam S) := fun S k hk => by simpa using h1 S k hk
    let obj : {S : Finset (Fin m) // S.Nonempty} → P'.FullSubcategory := fun S =>
      ⟨StructuredArrow.mk (Y := (⟨Lc S.1, hQS S⟩ : ObjectProperty.FullSubcategory (Q : ObjectProperty C))) (lam S.1),
        ⟨S.2.choose, h1' S.1 _ S.2.choose_spec⟩⟩
    have hK' := CrystallineSemistableComparison.B.zariski_cocycle_refinement F (incl ⋙ StructuredArrow.proj T ιQ ⋙ ιQ) (𝟙 T) (fun e => e.obj.hom)
      (fun {e e'} f => StructuredArrow.w f.hom) V hV
      (fun e => by
        obtain ⟨k, hk⟩ := e.property
        exact ⟨k, by rw [Category.id_comp]; exact hk⟩) Lc lam h1 h2 hL
      (fun e e' χ h => ⟨ObjectProperty.homMk (StructuredArrow.homMk (ObjectProperty.homMk χ) h), rfl⟩)
      obj (fun S => rfl) (fun S => by simp only [eqToHom_refl, Category.comp_id]; rfl)
    have e2 : (Mor.restrict FK incl).hom.f 0 ∘ₗ aug FK (fun x => (F.map x.hom).hom) =
        aug ((incl ⋙ StructuredArrow.proj T ιQ ⋙ ιQ) ⋙ F) fun e => (F.map e.obj.hom).hom := by
      apply LinearMap.ext
      intro a
      funext s
      rfl
    have := (CrystallineSemistableComparison.P.res_transfer (Mor.restrict FK incl).hom (aug FK fun x => (F.map x.hom).hom) 1 1 hup).2
      (zar_d_aug FK _ (fun {x y} f a => by
        change (F.map (ιQ.map f.right)).hom ((F.map x.hom).hom a) = (F.map y.hom).hom a
        rw [← StructuredArrow.w f, F.map_comp]
        rfl)) (by rw [e2]; exact hK')
    rwa [mul_one] at this
  intro j hj
  have := CrystallineSemistableComparison.B.P.fib (Mor.restrict F ιQ) 1 (fun T => key T) j j le_rfl
  rwa [one_pow] at this
end CrystallineSemistableComparison.B
