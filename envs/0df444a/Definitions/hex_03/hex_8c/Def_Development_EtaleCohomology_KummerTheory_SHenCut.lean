-- Prove2me | Definitions.hex_03.hex_8c.Def_Development_EtaleCohomology_KummerTheory_SHenCut
-- name    : Development_EtaleCohomology_KummerTheory_SHenCut
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T19:17:14.872914+00:00
-- url     : https://prove2.me/theorems/038cd233-fd3c-4591-a65f-8656de7059cd
-- title:
--   SHen Cut
-- statement:
--   Definitions and structural lemmas for SHen Cut, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/SHenCut.lean

import Definitions.hex_ef.hex_35.Def_Development_EtaleCohomology_KummerTheory_InjSlice
import Mathlib.RingTheory.Etale.StandardEtale
import Mathlib.Algebra.Category.CommAlgCat.FiniteType
import Mathlib.CategoryTheory.Limits.MorphismProperty
import Mathlib.CategoryTheory.Functor.Flat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits GlobalTheory.EtC
namespace LateralTheory.KummerTheory.SHenCut
def Sat {J : Type} [SmallCategory J] (D : J ⥤ CommRingCat.{0}) (e : Cocone D) : Prop :=
  ∀ (j : J) (B : CommRingCat.{0}) (φ : D.obj j ⟶ B) (β : B ⟶ e.pt), φ.hom.Etale → φ ≫ β = e.ι.app j →
    ∃ (k : J) (f : j ⟶ k) (γ : B ⟶ D.obj k), φ ≫ γ = D.map f ∧ γ ≫ e.ι.app k = β
def UnitLift {C Ω : Type} [CommRing C] [CommRing Ω] (ε : C →+* Ω) : Prop := ∀ x, ε x ≠ 0 → IsUnit x
def RootLift {C Ω : Type} [CommRing C] [CommRing Ω] (ε : C →+* Ω) : Prop :=
  ∀ f : Polynomial C, f.Monic → ∀ ω : Ω, f.eval₂ ε ω = 0 → f.derivative.eval₂ ε ω ≠ 0 → ∃ a : C, f.IsRoot a ∧ ε a = ω
def SatUnit : Prop := ∀ {J : Type} [SmallCategory J] [IsFiltered J] (D : J ⥤ CommRingCat.{0}) (c : Cocone D) (hc : IsColimit c)
  (e : Cocone D), IsField e.pt → Sat D e → UnitLift (hc.desc e).hom
def SatRoot : Prop := ∀ {J : Type} [SmallCategory J] [IsFiltered J] (D : J ⥤ CommRingCat.{0}) (c : Cocone D) (hc : IsColimit c)
  (e : Cocone D), IsField e.pt → Sat D e → RootLift (hc.desc e).hom
def SHOfLift : Prop := ∀ (C Ω : Type) [CommRing C] [Field Ω] [IsAlgClosed Ω] (ε : C →+* Ω), UnitLift ε → RootLift ε → SH C
abbrev Et : MorphismProperty CommRingCat.{0} := RingHom.toMorphismProperty RingHom.Etale
instance : Et.IsStableUnderCobaseChange :=
  RingHom.isStableUnderCobaseChange_toMorphismProperty_iff.2 RingHom.Etale.isStableUnderBaseChange
instance : Et.RespectsIso := RingHom.toMorphismProperty_respectsIso_iff.1 RingHom.Etale.respectsIso
instance : Et.IsStableUnderComposition where
  comp_mem f g hf hg := RingHom.Etale.stableUnderComposition f.hom g.hom hf hg
instance : Et.ContainsIdentities where
  id_mem _ := RingHom.Etale.of_bijective Function.bijective_id
instance : Et.HasOfPrecompProperty Et where
  of_precomp {A B C} f g hf hfg := by
    have hf' : f.hom.Etale := hf
    have hfg' : (g.hom.comp f.hom).Etale := hfg
    algebraize [f.hom, g.hom, g.hom.comp f.hom]
    exact Algebra.Etale.of_restrictScalars A B C
abbrev Nb {R Ω : CommRingCat.{0}} (s : R ⟶ Ω) := CostructuredArrow (MorphismProperty.Under.forget Et ⊤ R) (Under.mk s)
instance {R Ω : CommRingCat.{0}} (s : R ⟶ Ω) : EssentiallySmall.{0} (Nb s) := by
  have : EssentiallySmall.{0} (MorphismProperty.Under Et ⊤ R) := essentiallySmall_of_le (fun _ _ f hf => by
    have hf' : f.hom.Etale := hf
    exact RingHom.FiniteType.of_finitePresentation (RingHom.Etale.iff_flat_and_formallyUnramified.1 hf').2.2) R
  infer_instance
instance {R Ω : CommRingCat.{0}} (s : R ⟶ Ω) : IsFiltered (Nb s) := by
  have : RepresentablyCoflat (MorphismProperty.Under.forget Et ⊤ R) := coflat_of_preservesFiniteColimits _
  infer_instance
def Nb.ring {R Ω : CommRingCat.{0}} (s : R ⟶ Ω) : Nb s ⥤ CommRingCat.{0} :=
  CostructuredArrow.proj _ _ ⋙ MorphismProperty.Under.forget Et ⊤ R ⋙ Under.forget R
end LateralTheory.KummerTheory.SHenCut
end


