-- Prove2me | Definitions.hex_61.hex_31.Def_WeilConjectures_TraceFormula_AdditivityNaturalCommShift
-- name    : WeilConjectures_TraceFormula_AdditivityNaturalCommShift
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T14:46:57.465514+00:00
-- url     : https://prove2.me/theorems/613103bb-f264-5304-a841-1af703658571
-- title:
--   Compatibility with shifts of natural transformations between functors on complexes and homotopy categories
-- statement:
--   - A natural transformation between functors commuting with the shift commutes with the shift as soon as its whiskering by a faithful shift-compatible functor does; likewise for transformations of functors out of the homotopy category $K(\mathcal C)$, tested after precomposition with the quotient functor.
--   - For additive functors $F:\mathcal C\to\mathcal D$, $P:\mathcal C\to\mathcal C'$, $F':\mathcal C'\to\mathcal D$ and $\gamma:F\Rightarrow P\circ F'$: the induced transformations on cochain complexes indexed by $\mathbb Z$ (`gammaCx`), on homotopy categories (`gammaH`, through `gammaHAux`) and on bounded-below homotopy categories (`gammaP`, through `gammaPAux` and the identifications `mapHCPιIso`), all compatible with shifts (instances).
-- source:
--   Auxiliary material of this formalization (homological algebra), with no single counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Homology.DerivedCategory.Plus
import Mathlib.Algebra.Homology.HomotopyCategory.Plus

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Compatibility with shifts of natural transformations between functors on complexes and homotopy categories -/

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace WeilConjectures.TraceFormula.Additivity

section Transfer

variable {A B B' : Type*} [Category* A] [Category* B] [Category* B'] [HasShift A ℤ]
  [HasShift B ℤ] [HasShift B' ℤ] {G₁ G₂ : A ⥤ B} [G₁.CommShift ℤ] [G₂.CommShift ℤ]

lemma natTransCommShift_of_whiskerRight (ι : B ⥤ B') [ι.CommShift ℤ] [ι.Faithful] (τ : G₁ ⟶ G₂)
    [NatTrans.CommShift (Functor.whiskerRight τ ι) ℤ] : NatTrans.CommShift τ ℤ := ⟨fun a ↦ by
  ext X
  apply ι.map_injective
  have h := NatTrans.shift_app_comm (Functor.whiskerRight τ ι) a X
  simp only [Functor.commShiftIso_comp_hom_app, Functor.whiskerRight_app, Category.assoc] at h
  have h' := (ι.commShiftIso a).hom.naturality (τ.app X)
  simp only [Functor.comp_map] at h'
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.map_comp]
  rw [← cancel_mono ((ι.commShiftIso a).hom.app (G₂.obj X)), Category.assoc, Category.assoc,
    h', h]⟩

variable {C : Type*} [Category* C] [Preadditive C]

lemma natTransCommShift_of_whiskerLeft_quotient {E : Type*} [Category* E] [HasShift E ℤ]
    {G₁ G₂ : HomotopyCategory C (ComplexShape.up ℤ) ⥤ E} [G₁.CommShift ℤ] [G₂.CommShift ℤ]
    (τ : G₁ ⟶ G₂)
    [NatTrans.CommShift (Functor.whiskerLeft (HomotopyCategory.quotient C _) τ) ℤ] :
    NatTrans.CommShift τ ℤ := ⟨fun a ↦ by
  ext ⟨K⟩
  have h := NatTrans.shift_app_comm (Functor.whiskerLeft (HomotopyCategory.quotient C _) τ) a K
  simp only [Functor.commShiftIso_comp_hom_app, Functor.whiskerLeft_app, Category.assoc] at h
  have h' := τ.naturality (((HomotopyCategory.quotient C _).commShiftIso a).hom.app K)
  change (G₁.commShiftIso a).hom.app ((HomotopyCategory.quotient C _).obj K) ≫
      (τ.app ((HomotopyCategory.quotient C _).obj K))⟦a⟧' =
    τ.app (((HomotopyCategory.quotient C _).obj K)⟦a⟧) ≫
      (G₂.commShiftIso a).hom.app ((HomotopyCategory.quotient C _).obj K)
  rw [← cancel_epi (G₁.map (((HomotopyCategory.quotient C _).commShiftIso a).hom.app K)), h]
  erw [reassoc_of% h']⟩

end Transfer

section Gamma

variable {C C' D : Type*} [Category* C] [Category* C'] [Category* D] [Abelian C] [Abelian C']
  [Abelian D] (P : C ⥤ C') [P.Additive] {F : C ⥤ D} {F' : C' ⥤ D} [F.Additive] [F'.Additive]
  (γ : F ⟶ P ⋙ F')

/-- The transformation `F(K) ⟶ F'(P(K))` of functors on cochain complexes induced by `γ`. -/
@[simps]
def gammaCx : F.mapHomologicalComplex (ComplexShape.up ℤ) ⟶
    P.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ F'.mapHomologicalComplex (ComplexShape.up ℤ) where
  app K :=
    { f := fun i ↦ γ.app (K.X i)
      comm' := fun i j _ ↦ (γ.naturality (K.d i j)).symm }
  naturality K L φ := by
    ext i
    exact (γ.naturality (φ.f i))

/-- `gammaCx` commutes with shifts. -/
instance gammaCx_commShift : NatTrans.CommShift (gammaCx P γ) ℤ := ⟨fun a ↦ by
  ext K i
  simp only [Functor.commShiftIso_comp_hom_app, NatTrans.comp_app, Functor.whiskerRight_app,
    HomologicalComplex.comp_f, Functor.mapHomologicalComplex_map_f,
    Functor.mapHomologicalComplex_commShiftIso_hom_app_f, gammaCx_app_f,
    CochainComplex.shiftFunctor_map_f']
  erw [Category.id_comp, F'.map_id, Category.id_comp, Category.comp_id]
  rfl⟩

/-- `gammaCx` composed with the quotient to the homotopy category. -/
def gammaHAux : HomotopyCategory.quotient C (ComplexShape.up ℤ) ⋙
      F.mapHomotopyCategory (ComplexShape.up ℤ) ⟶
    HomotopyCategory.quotient C (ComplexShape.up ℤ) ⋙
      (P.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ F'.mapHomotopyCategory (ComplexShape.up ℤ)) :=
  (F.mapHomotopyCategoryFactors _).hom ≫
    Functor.whiskerRight (gammaCx P γ) (HomotopyCategory.quotient D _) ≫
    (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft _ (F'.mapHomotopyCategoryFactors _).inv ≫
    (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight (P.mapHomotopyCategoryFactors _).inv _ ≫
    (Functor.associator _ _ _).hom

/-- `gammaHAux` commutes with shifts. -/
instance gammaHAux_commShift : NatTrans.CommShift (gammaHAux P γ) ℤ := by
  unfold gammaHAux
  infer_instance

/-- The transformation induced by `γ` on homotopy categories. -/
def gammaH : F.mapHomotopyCategory (ComplexShape.up ℤ) ⟶
    P.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ F'.mapHomotopyCategory (ComplexShape.up ℤ) :=
  Quotient.natTransLift _ (gammaHAux P γ)

lemma whiskerLeft_gammaH :
    Functor.whiskerLeft (HomotopyCategory.quotient C _) (gammaH P γ) = gammaHAux P γ := by
  ext K
  exact Quotient.natTransLift_app _ _ _ (gammaHAux P γ) K

/-- `gammaH` commutes with shifts. -/
instance gammaH_commShift : NatTrans.CommShift (gammaH P γ) ℤ := by
  have : NatTrans.CommShift
      (Functor.whiskerLeft (HomotopyCategory.quotient C _) (gammaH P γ)) ℤ := by
    rw [whiskerLeft_gammaH]; infer_instance
  exact natTransCommShift_of_whiskerLeft_quotient _

/-- Compatibility of the functor induced on bounded-below homotopy categories with the inclusion. -/
abbrev mapHCPιIso (G : C ⥤ D) [G.Additive] :
    G.mapHomotopyCategoryPlus ⋙ HomotopyCategory.Plus.ι D ≅
      HomotopyCategory.Plus.ι C ⋙ G.mapHomotopyCategory (ComplexShape.up ℤ) :=
  (HomotopyCategory.plus D).liftCompιIso _ _

/-- `mapHCPιIso` commutes with shifts. -/
instance mapHCPιIso_commShift (G : C ⥤ D) [G.Additive] :
    NatTrans.CommShift (mapHCPιIso G).hom ℤ :=
  ObjectProperty.instCommShiftHomFunctorLiftCompιIso _ _ _

/-- `mapHCPιIso` commutes with shifts (functor out of `C'`). -/
instance mapHCPιIso_commShift' (G : C' ⥤ D) [G.Additive] :
    NatTrans.CommShift (mapHCPιIso G).hom ℤ :=
  ObjectProperty.instCommShiftHomFunctorLiftCompιIso _ _ _

/-- `mapHCPιIso` commutes with shifts (functor into `C'`). -/
instance mapHCPιIso_commShift'' (G : C ⥤ C') [G.Additive] :
    NatTrans.CommShift (mapHCPιIso G).hom ℤ :=
  ObjectProperty.instCommShiftHomFunctorLiftCompιIso _ _ _

/-- The transformation induced by `γ` on bounded-below homotopy categories, composed with the inclusion. -/
def gammaPAux : F.mapHomotopyCategoryPlus ⋙ HomotopyCategory.Plus.ι D ⟶
    (P.mapHomotopyCategoryPlus ⋙ F'.mapHomotopyCategoryPlus) ⋙ HomotopyCategory.Plus.ι D :=
  (mapHCPιIso F).hom ≫
    Functor.whiskerLeft (HomotopyCategory.Plus.ι C) (gammaH P γ) ≫
    (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight (mapHCPιIso P).inv _ ≫
    (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft _ (mapHCPιIso F').inv ≫
    (Functor.associator _ _ _).inv

/-- `gammaPAux` commutes with shifts. -/
instance gammaPAux_commShift : NatTrans.CommShift (gammaPAux P γ) ℤ := by
  unfold gammaPAux
  infer_instance

/-- The transformation induced by `γ` on bounded-below homotopy categories. -/
def gammaP : F.mapHomotopyCategoryPlus ⟶ P.mapHomotopyCategoryPlus ⋙ F'.mapHomotopyCategoryPlus :=
  ((HomotopyCategory.plus D).fullyFaithfulι.whiskeringRight _).preimage (gammaPAux P γ)

lemma whiskerRight_gammaP :
    Functor.whiskerRight (gammaP P γ) (HomotopyCategory.Plus.ι D) = gammaPAux P γ :=
  ((HomotopyCategory.plus D).fullyFaithfulι.whiskeringRight _).map_preimage _

/-- `gammaP` commutes with shifts. -/
instance gammaP_commShift : NatTrans.CommShift (gammaP P γ) ℤ := by
  have : NatTrans.CommShift (Functor.whiskerRight (gammaP P γ) (HomotopyCategory.Plus.ι D)) ℤ := by
    rw [whiskerRight_gammaP]; infer_instance
  exact natTransCommShift_of_whiskerRight (HomotopyCategory.Plus.ι D) _

end Gamma

end WeilConjectures.TraceFormula.Additivity


