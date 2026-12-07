-- Prove2me | Definitions.hex_28.hex_ad.Def_WeilConjectures_Etale_HenselizationPairLimit
-- name    : WeilConjectures_Etale_HenselizationPairLimit
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T05:11:35.46631+00:00
-- url     : https://prove2.me/theorems/28adbe4c-7bfa-5717-bf5b-2900d22043ca
-- title:
--   The henselization of a pair as a limit of affine étale neighbourhoods
-- statement:
--   For a ring map $f:A\to C$ (universe $u$), the algebraic henselization is a colimit of étale $A$-algebras over a small filtered index category (`algebraicHenselizationIndex`, `algebraicHenselizationDiagram`), each with a map to $C$ compatible with $f$. For an ideal $I$ and $f=A\to A/I$:
--   - `PairNbhd I`, `PairIndex I`, `pairAlg I`, `pairRing I`: the filtered system of étale $A$-algebras defining the henselization $A^h$, as algebras and as rings, with its colimit cocone (`pairRingCocone`, `isColimitPairRingCocone`).
--   - `pairStructure`, `pairSystem I`: the corresponding cofiltered system of affine étale $\operatorname{Spec}A$-schemes (affine, quasi-compact, quasi-separated, with affine transition maps: instances).
--   - `pairCone I`, `isLimitPairCone I`: $\operatorname{Spec}A^h$ is the limit of this system; `pairToBase I` its map to $\operatorname{Spec}A$.
-- source:
--   Stacks Project, chapter More on Algebra (chapter PDF compiled 2026-07-14), Lemma 12.1 (tag 0A02): henselization of a pair as a filtered colimit of étale algebras, p. 34. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_25.hex_8c.Def_WeilConjectures_Etale_HenselizationPair
import Definitions.hex_46.hex_85.Def_WeilConjectures_Etale_ProLimitCompare

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The henselization of a pair as a limit of affine étale neighbourhoods -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

namespace WeilConjectures.Etale

open private SmallIndex algebraDiagram algebraTargetCocone henselizationPresentation from Definitions.hex_23.hex_a2.Def_FiniteFields_Etale_AlgebraicHenselization

universe u

variable {A C : Type u} [CommRing A] [CommRing C]

/-- The small filtered index category of the algebraic henselization. -/
abbrev algebraicHenselizationIndex (f : A →+* C) : Type u := SmallIndex f

/-- The index category of the henselization is filtered. Registered as an instance. -/
instance instIsFilteredAlgebraicHenselizationIndex (f : A →+* C) : IsFiltered (algebraicHenselizationIndex f) :=
  inferInstanceAs (IsFiltered (SmallIndex f))

instance (priority := high) hasColimit_algebraicHenselizationDiagram (f : A →+* C) :
    HasColimit (algebraDiagram f) :=
  HasColimitsOfShape.has_colimit (self := HasColimitsOfSize.has_colimits_of_shape _) _

/-- The diagram of étale algebras whose colimit is the algebraic henselization. -/
abbrev algebraicHenselizationDiagram (f : A →+* C) :
    algebraicHenselizationIndex f ⥤ CommAlgCat.{u} A :=
  algebraDiagram f

theorem algebraicHenselizationDiagram_etale (f : A →+* C) (j : algebraicHenselizationIndex f) :
    Algebra.Etale A ((algebraicHenselizationDiagram f).obj j) :=
  (henselizationPresentation f).etale j

/-- The map from a stage of the henselization diagram to the target ring. -/
def algebraicHenselizationDiagramToTarget (f : A →+* C) (j : algebraicHenselizationIndex f) :
    (algebraicHenselizationDiagram f).obj j →+* C :=
  letI := f.toAlgebra
  ((algebraTargetCocone f).ι.app j).hom.toRingHom

theorem algebraicHenselizationDiagramToTarget_comp_algebraMap (f : A →+* C)
    (j : algebraicHenselizationIndex f) :
    (algebraicHenselizationDiagramToTarget f j).comp
      (algebraMap A ((algebraicHenselizationDiagram f).obj j)) = f := by
  letI := f.toAlgebra
  exact RingHom.ext fun a ↦ ((algebraTargetCocone f).ι.app j).hom.commutes a

theorem algebraicHenselizationCounit_comp_ι (f : A →+* C) (j : algebraicHenselizationIndex f) :
    (algebraicHenselizationCounit f).comp
      (colimit.ι (algebraicHenselizationDiagram f) j).hom.toRingHom =
      algebraicHenselizationDiagramToTarget f j := by
  letI := f.toAlgebra
  have h := colimit.ι_desc (algebraTargetCocone f) j
  exact RingHom.ext fun x ↦ congrArg (fun q ↦ (CommAlgCat.Hom.hom q) x) h

end WeilConjectures.Etale

namespace WeilConjectures.Etale.Henselization

open WeilConjectures.Etale

universe u

variable {A : Type u} [CommRing A] (I : Ideal A)

/-- The index category of the henselization of the pair `(A, I)`. -/
abbrev PairNbhd : Type u := algebraicHenselizationIndex (henselizationQuotientMap I)

/-- The opposite of the index category of the henselization of a pair. -/
abbrev PairIndex : Type u := (PairNbhd I)ᵒᵖ

/-- The étale `A`-algebras whose colimit is the henselization of the pair. -/
abbrev pairAlg : PairNbhd I ⥤ CommAlgCat.{u} A :=
  algebraicHenselizationDiagram (henselizationQuotientMap I)

/-- Each stage of the henselization of a pair is étale over `A`. Registered as an instance. -/
instance instEtaleCarrierObjPairNbhdCommAlgCatPairAlg (j : PairNbhd I) : Algebra.Etale A ((pairAlg I).obj j) :=
  algebraicHenselizationDiagram_etale _ j

/-- The rings underlying the stages of the henselization of a pair. -/
abbrev pairRing : PairNbhd I ⥤ CommRingCat.{u} :=
  pairAlg I ⋙ forget₂ (CommAlgCat.{u} A) CommRingCat.{u}

/-- Comparison of two forgetful functors from `A`-algebras to rings. -/
private def commAlgRingForgetIso' :
    (commAlgCatEquivUnder (CommRingCat.of A)).functor ⋙ Under.forget (CommRingCat.of A) ≅
      forget₂ (CommAlgCat.{u} A) CommRingCat.{u} :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ rfl)

instance (priority := high) preservesColimitsOfShape_forget₂_pairNbhd :
    PreservesColimitsOfShape (PairNbhd I) (forget₂ (CommAlgCat.{u} A) CommRingCat.{u}) := by
  have : IsConnected (PairNbhd I) := IsFiltered.isConnected _
  have : PreservesColimitsOfShape (PairNbhd I) (Under.forget (CommRingCat.of A)) :=
    Under.preservesColimitsOfShape_forget_of_isConnected
  have : PreservesColimitsOfShape (PairNbhd I) (commAlgCatEquivUnder (CommRingCat.of A)).functor :=
    inferInstance
  exact preservesColimitsOfShape_of_natIso commAlgRingForgetIso'

/-- The colimit cocone of rings of the henselization of a pair. -/
abbrev pairRingCocone : Cocone (pairRing I) :=
  (forget₂ (CommAlgCat.{u} A) CommRingCat.{u}).mapCocone (colimit.cocone (pairAlg I))

/-- The henselization of a pair is the colimit of its stages as rings. -/
def isColimitPairRingCocone : IsColimit (pairRingCocone I) :=
  have : PreservesColimit (pairAlg I) (forget₂ (CommAlgCat.{u} A) CommRingCat.{u}) :=
    (preservesColimitsOfShape_forget₂_pairNbhd I).preservesColimit
  isColimitOfPreserves _ (colimit.isColimit _)

/-- The structure morphism `Spec B → Spec A` of a stage of the henselization. -/
abbrev pairStructure (j : PairNbhd I) :
    Spec ((pairRing I).obj j) ⟶ Spec (CommRingCat.of A) :=
  Spec.map (CommRingCat.ofHom (algebraMap A ((pairAlg I).obj j)))

/-- The structure morphism of a stage is étale. Registered as an instance. -/
instance instEtalePairStructure (j : PairNbhd I) : AlgebraicGeometry.Etale (pairStructure I j) :=
  HasRingHomProperty.Spec_iff.mpr (RingHom.etale_algebraMap.mpr inferInstance)

lemma pairRing_map_comp_algebraMap {j k : PairNbhd I} (a : j ⟶ k) :
    CommRingCat.ofHom (algebraMap A ((pairAlg I).obj j)) ≫ (pairRing I).map a =
      CommRingCat.ofHom (algebraMap A ((pairAlg I).obj k)) := by
  ext x
  exact ((pairAlg I).map a).hom.commutes x

/-- The cofiltered system of affine étale `Spec A`-schemes of the henselization of a pair. -/
def pairSystem : PairIndex I ⥤ (Spec (CommRingCat.of A)).Etale where
  obj j := Scheme.Etale.mk (pairStructure I j.unop)
  map {j k} a := MorphismProperty.Over.homMk (Spec.map ((pairRing I).map a.unop)) (by
    change Spec.map ((pairRing I).map a.unop) ≫ pairStructure I k.unop = pairStructure I j.unop
    rw [← Spec.map_comp, pairRing_map_comp_algebraMap]) trivial
  map_id j := by
    apply MorphismProperty.Over.Hom.ext
    change Spec.map ((pairRing I).map (𝟙 j.unop)) = 𝟙 _
    rw [CategoryTheory.Functor.map_id, Spec.map_id]
  map_comp {j k l} a b := by
    apply MorphismProperty.Over.Hom.ext
    change Spec.map ((pairRing I).map (b.unop ≫ a.unop)) =
      Spec.map ((pairRing I).map a.unop) ≫ Spec.map ((pairRing I).map b.unop)
    rw [CategoryTheory.Functor.map_comp, Spec.map_comp]

/-- Each stage is affine. Registered as an instance. -/
instance instIsAffineLeftSchemeDiscretePUnitObjPairIndexEtaleSpecOfPairSystem (j : PairIndex I) : IsAffine ((pairSystem I).obj j).left :=
  inferInstanceAs (IsAffine (Spec ((pairRing I).obj j.unop)))

/-- Transition maps are affine. Registered as an instance. -/
instance instIsAffineHomLeftSchemeDiscretePUnitMapPairIndexEtaleSpecOfPairSystem {j k : PairIndex I} (a : j ⟶ k) : IsAffineHom ((pairSystem I).map a).left :=
  isAffineHom_of_isAffine _

/-- Each stage is quasi-compact. Registered as an instance. -/
instance instCompactSpaceCarrierCarrierCommRingCatLeftSchemeDiscretePUnitObjPairIndexEtaleSpecOfPairSystem (j : PairIndex I) : CompactSpace ((pairSystem I).obj j).left :=
  inferInstanceAs (CompactSpace (Spec ((pairRing I).obj j.unop)))

/-- Each stage is quasi-separated. Registered as an instance. -/
instance instQuasiSeparatedSpaceCarrierCarrierCommRingCatLeftSchemeDiscretePUnitObjPairIndexEtaleSpecOfPairSystem (j : PairIndex I) : QuasiSeparatedSpace ((pairSystem I).obj j).left :=
  inferInstanceAs (QuasiSeparatedSpace (Spec ((pairRing I).obj j.unop)))

/-- The system of stages as spectra of the stage rings. -/
def pairEdIso : ProLim.Ed (pairSystem I) ≅ (pairRing I).op ⋙ Scheme.Spec :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _)
    (fun _ ↦ (Category.comp_id _).trans (Category.id_comp _).symm)

/-- The cone exhibiting `Spec A^h` over the system of stages. -/
def pairCone : Cone (ProLim.Ed (pairSystem I)) :=
  (Cone.postcompose (pairEdIso I).inv).obj (Scheme.Spec.mapCone (pairRingCocone I).op)

lemma pairCone_π_app (j : PairIndex I) :
    (pairCone I).π.app j = Spec.map ((pairRingCocone I).ι.app j.unop) := by
  exact Category.comp_id _

/-- `Spec A^h` is the limit of the system of stages. -/
def isLimitPairCone : IsLimit (pairCone I) :=
  (IsLimit.postcomposeInvEquiv (pairEdIso I) _).symm
    (isLimitOfPreserves Scheme.Spec (isColimitPairRingCocone I).op)

/-- The structure morphism `Spec A^h → Spec A`. -/
abbrev pairToBase : (pairCone I).pt ⟶ Spec (CommRingCat.of A) :=
  Spec.map (CommRingCat.ofHom (algebraMap A (pairHenselization I)))

lemma pairCone_π_comp (j : PairIndex I) :
    (pairCone I).π.app j ≫ ((pairSystem I).obj j).hom = pairToBase I := by
  rw [pairCone_π_app]
  change Spec.map _ ≫ pairStructure I j.unop = _
  rw [← Spec.map_comp]
  congr 1
  ext x
  exact (colimit.ι (pairAlg I) j.unop).hom.commutes x

end WeilConjectures.Etale.Henselization


