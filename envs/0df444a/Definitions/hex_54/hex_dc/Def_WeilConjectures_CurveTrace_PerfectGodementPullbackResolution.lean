-- Prove2me | Definitions.hex_54.hex_dc.Def_WeilConjectures_CurveTrace_PerfectGodementPullbackResolution
-- name    : WeilConjectures_CurveTrace_PerfectGodementPullbackResolution
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T02:13:40.52543+00:00
-- url     : https://prove2.me/theorems/54dc7c6e-0deb-501a-8389-0f8a1bfe09fb
-- title:
--   The pulled-back Godement resolution computes cohomology
-- statement:
--   For an isomorphism of schemes $f:X\to Y$: `pulledNormalizedExtended f F`: $f^{*}$ of the Godement resolution of $F$, extended to $\mathbb Z$, with acyclic terms; the Godement comparison and the map of global sections complexes are quasi-isomorphisms (instances).
-- source:
--   SGA 4, tome 3 (M. Artin, A. Grothendieck, J.-L. Verdier, reedition), Exposé XVII, Définition 4.2.2, Proposition 4.2.3 and Remarque 4.2.6: Godement resolutions are functorial in the site when the families of points are, pp. 211-213 of the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_59.hex_ea.Def_WeilConjectures_CurveTrace_ExtendNaturality
import Definitions.hex_58.hex_72.Def_WeilConjectures_CurveTrace_PerfectGodementPullbackAcyclic
import Definitions.hex_1c.hex_65.Def_WeilConjectures_CurveTrace_PerfectGodementPullbackComplex

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The pulled-back Godement resolution computes cohomology -/

noncomputable section
open CategoryTheory CategoryTheory.Limits Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale HomologicalComplex

namespace WeilConjectures.CurveTrace.Godement

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {X Y : Scheme.{0}} (f : X ⟶ Y) [IsIso f]
  (F : SmallEtaleAbelianSheaf Y)

/-- The pulled-back Godement resolution extended to `ℤ`. -/
abbrev pulledNormalizedExtended :=
  (((smallEtalePullback f).mapHomologicalComplex (ComplexShape.up ℕ)).obj
    (Normalized.complex Y F)).extend ComplexShape.embeddingUpNat

theorem pulledNormalizedExtended_acyclic (q : ℤ) :
    IsExtAcyclic (integralSheaf X) ((pulledNormalizedExtended f F).X q) := by
  cases q with
  | ofNat q =>
    exact (pullback_extAcyclic f (Normalized.term_acyclic Y F q)).of_iso
      ((((smallEtalePullback f).mapHomologicalComplex (ComplexShape.up ℕ)).obj
        (Normalized.complex Y F)).extendXIso ComplexShape.embeddingUpNat (i := q) (by rfl)).symm
  | negSucc q =>
    exact IsExtAcyclic.of_isZero
      (CochainComplex.isZero_of_isStrictlyGE (pulledNormalizedExtended f F) 0 _ (by omega))

/-- Global sections of the extended Godement comparison are a quasi-isomorphism. Registered as an instance. -/
instance extendedBaseChange_sections_quasiIso :
    QuasiIso ((CompactSupportModel.sectionsFunctor.mapHomologicalComplex (ComplexShape.up ℤ)).map
      (extendMap (normalizedComplexBaseChange f F) ComplexShape.embeddingUpNat)) :=
  quasiIso_map_preadditiveCoyoneda (integralSheaf X)
    (extendMap (normalizedComplexBaseChange f F) ComplexShape.embeddingUpNat) 0
      (pulledNormalizedExtended_acyclic f F)
      (Normalized.extended_acyclic X ((smallEtalePullback f).obj F))

set_option maxHeartbeats 500000 in
/-- Global sections of the Godement comparison are a quasi-isomorphism. Registered as an instance. -/
instance normalizedBaseChange_sections_quasiIso :
    QuasiIso ((CompactSupportModel.sectionsFunctor.mapHomologicalComplex (ComplexShape.up ℕ)).map
      (normalizedComplexBaseChange f F)) := by
  let S := CompactSupportModel.sectionsFunctor (X := X)
  let a := normalizedComplexBaseChange f F
  let e := mapExtendIso S
    (((smallEtalePullback f).mapHomologicalComplex (ComplexShape.up ℕ)).obj (Normalized.complex Y F))
  let e' := mapExtendIso S (Normalized.complex X ((smallEtalePullback f).obj F))
  haveI : QuasiIso ((S.mapHomologicalComplex (ComplexShape.up ℤ)).map
      (extendMap a ComplexShape.embeddingUpNat)) := extendedBaseChange_sections_quasiIso f F
  haveI : QuasiIso e.inv := quasiIso_of_isIso e.inv
  haveI : QuasiIso e'.hom := quasiIso_of_isIso e'.hom
  haveI : QuasiIso ((S.mapHomologicalComplex (ComplexShape.up ℤ)).map
      (extendMap a ComplexShape.embeddingUpNat) ≫ e'.hom) := quasiIso_comp _ _
  have h : e.inv ≫ (S.mapHomologicalComplex (ComplexShape.up ℤ)).map
      (extendMap a ComplexShape.embeddingUpNat) ≫ e'.hom =
        extendMap ((S.mapHomologicalComplex (ComplexShape.up ℕ)).map a)
          ComplexShape.embeddingUpNat := by
    rw [mapExtendIso_naturality S a, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have hq : QuasiIso (e.inv ≫ (S.mapHomologicalComplex (ComplexShape.up ℤ)).map
      (extendMap a ComplexShape.embeddingUpNat) ≫ e'.hom) := quasiIso_comp _ _
  rw [h] at hq
  exact (quasiIso_extendMap_iff _ ComplexShape.embeddingUpNat).1 hq

set_option maxHeartbeats 500000 in
/-- The map of global sections of Godement complexes is a quasi-isomorphism. Registered as an instance. -/
instance natSectionsPullback_quasiIso : QuasiIso (natSectionsPullback f F) := by
  haveI : IsIso ((NatTrans.mapHomologicalComplex (sectionsPullback f)
      (ComplexShape.up ℕ)).app (Normalized.complex Y F)) :=
    ((NatIso.mapHomologicalComplex (asIso (sectionsPullback f))
      (ComplexShape.up ℕ)).app (Normalized.complex Y F)).isIso_hom
  haveI : QuasiIso ((CompactSupportModel.sectionsFunctor.mapHomologicalComplex (ComplexShape.up ℕ)).map
      (normalizedComplexBaseChange f F)) := normalizedBaseChange_sections_quasiIso f F
  haveI : QuasiIso ((NatTrans.mapHomologicalComplex (sectionsPullback f)
      (ComplexShape.up ℕ)).app (Normalized.complex Y F)) := quasiIso_of_isIso _
  haveI : QuasiIso (((Functor.mapHomologicalComplexCompIso
      (Iso.refl (smallEtalePullback f ⋙ CompactSupportModel.sectionsFunctor))
        (ComplexShape.up ℕ)).app (Normalized.complex Y F)).inv) := quasiIso_of_isIso _
  haveI : QuasiIso (((Functor.mapHomologicalComplexCompIso
      (Iso.refl (smallEtalePullback f ⋙ CompactSupportModel.sectionsFunctor))
        (ComplexShape.up ℕ)).app (Normalized.complex Y F)).inv ≫
      (CompactSupportModel.sectionsFunctor.mapHomologicalComplex (ComplexShape.up ℕ)).map
        (normalizedComplexBaseChange f F)) := quasiIso_comp _ _
  dsimp only [natSectionsPullback]
  exact quasiIso_comp _ _

end WeilConjectures.CurveTrace.Godement


