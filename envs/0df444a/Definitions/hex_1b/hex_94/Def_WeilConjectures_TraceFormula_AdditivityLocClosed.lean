-- Prove2me | Definitions.hex_1b.hex_94.Def_WeilConjectures_TraceFormula_AdditivityLocClosed
-- name    : WeilConjectures_TraceFormula_AdditivityLocClosed
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T19:41:45.911262+00:00
-- url     : https://prove2.me/theorems/1b94c942-5cb0-58f5-ac0d-befa3b77bc50
-- title:
--   Locally closed subschemes and extension by zero on derived categories
-- statement:
--   Here a `LocClosed X` is a closed immersion $i_Z:Z\to X$ together with a closed immersion $k:T\to Z$; $W=Z\setminus T$ is the open complement with inclusion $j:W\to Z$, so $W$ is locally closed in $X$, and `L.extZero` $=i_{Z*}\circ j_!$ is extension by zero from $W$ to $X$.
--   - `mapPlus F`: an exact functor $F$ between abelian categories induces a functor on bounded-below derived categories; `mapPlusιIso`, `mapPlusQIso` compare it with $F$ on complexes.
--   - `LocClosed X` (structure), `LocClosed.W`, `LocClosed.j`, `LocClosed.ofOpen` (the case $Z=X$).
--   - `LocClosed.extZero` $=i_{Z*}j_!$, additive and exact; `LocClosed.extPlus` its action on bounded-below derived categories.
--   - `LocClosed.Hc q K` $=H^q(X,\mathrm{extPlus}\,K)$, the cohomology with supports used for the additivity of traces.
--   - `isStrictlyGE_map`, `plus_mapDerivedCategory`: exact functors preserve bounded-below complexes.
--
--   **Formalization Note.** Pushforward along a closed immersion and $j_!$ are registered as preserving finite limits and colimits.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 70.8 (tag 095L), p. 116 (the excision sequence $0\to j_!j^{-1}F\to F\to i_*i^{-1}F\to 0$). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_7d.hex_88.Def_WeilConjectures_TraceFormula_ProjLeray

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Locally closed subschemes and extension by zero on derived categories -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.TraceFormula.Additivity

open WeilConjectures.Etale WeilConjectures.CurveTrace WeilConjectures.TraceFormula.Proj

set_option backward.isDefEq.respectTransparency.types false

section General

variable {C₁ C₂ : Type*} [Category* C₁] [Category* C₂] [Abelian C₁] [Abelian C₂]
  [HasDerivedCategory C₁] [HasDerivedCategory C₂]
  (F : C₁ ⥤ C₂) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

omit [HasDerivedCategory C₁] [HasDerivedCategory C₂] [PreservesFiniteLimits F]
  [PreservesFiniteColimits F] in
lemma isStrictlyGE_map (L : CochainComplex C₁ ℤ) (n : ℤ) [L.IsStrictlyGE n] :
    CochainComplex.IsStrictlyGE ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj L) n := by
  rw [CochainComplex.isStrictlyGE_iff]
  intro q hq
  exact F.map_isZero (L.isZero_of_isStrictlyGE n q hq)

lemma plus_mapDerivedCategory (K : DerivedCategory.Plus C₁) :
    DerivedCategory.TStructure.t.plus (F.mapDerivedCategory.obj K.obj) := by
  obtain ⟨n, hn⟩ := K.property
  obtain ⟨L, _, ⟨e⟩⟩ := DerivedCategory.exists_iso_Q_obj_of_isGE K.obj n
  have := isStrictlyGE_map F L n
  have : DerivedCategory.TStructure.t.IsGE
      (DerivedCategory.Q.obj ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj L)) n :=
    inferInstance
  exact ⟨n, DerivedCategory.TStructure.t.isGE_of_iso
    (X := DerivedCategory.Q.obj ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj L))
    ((F.mapDerivedCategory.mapIso e ≪≫ F.mapDerivedCategoryFactors.app L).symm) n⟩

/-- The functor on bounded-below derived categories induced by an exact functor. -/
def mapPlus : DerivedCategory.Plus C₁ ⥤ DerivedCategory.Plus C₂ :=
  DerivedCategory.TStructure.t.plus.lift (DerivedCategory.Plus.ι ⋙ F.mapDerivedCategory)
    (plus_mapDerivedCategory F)

/-- `mapPlus F` followed by the inclusion is `F` on the full derived category. -/
def mapPlusιIso : mapPlus F ⋙ DerivedCategory.Plus.ι ≅
    DerivedCategory.Plus.ι ⋙ F.mapDerivedCategory := Iso.refl _

variable {C₃ : Type*} [Category* C₃] [Abelian C₃] [HasDerivedCategory C₃]
  (G : C₂ ⥤ C₃) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]

/-- `mapPlus F` on the image of a complex `L` is the image of `F(L)`. -/
def mapPlusQIso (L : CochainComplex.Plus C₁) :
    (mapPlus F).obj (DerivedCategory.Plus.Q.obj L) ≅
      DerivedCategory.Plus.Q.obj (F.mapCochainComplexPlus.obj L) :=
  DerivedCategory.Plus.ι.preimageIso
    (F.mapDerivedCategory.mapIso (plusQIso L) ≪≫ F.mapDerivedCategoryFactors.app L.obj ≪≫
      (plusQIso (F.mapCochainComplexPlus.obj L)).symm)

variable {D : Type*} [Category* D] [Abelian D] [HasDerivedCategory D] [EnoughInjectives C₁]
  [EnoughInjectives C₂]

end General

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale
attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryAb

section Closed

variable {Z X : Scheme.{0}} (i : Z ⟶ X) [IsClosedImmersion i]

/-- Pushforward along a closed immersion preserves finite limits. Registered as an instance. -/
instance instPreservesFiniteLimitsSmallEtaleAbelianSheafSmallEtalePushforward : PreservesFiniteLimits (smallEtalePushforward i) :=
  have : (smallEtalePushforward i).IsRightAdjoint :=
    (smallEtalePullbackPushforwardAdjunction i).isRightAdjoint
  inferInstance

end Closed

/-- A locally closed subscheme `W = Z \ T` of `X`: a closed immersion `iZ : Z ⟶ X` and a closed immersion `k : T ⟶ Z`. -/
structure LocClosed (X : Scheme.{0}) where

  {Z : Scheme.{0}}

  iZ : Z ⟶ X
  [hiZ : IsClosedImmersion iZ]

  {T : Scheme.{0}}

  k : T ⟶ Z
  [hk : IsClosedImmersion k]

attribute [instance] LocClosed.hiZ LocClosed.hk

namespace LocClosed

variable {X : Scheme.{0}} (L : LocClosed X)

/-- The open complement `W = Z \ T`. -/
abbrev W : Scheme.{0} := (openCompl L.k).toScheme

/-- The open immersion `W ⟶ Z`. -/
abbrev j : L.W ⟶ L.Z := jCompl L.k

/-- The locally closed subscheme `X \ Z` for a closed immersion `Z ⟶ X`. -/
def ofOpen {Z : Scheme.{0}} (i : Z ⟶ X) [IsClosedImmersion i] : LocClosed X where
  iZ := 𝟙 X
  k := i

/-- Extension by zero `j_!` preserves finite limits. Registered as an instance. -/
instance instPreservesFiniteLimitsSmallEtaleAbelianSheafWZShriekJ : PreservesFiniteLimits (shriek L.j) :=
  shriek_preservesFiniteLimits L.j L.k (openCompl_cover L.k)

/-- Extension by zero `j_!` preserves finite colimits. Registered as an instance. -/
instance instPreservesFiniteColimitsSmallEtaleAbelianSheafWZShriekJ : PreservesFiniteColimits (shriek L.j) := inferInstance

/-- Extension by zero `iZ_* ∘ j_!` from `W` to `X`. -/
def extZero : SmallEtaleAbelianSheaf L.W ⥤ SmallEtaleAbelianSheaf X :=
  shriek L.j ⋙ smallEtalePushforward L.iZ

/-- Extension by zero is additive. Registered as an instance. -/
instance instAdditiveSmallEtaleAbelianSheafWExtZero : L.extZero.Additive := by unfold extZero; infer_instance
/-- Extension by zero preserves finite limits. Registered as an instance. -/
instance instPreservesFiniteLimitsSmallEtaleAbelianSheafWExtZero : PreservesFiniteLimits L.extZero := by unfold extZero; infer_instance
/-- Extension by zero preserves finite colimits. Registered as an instance. -/
instance instPreservesFiniteColimitsSmallEtaleAbelianSheafWExtZero : PreservesFiniteColimits L.extZero := by unfold extZero; infer_instance

/-- Extension by zero preserves homology. Registered as an instance. -/
instance instPreservesHomologySmallEtaleAbelianSheafWExtZero : L.extZero.PreservesHomology := Functor.preservesHomology_of_preservesEpis_and_kernels _

/-- Extension by zero on bounded-below derived categories. -/
abbrev extPlus : DerivedCategory.Plus (SmallEtaleAbelianSheaf L.W) ⥤
    DerivedCategory.Plus (SmallEtaleAbelianSheaf X) :=
  mapPlus L.extZero

/-- `H^q(X, extPlus K)`: cohomology of the extension by zero of a complex on `W`. -/
abbrev Hc (q : ℤ) (K : DerivedCategory.Plus (SmallEtaleAbelianSheaf L.W)) : Ab.{1} :=
  HH X q (L.extPlus.obj K)

end LocClosed

end WeilConjectures.TraceFormula.Additivity


