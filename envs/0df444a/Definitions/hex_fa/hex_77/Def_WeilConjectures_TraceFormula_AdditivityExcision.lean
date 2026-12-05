-- Prove2me | Definitions.hex_fa.hex_77.Def_WeilConjectures_TraceFormula_AdditivityExcision
-- name    : WeilConjectures_TraceFormula_AdditivityExcision
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T19:51:21.420523+00:00
-- url     : https://prove2.me/theorems/fa771ce6-fad6-5533-b77c-db2bd4f09357
-- title:
--   The excision short complex of a closed immersion
-- statement:
--   For a closed immersion $i:Z\to X$ with open complement $j$:
--   - `excE₁` $=j_!j^{*}$ and `excE₃` $=i_*i^{*}$, with the counit `excε` $:j_!j^*\to\mathrm{id}$ and the unit `excη` $:\mathrm{id}\to i_*i^*$;
--   - `excisionCx K`: for a complex $K$ of abelian étale sheaves on $X$, the short complex of complexes $j_!j^*K\to K\to i_*i^*K$;
--   - `sq_closed_zero`: for a square $\sigma:Y\to X$, $i_2:Z_2\to Y$, $\tau:Z_2\to Z$ with $i_2^{-1}$ containing $\sigma^{-1}(Z)$, the pullback to $Z_2$ of $\sigma^*j_!j^*F$ is zero.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 70.8 (tag 095L), p. 116 (the excision sequence $0\to j_!j^{-1}F\to F\to i_*i^{-1}F\to 0$). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_6b.hex_69.Def_WeilConjectures_CurveTrace_PerfectPullbackSquareSupport
import Definitions.hex_1b.hex_94.Def_WeilConjectures_TraceFormula_AdditivityLocClosed
import Definitions.hex_95.hex_ef.Def_WeilConjectures_TraceFormula_AdditivityTriangle

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The excision short complex of a closed immersion -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.TraceFormula.Additivity

open WeilConjectures.Etale WeilConjectures.CurveTrace

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

section Functor

variable {Z X : Scheme.{0}} (i : Z ⟶ X) [IsClosedImmersion i]

/-- The endofunctor `j_! j^*` for the open complement `j` of a closed immersion. -/
abbrev excE₁ : SmallEtaleAbelianSheaf X ⥤ SmallEtaleAbelianSheaf X :=
  restr (jCompl i) ⋙ shriek (jCompl i)

/-- The endofunctor `i_* i^*` for a closed immersion `i`. -/
abbrev excE₃ : SmallEtaleAbelianSheaf X ⥤ SmallEtaleAbelianSheaf X :=
  smallEtalePullback i ⋙ smallEtalePushforward i

/-- Counit `j_! j^* ⟶ id` of the extension-by-zero adjunction. -/
abbrev excε : excE₁ i ⟶ 𝟭 _ := (shriekAdj (jCompl i)).counit

/-- Unit `id ⟶ i_* i^*` of the pullback–pushforward adjunction. -/
abbrev excη : 𝟭 _ ⟶ excE₃ i := (smallEtalePullbackPushforwardAdjunction i).unit

end Functor

section Square

variable {Z X Y Z₂ : Scheme.{0}} (i : Z ⟶ X) [IsClosedImmersion i] (σ : Y ⟶ X)
  (i₂ : Z₂ ⟶ Y) [IsClosedImmersion i₂] (τ : Z₂ ⟶ Z) (hsq : i₂ ≫ σ = τ ≫ i)
  (hr : ∀ y : Y, σ y ∈ Set.range i → y ∈ Set.range i₂)

omit [IsClosedImmersion i₂] in
include hsq in
lemma sq_closed_zero (F : SmallEtaleAbelianSheaf X) :
    IsZero ((smallEtalePullback i₂).obj
      ((smallEtalePullback σ).obj (excisionComplex i F).X₁)) :=
  supportPullbackSquare_isZero i₂ σ τ i hsq _ (isZero_pullback_shriek (jCompl i) i _)

end Square

section Complexes

variable {Z X : Scheme.{0}} (i : Z ⟶ X) [IsClosedImmersion i]

/-- The short complex of complexes `j_! j^* K ⟶ K ⟶ i_* i^* K`. -/
@[simps]
def excisionCx (K : CochainComplex (SmallEtaleAbelianSheaf X) ℤ) :
    ShortComplex (CochainComplex (SmallEtaleAbelianSheaf X) ℤ) where
  X₁ := ((excE₁ i).mapHomologicalComplex (ComplexShape.up ℤ)).obj K
  X₂ := K
  X₃ := ((excE₃ i).mapHomologicalComplex (ComplexShape.up ℤ)).obj K
  f := { f := fun n ↦ (excε i).app (K.X n), comm' := fun _ _ _ ↦ ((excε i).naturality _).symm }
  g := { f := fun n ↦ (excη i).app (K.X n), comm' := fun _ _ _ ↦ ((excη i).naturality _).symm }
  zero := HomologicalComplex.hom_ext _ _ fun n ↦ (excisionComplex i (K.X n)).zero

end Complexes

section FrobeniusCx

variable {Z X Y Z₂ : Scheme.{0}} (i : Z ⟶ X) [IsClosedImmersion i] (σ : Y ⟶ X)
  (i₂ : Z₂ ⟶ Y) [IsClosedImmersion i₂] (τ : Z₂ ⟶ Z) (hsq : i₂ ≫ σ = τ ≫ i)
  (hr : ∀ y : Y, σ y ∈ Set.range i → y ∈ Set.range i₂)

end FrobeniusCx

end WeilConjectures.TraceFormula.Additivity


