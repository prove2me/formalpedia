-- Prove2me | Definitions.hex_f9.hex_94.Def_WeilConjectures_TraceFormula_AdditivityCompactTriangle
-- name    : WeilConjectures_TraceFormula_AdditivityCompactTriangle
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T20:46:29.041421+00:00
-- url     : https://prove2.me/theorems/f994b17d-eb70-5793-af2b-a7dd6ab5f26e
-- title:
--   Excision complexes for a locally closed subscheme with a shrunken closed part
-- statement:
--   Let $L$ be a locally closed $W=Z\setminus T\subset X$ (`LocClosed`) and $k_2:T_2\to Z$ a closed immersion with $T\subset T_2$. Here a `LocClosed X` is a closed immersion $i_Z:Z\to X$ together with a closed immersion $k:T\to Z$; $W=Z\setminus T$ is the open complement with inclusion $j:W\to Z$, so $W$ is locally closed in $X$, and `L.extZero` $=i_{Z*}\circ j_!$ is extension by zero from $W$ to $X$.
--   - `LocClosed.shrink`: the locally closed $Z\setminus T_2$; `inclU` its open inclusion into $W$ (an open immersion).
--   - `jMinus`, `rMinus`: the projections of $W\times_Z T_2$; `extZeroMinus` extends a sheaf on $W$ by zero along $W\cap T_2\to T_2\to Z\to X$.
--   - `restrShriekIso`, `excTerm₁Iso`, `excTerm₃Iso`: identifications of the first and third terms of the excision sequence for $k_2$, applied after extension by zero, with `(L.shrink k₂).extZero ∘ restr inclU` and `extZeroMinus`.
--   - `excisionCxPush`, `excisionCxLoc`, `excCxIso₁`, `excCxIso₃`: the resulting short complex of complexes $0\to(\text{part on }Z\setminus T_2)\to\mathrm{extZero}\,K\to(\text{part on }W\cap T_2)\to0$ for a complex $K$ on $W$, and its comparison isomorphisms.
--   - `restrEqIso`: restriction along equal étale maps.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 70.8 (tag 095L), p. 116 (the excision sequence $0\to j_!j^{-1}F\to F\to i_*i^{-1}F\to 0$). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_fa.hex_77.Def_WeilConjectures_TraceFormula_AdditivityExcision
import Definitions.hex_e4.hex_00.Def_WeilConjectures_TraceFormula_AdditivityStalk

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Excision complexes for a locally closed subscheme with a shrunken closed part -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.TraceFormula.Additivity

open WeilConjectures.Etale WeilConjectures.CurveTrace

set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

/-- Restriction functors along equal étale morphisms are isomorphic. -/
def restrEqIso {U X : Scheme.{0}} {j j' : U ⟶ X} [Etale j] [Etale j'] (h : j = j') :
    restr j ≅ restr j' := by
  subst h
  exact Iso.refl _

variable {X : Scheme.{0}} (L : LocClosed X) {T₂ : Scheme.{0}} (k₂ : T₂ ⟶ L.Z)
  [IsClosedImmersion k₂]

/-- The locally closed subscheme `Z \ T₂`, for a larger closed `T₂ ⊇ T` of `Z`. -/
abbrev LocClosed.shrink : LocClosed X where
  iZ := L.iZ
  k := k₂

lemma openCompl_le (hk : Set.range L.k ⊆ Set.range k₂) :
    openCompl (L.shrink k₂).k ≤ openCompl L.k :=
  fun _ hz hz' ↦ hz (hk hz')

/-- The open inclusion of `Z \ T₂` into `W = Z \ T`. -/
def inclU (hk : Set.range L.k ⊆ Set.range k₂) : (L.shrink k₂).W ⟶ L.W :=
  L.Z.homOfLE (openCompl_le L k₂ hk)

lemma inclU_j (hk : Set.range L.k ⊆ Set.range k₂) :
    inclU L k₂ hk ≫ L.j = (L.shrink k₂).j :=
  Scheme.homOfLE_ι _ _

/-- The inclusion `inclU` is an open immersion. Registered as an instance. -/
instance instIsOpenImmersionInclU (hk : Set.range L.k ⊆ Set.range k₂) : IsOpenImmersion (inclU L k₂ hk) := by
  have : IsOpenImmersion (inclU L k₂ hk ≫ L.j) := by
    rw [inclU_j]; exact inferInstanceAs (IsOpenImmersion (openCompl (L.shrink k₂).k).ι)
  exact IsOpenImmersion.of_comp _ L.j

/-- Extension by zero from the shrunken locally closed subscheme is additive. Registered as an instance. -/
instance shrink_extZero_additive : (L.shrink k₂).extZero.Additive := by
  unfold LocClosed.extZero; infer_instance

/-- Restriction along `inclU` is additive. Registered as an instance. -/
instance restr_inclU_additive (hk : Set.range L.k ⊆ Set.range k₂) :
    (restr (inclU L k₂ hk)).Additive :=
  Functor.additive_of_preserves_binary_products _

/-- Projection `W ×_Z T₂ → T₂`. -/
abbrev jMinus : pullback L.j k₂ ⟶ T₂ := pullback.snd L.j k₂

/-- Projection `W ×_Z T₂ → W`. -/
abbrev rMinus : pullback L.j k₂ ⟶ L.W := pullback.fst L.j k₂

/-- Extension by zero from `W ∩ T₂` to `X` of the restriction of a sheaf on `W`. -/
def extZeroMinus : SmallEtaleAbelianSheaf L.W ⥤ SmallEtaleAbelianSheaf X :=
  smallEtalePullback (rMinus L k₂) ⋙ shriek (jMinus L k₂) ⋙ smallEtalePushforward k₂ ⋙
    smallEtalePushforward L.iZ

/-- Restricting `j_! H` to the shrunken open is restricting `H` along `inclU`. -/
def restrShriekIso (hk : Set.range L.k ⊆ Set.range k₂) :
    shriek L.j ⋙ restr (L.shrink k₂).j ≅ restr (inclU L k₂ hk) :=
  Functor.isoWhiskerLeft (shriek L.j)
      (restrEqIso (inclU_j L k₂ hk).symm ≪≫ restrCompIso (inclU L k₂ hk) L.j) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (asIso (shriekAdj L.j).unit).symm (restr (inclU L k₂ hk)) ≪≫
    Functor.leftUnitor _

/-- Identification of the first excision term for `k₂`, after extension by zero, with the extension by zero from `Z \ T₂`. -/
def excTerm₁Iso (hk : Set.range L.k ⊆ Set.range k₂) :
    shriek L.j ⋙ excE₁ k₂ ⋙ smallEtalePushforward L.iZ ≅
      restr (inclU L k₂ hk) ⋙ (L.shrink k₂).extZero :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (restrShriekIso L k₂ hk) (shriek (L.shrink k₂).j))
      (smallEtalePushforward L.iZ) ≪≫
    Functor.associator _ _ _

/-- Identification of the third excision term for `k₂`, after extension by zero, with `extZeroMinus`. -/
def excTerm₃Iso :
    shriek L.j ⋙ excE₃ k₂ ⋙ smallEtalePushforward L.iZ ≅ extZeroMinus L k₂ :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight ((Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (shriekBaseChangeIso L.j k₂) (smallEtalePushforward k₂) ≪≫
      Functor.associator _ _ _) (smallEtalePushforward L.iZ) ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (Functor.associator _ _ _)

/-- The excision short complex for `k₂`, applied to the extension by zero of a complex on `W`. -/
abbrev excisionCxPush (K : CochainComplex (SmallEtaleAbelianSheaf L.W) ℤ) :
    ShortComplex (CochainComplex (SmallEtaleAbelianSheaf X) ℤ) :=
  (excisionCx k₂ (((shriek L.j).mapHomologicalComplex (ComplexShape.up ℤ)).obj K)).map
    ((smallEtalePushforward L.iZ).mapHomologicalComplex (ComplexShape.up ℤ))

/-- Termwise application of an additive functor to a cochain complex. -/
abbrev mapCx {A B : Scheme.{0}} (F : SmallEtaleAbelianSheaf A ⥤ SmallEtaleAbelianSheaf B)
    [F.PreservesZeroMorphisms] (K : CochainComplex (SmallEtaleAbelianSheaf A) ℤ) :
    CochainComplex (SmallEtaleAbelianSheaf B) ℤ :=
  (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K

/-- `extZeroMinus` preserves zero morphisms. Registered as an instance. -/
instance instPreservesZeroMorphismsSmallEtaleAbelianSheafWExtZeroMinus : (extZeroMinus L k₂).PreservesZeroMorphisms := by
  unfold extZeroMinus
  have : (smallEtalePullback (rMinus L k₂)).IsLeftAdjoint :=
    (smallEtalePullbackPushforwardAdjunction _).isLeftAdjoint
  infer_instance

/-- Termwise identification of the first term of the excision complex. -/
def excCxIso₁ (hk : Set.range L.k ⊆ Set.range k₂)
    (K : CochainComplex (SmallEtaleAbelianSheaf L.W) ℤ) :
    (excisionCxPush L k₂ K).X₁ ≅ mapCx (L.shrink k₂).extZero (mapCx (restr (inclU L k₂ hk)) K) :=
  (NatIso.mapHomologicalComplex (excTerm₁Iso L k₂ hk) (ComplexShape.up ℤ)).app K

/-- Termwise identification of the third term of the excision complex. -/
def excCxIso₃ (K : CochainComplex (SmallEtaleAbelianSheaf L.W) ℤ) :
    (excisionCxPush L k₂ K).X₃ ≅ mapCx (extZeroMinus L k₂) K :=
  (NatIso.mapHomologicalComplex (excTerm₃Iso L k₂) (ComplexShape.up ℤ)).app K

/-- The excision short complex for `W ⊇ Z \ T₂`, written with extensions by zero from `Z \ T₂` and `W ∩ T₂`. -/
def excisionCxLoc (hk : Set.range L.k ⊆ Set.range k₂)
    (K : CochainComplex (SmallEtaleAbelianSheaf L.W) ℤ) :
    ShortComplex (CochainComplex (SmallEtaleAbelianSheaf X) ℤ) where
  X₁ := mapCx (L.shrink k₂).extZero (mapCx (restr (inclU L k₂ hk)) K)
  X₂ := mapCx L.extZero K
  X₃ := mapCx (extZeroMinus L k₂) K
  f := (excCxIso₁ L k₂ hk K).inv ≫ (excisionCxPush L k₂ K).f
  g := (excisionCxPush L k₂ K).g ≫ (excCxIso₃ L k₂ K).hom
  zero := by
    rw [Category.assoc]
    erw [(excisionCxPush L k₂ K).zero_assoc]
    simp

end WeilConjectures.TraceFormula.Additivity


