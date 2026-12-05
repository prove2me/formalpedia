-- Prove2me | Definitions.hex_e4.hex_00.Def_WeilConjectures_TraceFormula_AdditivityStalk
-- name    : WeilConjectures_TraceFormula_AdditivityStalk
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T19:43:31.07855+00:00
-- url     : https://prove2.me/theorems/e4005294-55c2-57e6-b2eb-54fa0bd43408
-- title:
--   Leray isomorphism, base changes over a locally closed subscheme, and the projective stalk hypothesis
-- statement:
--   - `rightDerivedCompIso'`: if $F$ is exact, preserves injectives and $\Gamma_2\circ F\cong\Gamma_1$, then $R\Gamma_2\circ RF\cong R\Gamma_1$ on $D^+$; `lerayIsoCx`: hence $H^q(S,Rf_*K)\cong H^q(Y,K)$ for $f:Y\to S$.
--   - `bcZ`, `bcW`: base changes of $Z\to X$ and $W\to Z$ along $\sigma:Y'\to Y$.
--   - `PN A N` $=\operatorname{Proj}A[x_0,\dots,x_N]$ and `PN.toSpec`.
--   - `fibreκ f s`, `fibreκι`: for $f:Y\to\operatorname{Spec}A$ and a separably closed geometric point $s$, the fibre of $Y$ over the closed point of the strict henselization $\mathcal O^{sh}_s$, and its map to $Y$.
--   - `ProjStalkHyp`: the statement that for $Y\subset\mathbb P^N_A$ ($A$ of finite type over a perfect field) and torsion $F$, the stalk of $R^qf_*F$ at $s$ is $\mathrm{Ext}^q(\mathbb Z,F|_{\mathrm{fibreκ}})$ (proved in `AdditivityProjStalkHeavy`).
-- source:
--   Stacks Project, chapter Cohomology on Sites (chapter PDF compiled 2026-07-14), Lemma 14.6 (tag 0733), p. 23 (if $R^qf_*F=0$ for $q>0$ then $H^p(C,F)=H^p(D,f_*F)$). Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 91.13 (tag 0DDF), p. 187 (stalks of $R^nf_*$ for proper $f$ are the cohomology of the geometric fibre). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_1b.hex_94.Def_WeilConjectures_TraceFormula_AdditivityLocClosed

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Leray isomorphism, base changes over a locally closed subscheme, and the projective stalk hypothesis -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite Abelian

namespace WeilConjectures.TraceFormula.Additivity

open WeilConjectures.Etale WeilConjectures.CurveTrace WeilConjectures.TraceFormula.Proj

set_option backward.isDefEq.respectTransparency.types false

section General

variable {C₁ C₂ D : Type*} [Category* C₁] [Category* C₂] [Category* D] [Abelian C₁] [Abelian C₂]
  [Abelian D] [HasDerivedCategory C₁] [HasDerivedCategory C₂] [HasDerivedCategory D]
  [EnoughInjectives C₁] [EnoughInjectives C₂]
  (F : C₁ ⥤ C₂) [F.Additive] (Γ₂ : C₂ ⥤ D) [Γ₂.Additive] (Γ₁ : C₁ ⥤ D) [Γ₁.Additive]

/-- `RΓ₂ ∘ RF ≅ RΓ₁` on bounded-below derived categories when `F` is exact, preserves injectives and `F ⋙ Γ₂ ≅ Γ₁`. -/
def rightDerivedCompIso' (e : F ⋙ Γ₂ ≅ Γ₁) (hF : ∀ I : C₁, Injective I → Injective (F.obj I))
    (K : DerivedCategory.Plus C₁) :
    Γ₂.rightDerivedFunctorPlus.obj (F.rightDerivedFunctorPlus.obj K) ≅
      Γ₁.rightDerivedFunctorPlus.obj K := by
  let n := Classical.choose K.property
  have : K.IsGE n :=
    (DerivedCategory.Plus.isGE_ι_obj_iff K n).1 (Classical.choose_spec K.property)
  let L₀ := Classical.choose (DerivedCategory.Plus.exists_injective_nonempty_iso K n)
  have hL₀ := Classical.choose_spec (DerivedCategory.Plus.exists_injective_nonempty_iso K n)
  let e₀ : DerivedCategory.Plus.Q.obj
      ((InjectiveObject.ι C₁).mapCochainComplexPlus.obj L₀) ≅ K :=
    Classical.choice (Classical.choose_spec hL₀)
  let L := (InjectiveObject.ι C₁).mapCochainComplexPlus.obj L₀
  have hL : ∀ q, Injective (L.obj.X q) := fun q ↦ (L₀.obj.X q).property
  have hFL : ∀ q, Injective ((F.mapCochainComplexPlus.obj L).obj.X q) := fun q ↦ hF _ (hL q)

  let eF : F.rightDerivedFunctorPlus.obj (DerivedCategory.Plus.Q.obj L) ≅
      DerivedCategory.Plus.Q.obj (F.mapCochainComplexPlus.obj L) :=
    DerivedCategory.Plus.ι.preimageIso
      (injComplexIso F L hL ≪≫ (plusQIso (F.mapCochainComplexPlus.obj L)).symm)
  let e₁ : DerivedCategory.Plus.ι.obj
      (Γ₂.rightDerivedFunctorPlus.obj (F.rightDerivedFunctorPlus.obj
        (DerivedCategory.Plus.Q.obj L))) ≅
      DerivedCategory.Q.obj ((Γ₂.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (F.mapCochainComplexPlus.obj L).obj) :=
    DerivedCategory.Plus.ι.mapIso (Γ₂.rightDerivedFunctorPlus.mapIso eF) ≪≫
      injComplexIso Γ₂ _ hFL
  let e₂ : (Γ₂.mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (F.mapCochainComplexPlus.obj L).obj ≅
      (Γ₁.mapHomologicalComplex (ComplexShape.up ℤ)).obj L.obj :=
    HomologicalComplex.Hom.isoOfComponents (fun q ↦ e.app _) (by
      intro a b _
      exact (e.hom.naturality (L.obj.d a b)).symm)
  exact Γ₂.rightDerivedFunctorPlus.mapIso (F.rightDerivedFunctorPlus.mapIso e₀.symm) ≪≫
    DerivedCategory.Plus.ι.preimageIso
      (e₁ ≪≫ DerivedCategory.Q.mapIso e₂ ≪≫ (injComplexIso Γ₁ L hL).symm) ≪≫
    Γ₁.rightDerivedFunctorPlus.mapIso e₀

end General

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale
attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryAb

section Leray

variable {S Y : Scheme.{0}} (f : Y ⟶ S) (L : LocClosed Y)

/-- The Leray isomorphism `H^q(S, Rf_* K) ≅ H^q(Y, K)`. -/
def lerayIsoCx (q : ℤ) (K : DerivedCategory.Plus (SmallEtaleAbelianSheaf Y)) :
    HH S q ((derivedPush f).obj K) ≅ HH Y q K :=
  (DerivedCategory.Plus.homologyFunctor Ab.{1} q).mapIso
    (rightDerivedCompIso' (smallEtalePushforward f) _ _ (sectionsPushforwardIso f)
      (fun I _ ↦ injective_pushforward f I) K)

end Leray

section BaseChange

variable {Y Y' : Scheme.{0}} (L : LocClosed Y) (σ : Y' ⟶ Y)

/-- Base change of `Z ⟶ Y` along `σ`. -/
abbrev bcZ : pullback L.iZ σ ⟶ L.Z := pullback.fst L.iZ σ

/-- Base change of `W ⟶ Z` along `bcZ`. -/
abbrev bcW : pullback L.j (bcZ L σ) ⟶ L.W := pullback.fst L.j (bcZ L σ)

end BaseChange

attribute [local instance] MvPolynomial.gradedAlgebra

/-- Projective space `ℙ^N_A = Proj A[x₀, …, x_N]`. -/
abbrev PN (A : Type) [CommRing A] (N : ℕ) : Scheme.{0} :=
  Proj (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) A)

/-- The structure morphism `ℙ^N_A ⟶ Spec A`. -/
def PN.toSpec (A : Type) [CommRing A] (N : ℕ) : PN A N ⟶ Spec (.of A) :=
  Proj.toSpecZero (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) A) ≫
    Spec.map (CommRingCat.ofHom
      (algebraMap A (MvPolynomial.homogeneousSubmodule (Fin (N + 1)) A 0)))

/-- The fibre of `Y` over the closed point of the strict henselization at a geometric point `s`. -/
abbrev fibreκ {A : Type} [CommRing A] {Y : Scheme.{0}} (f : Y ⟶ Spec (.of A)) {Ω : Type}
    [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ Spec (.of A)) : Scheme.{0} :=
  pullback (pullback.snd f (ShStalk.tc s)) (HenselPair.specMk (IsLocalRing.maximalIdeal (OSh s)))

/-- The map from `fibreκ f s` to `Y`. -/
abbrev fibreκι {A : Type} [CommRing A] {Y : Scheme.{0}} (f : Y ⟶ Spec (.of A)) {Ω : Type}
    [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ Spec (.of A)) : fibreκ f s ⟶ Y :=
  pullback.fst (pullback.snd f (ShStalk.tc s))
      (HenselPair.specMk (IsLocalRing.maximalIdeal (OSh s))) ≫ pullback.fst f (ShStalk.tc s)

/-- Stalks of higher direct images along a projective morphism are the cohomology of the fibre over the strict henselization. -/
def ProjStalkHyp : Prop :=
  ∀ (K : Type) [Field K] [PerfectField K] (A : Type) [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] (Y : Scheme.{0}) (f : Y ⟶ Spec (.of A)) (N : ℕ)
    (j : Y ⟶ PN A N) [IsClosedImmersion j] (_ : j ≫ PN.toSpec A N = f)
    (Ω : Type) [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ Spec (.of A)) (q : ℕ)
    (F : SmallEtaleAbelianSheaf Y), HenselPair.IsTorsionSheaf F →
    Nonempty (ToType ((Scheme.pointSmallEtale s).sheafFiber.obj ((higherDirectImage f q).obj F)) ≃+
      Ext (freeSheaf (smallEtaleSiteTopology (fibreκ f s)) (topEtale _))
        ((smallEtalePullback (fibreκι f s)).obj F) q)

end WeilConjectures.TraceFormula.Additivity


