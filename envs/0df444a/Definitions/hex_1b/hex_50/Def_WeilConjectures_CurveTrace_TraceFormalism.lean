-- Prove2me | Definitions.hex_1b.hex_50.Def_WeilConjectures_CurveTrace_TraceFormalism
-- name    : WeilConjectures_CurveTrace_TraceFormalism
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T05:38:11.428216+00:00
-- url     : https://prove2.me/theorems/1b506af0-e025-51ab-874b-45e9158a2501
-- title:
--   Derived functors and point counts for the trace formula
-- statement:
--   - `mapDerivedCategoryHomologyIso`, `mapDerivedCategoryCompObjIso`: an exact functor commutes with cohomology, and derived functors compose.
--   - `pullbackPlusHomologyIso`, `pullbackPlusCompIso`, `pullbackPlusSingleIso`, `pullbackPlusOfIso`: pullback on bounded-below derived categories of sheaves of $\mathbb Z/n$-modules commutes with cohomology, composition, single and given complexes.
--   - `plusOf`, `plusQιIso`, `singlePlusIsoPlusOf`: classes of bounded-below complexes.
--   - `ChainTrace Fr r K s`: the trace of the $r$-th power of a chain-level Frobenius on the total model of $K$ is $s$.
--   - `ratPtOpenClosedMap`: points of an open and of its closed complement over a finite extension give points of $U$.
-- source:
--   Stacks Project, chapter The Trace Formula (chapter PDF compiled 2026-07-14), Theorem 16.1 (tag 03UG), proof, Steps 1 and 2: additivity of $\mathrm{Tr}(\pi^*_X|R\Gamma_c)$ along $0\to j_!j^{-1}K\to K\to i_*i^{-1}K\to0$ for a closed complement, and the case of dimension $0$, p. 19. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_79.hex_9f.Def_WeilConjectures_CurveTrace_TraceClosed
import Definitions.hex_cc.hex_c6.Def_WeilConjectures_CurveTrace_TraceExcision
import Definitions.hex_18.hex_86.Def_WeilConjectures_CurveTrace_TracePointDerivedSections

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Derived functors and point counts for the trace formula -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.Trace

open CoefficientComplex CoefficientComplex.Coefficients CompactFrobenius FrameClass.DerivedLocal

variable (n : ℕ) [NeZero n] {κ : Type} [Field κ] [Finite κ] (p : ℕ) [Fact p.Prime] [CharP κ p]

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves
attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryModuleCat

section ExactDerived

universe u₁ u₂ u₃ v₁ v₂ v₃

variable {C : Type u₁} {D : Type u₂} {E : Type u₃} [CategoryTheory.Category.{v₁} C]
  [CategoryTheory.Category.{v₂} D] [CategoryTheory.Category.{v₃} E] [Abelian C] [Abelian D]
  [Abelian E] [HasDerivedCategory C] [HasDerivedCategory D] [HasDerivedCategory E]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- An exact functor commutes with cohomology in the derived category. -/
def mapDerivedCategoryHomologyIso (K : DerivedCategory C) (i : ℤ) :
    (DerivedCategory.homologyFunctor D i).obj (F.mapDerivedCategory.obj K) ≅
      F.obj ((DerivedCategory.homologyFunctor C i).obj K) :=
  (DerivedCategory.homologyFunctor D i).mapIso
      (F.mapDerivedCategory.mapIso (DerivedCategory.Q.objObjPreimageIso K).symm ≪≫
        F.mapDerivedCategoryFactors.app (DerivedCategory.Q.objPreimage K)) ≪≫
    (DerivedCategory.homologyFunctorFactors D i).app _ ≪≫
    ((DerivedCategory.Q.objPreimage K).sc i).mapHomologyIso F ≪≫
    F.mapIso ((DerivedCategory.homologyFunctorFactors C i).app _).symm ≪≫
    F.mapIso ((DerivedCategory.homologyFunctor C i).mapIso (DerivedCategory.Q.objObjPreimageIso K))

variable (G : D ⥤ E) [G.Additive] [PreservesFiniteLimits G] [PreservesFiniteColimits G]
  (H : C ⥤ E) [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]

/-- Derived functors of exact functors compose. -/
def mapDerivedCategoryCompObjIso (α : F ⋙ G ≅ H) (K : DerivedCategory C) :
    G.mapDerivedCategory.obj (F.mapDerivedCategory.obj K) ≅ H.mapDerivedCategory.obj K :=
  G.mapDerivedCategory.mapIso
      (F.mapDerivedCategory.mapIso (DerivedCategory.Q.objObjPreimageIso K).symm ≪≫
        F.mapDerivedCategoryFactors.app (DerivedCategory.Q.objPreimage K)) ≪≫
    G.mapDerivedCategoryFactors.app _ ≪≫
    DerivedCategory.Q.mapIso
      ((Functor.mapHomologicalComplexCompIso α (ComplexShape.up ℤ)).app
        (DerivedCategory.Q.objPreimage K)) ≪≫
    (H.mapDerivedCategoryFactors.app _).symm ≪≫
    H.mapDerivedCategory.mapIso (DerivedCategory.Q.objObjPreimageIso K)

end ExactDerived

local instance pointFibreAdditiveFormalism {Y : Scheme.{0}}
    (Φ : GrothendieckTopology.Point.{0} (smallEtaleSiteTopology Y)) :
    (Φ.sheafFiber (A := ModuleCat.{1} (ZMod n))).Additive :=
  Functor.additive_of_preserves_binary_products _

/-- Pullback commutes with cohomology sheaves. -/
def pullbackPlusHomologyIso {Y Y' : Scheme.{0}} (f : Y' ⟶ Y)
    (K : DerivedCategory.Plus (Sheaves Y n)) (i : ℤ) :
    (DerivedCategory.homologyFunctor (Sheaves Y' n) i).obj
        (DerivedCategory.Plus.ι.obj ((pullbackPlus n f).obj K)) ≅
      (coefficientPullback n f).obj
        ((DerivedCategory.homologyFunctor (Sheaves Y n) i).obj (DerivedCategory.Plus.ι.obj K)) :=
  (DerivedCategory.homologyFunctor (Sheaves Y' n) i).mapIso
      ((exactDerivedPlusFactors (coefficientPullback n f)).app K) ≪≫
    mapDerivedCategoryHomologyIso (coefficientPullback n f) _ i

/-- Pullback along a composite on bounded-below derived categories. -/
def pullbackPlusCompIso {Y₁ Y₂ Y₃ : Scheme.{0}} (f : Y₂ ⟶ Y₁) (g : Y₃ ⟶ Y₂)
    (K : DerivedCategory.Plus (Sheaves Y₁ n)) :
    (pullbackPlus n (g ≫ f)).obj K ≅ (pullbackPlus n g).obj ((pullbackPlus n f).obj K) :=
  DerivedCategory.Plus.ι.preimageIso
    ((exactDerivedPlusFactors (coefficientPullback n (g ≫ f))).app K ≪≫
      (mapDerivedCategoryCompObjIso (coefficientPullback n f) (coefficientPullback n g)
        (coefficientPullback n (g ≫ f)) (coefficientPullbackCompIso n f g).symm
        (DerivedCategory.Plus.ι.obj K)).symm ≪≫
      (coefficientPullback n g).mapDerivedCategory.mapIso
        ((exactDerivedPlusFactors (coefficientPullback n f)).app K).symm ≪≫
      ((exactDerivedPlusFactors (coefficientPullback n g)).app ((pullbackPlus n f).obj K)).symm)

/-- Pullback of a sheaf placed in degree zero. -/
def pullbackPlusSingleIso {Y Y' : Scheme.{0}} (f : Y' ⟶ Y) (F : Sheaves Y n) :
    (pullbackPlus n f).obj (singlePlus n F) ≅ singlePlus n ((coefficientPullback n f).obj F) :=
  DerivedCategory.Plus.ι.preimageIso
    ((exactDerivedPlusFactors (coefficientPullback n f)).app _ ≪≫
      ((coefficientPullback n f).mapDerivedCategory.mapIso
        ((DerivedCategory.Plus.singleFunctorιIso (Sheaves Y n) 0).app F)) ≪≫
      ((coefficientPullback n f).mapDerivedCategorySingleFunctor 0).app F ≪≫
      ((DerivedCategory.Plus.singleFunctorιIso (Sheaves Y' n) 0).app _).symm)

/-- The class of a bounded-below complex. -/
abbrev plusOf {U : Scheme.{0}} (K : CochainComplex (Sheaves U n) ℤ) (a : ℤ) [K.IsStrictlyGE a] :
    DerivedCategory.Plus (Sheaves U n) :=
  DerivedCategory.Plus.Q.obj ⟨K, a, inferInstance⟩

section Triangle

variable {X U : Scheme.{0}} (c : X ⟶ Spec (.of κ)) (j : U ⟶ X) [IsOpenImmersion j]

/-- The class of a bounded-below complex in the unbounded derived category. -/
def plusQιIso (X : CochainComplex.Plus (Sheaves U n)) :
    DerivedCategory.Plus.ι.obj (DerivedCategory.Plus.Q.obj X) ≅ DerivedCategory.Q.obj X.obj :=
  (DerivedCategory.Plus.QhCompιIsoιCompQh (C := Sheaves U n)).app _ ≪≫
    DerivedCategory.Qh.mapIso ((HomotopyCategory.Plus.quotientCompιIso (C := Sheaves U n)).app X) ≪≫
    (DerivedCategory.quotientCompQhIso (C := Sheaves U n)).app X.obj

/-- A sheaf in degree zero as the class of a single complex. -/
def singlePlusIsoPlusOf (F : Sheaves U n) :
    singlePlus n F ≅ plusOf n ((CochainComplex.singleFunctor (Sheaves U n) 0).obj F) 0 :=
  DerivedCategory.Plus.ι.preimageIso
    ((DerivedCategory.Plus.singleFunctorιIso (Sheaves U n) 0).app F ≪≫
      (DerivedCategory.singleFunctorIsoCompQ (Sheaves U n) 0).app F ≪≫
      (plusQιIso n ⟨(CochainComplex.singleFunctor (Sheaves U n) 0).obj F, 0, inferInstance⟩).symm)

omit [NeZero n] in

/-- The trace of a power of a chain-level Frobenius on the total model. -/
abbrev ChainTrace (Fr : totalModel n c j ⟶ totalModel n c j) (r : ℕ)
    (K : CochainComplex (Sheaves U n) ℤ) (s : TraceQuot (R := ZMod n)) : Prop :=
  HasDerivedTrace (DerivedCategory.Q.obj ((totalModel n c j).obj K))
    (DerivedCategory.Q.map (endPow (Fr.app K) r)) s

end Triangle

section OpenClosed

variable {X U U' Z Zb : Scheme.{0}} (c : X ⟶ Spec (.of κ)) (jX : U ⟶ X) [IsOpenImmersion jX]
  (j' : U' ⟶ U) [IsOpenImmersion j'] (iZ : Z ⟶ U) [IsClosedImmersion iZ]
  (cZ : Zb ⟶ Spec (.of κ)) (jZ : Z ⟶ Zb) [IsOpenImmersion jZ]

section Points

variable (r : ℕ) [NeZero r]

/-- Points of an open and of its closed complement as points of the scheme. -/
def ratPtOpenClosedMap (hZ : jZ ≫ cZ = iZ ≫ jX ≫ c) :
    RatPt (κ := κ) p c (j' ≫ jX) r ⊕ RatPt (κ := κ) p cZ jZ r → RatPt (κ := κ) p c jX r
  | Sum.inl a => Subtype.mk (a.1 ≫ j') (by
      have h := a.2
      simp only [Category.assoc] at h ⊢
      exact h)
  | Sum.inr b => Subtype.mk (b.1 ≫ iZ) (by
      rw [Category.assoc, ← hZ]
      exact b.2)

end Points

end OpenClosed

section Terms

variable {X U : Scheme.{0}} (c : X ⟶ Spec (.of κ)) (j : U ⟶ X) [IsOpenImmersion j]
  (K : CochainComplex (Sheaves U n) ℤ) (a b : ℤ) [K.IsStrictlyGE a] [K.IsStrictlyLE b]

/-- Pullback of the class of a bounded-below complex. -/
def pullbackPlusOfIso {Y Y' : Scheme.{0}} (f : Y' ⟶ Y) (L : CochainComplex (Sheaves Y n) ℤ)
    (a' : ℤ) [L.IsStrictlyGE a'] :
    (pullbackPlus n f).obj (plusOf n L a') ≅
      plusOf n (((coefficientPullback n f).mapHomologicalComplex (ComplexShape.up ℤ)).obj L) a' :=
  exactDerivedPlusOnComplexIso (coefficientPullback n f) ⟨L, a', inferInstance⟩

end Terms

end WeilConjectures.CurveTrace.Trace


