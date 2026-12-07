-- Prove2me | Definitions.hex_8e.hex_15.Def_WeilConjectures_CurveTrace_TraceClosedHeavy1
-- name    : WeilConjectures_CurveTrace_TraceClosedHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T05:37:25.411527+00:00
-- url     : https://prove2.me/theorems/8e15b53e-d719-51e0-a634-242a5fa83367
-- title:
--   Pushed-forward acyclic resolutions compute derived sections
-- statement:
--   For $g$ finite, a bounded-below complex of $\mathbb Z/n$-module sheaves with acyclic terms, pushed forward, computes derived global sections (`push_unit_isIso`); in particular for the pushed-forward total resolution of the closed part (instance `closedPushedTotal_unit_isIso`). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Proposition 55.2 (tag 03QP): for $f$ finite, $(f_*F)_{\bar y}=\bigoplus_{f(\bar x)=\bar y}F_{\bar x}$ and $R^qf_*F=0$ for $q\ge1$, p. 83. SGA 4, tome 3 (M. Artin, A. Grothendieck, J.-L. Verdier, reedition), Exposé XVII, 4.2.9: Godement resolution of a complex, the simple complex associated with the double complex $C^*L$, p. 214 of the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_86.hex_73.Def_WeilConjectures_CurveTrace_PerfectComponentsComparisonFiniteHeavy1
import Definitions.hex_79.hex_9f.Def_WeilConjectures_CurveTrace_TraceClosed

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Pushed-forward acyclic resolutions compute derived sections -/

set_option Elab.async false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale CategoryTheory.Abelian

namespace WeilConjectures.CurveTrace.Trace

open CoefficientComplex CoefficientComplex.Coefficients CompactFrobenius FrameClass.DerivedLocal

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section Push

variable (n : ℕ) {Y Y' : Scheme.{0}} (g : Y' ⟶ Y)

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves
attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryModuleCat

variable [IsFinite g]

theorem push_unit_isIso (K' : CochainComplex.Plus (Sheaves Y' n)) (a : ℤ) [K'.obj.IsStrictlyGE a]
    (hK : ∀ q, IsExtAcyclic (Godement.integralSheaf Y') ((forgetFunctor Y' n).obj (K'.obj.X q))) :
    IsIso ((nativeSections Y n).rightDerivedFunctorPlusUnit.app
      ((HomotopyCategory.Plus.quotient _).obj
        ((CoefficientFibre.coefficientPushforward n g).mapCochainComplexPlus.obj K'))) := by
  letI : ((CoefficientFibre.coefficientPushforward n g).mapCochainComplexPlus.obj K').obj.IsStrictlyGE a := by
    rw [CochainComplex.isStrictlyGE_iff]
    intro q hq
    exact (CoefficientFibre.coefficientPushforward n g).map_isZero
      (CochainComplex.isZero_of_isStrictlyGE K'.obj a q hq)
  refine nativeSections_unit_isIso_of_underlying_acyclic Y n _ a fun q => ?_
  exact isExtAcyclic_of_iso ((CoefficientFibre.coefficientPushforwardForgetIso n g).app _).symm
    (ParallelComponents.Comparison.finitePush_extAcyclic g _ (hK q))

end Push

section BaseChange

variable (n : ℕ) {Y Y' : Scheme.{0}} (g : Y' ⟶ Y) [IsFinite g] (σ : Y ⟶ Y) [IsIso σ]
  (σ' : Y' ⟶ Y') [IsIso σ'] (hσ : σ' ≫ g = g ≫ σ)

end BaseChange

section ClosedR1Ab

variable {Xb Ub Zb Zh : Scheme.{0}} (ι : Ub ⟶ Xb) [IsOpenImmersion ι] (ib : Zb ⟶ Xb)
  [IsClosedImmersion ib] (ip : Zh ⟶ Ub) [IsClosedImmersion ip] (ιZ : Zh ⟶ Zb)
  [IsOpenImmersion ιZ] (S1 : IsPullback ip ιZ ι ib)

variable (σ : Xb ⟶ Xb) (σZ : Zb ⟶ Zb) (F : Ub ⟶ Ub) (FZ : Zh ⟶ Zh)
  (Hι : IsPullback F ι ι σ) (HιZ : IsPullback FZ ιZ ιZ σZ) (Hib : IsPullback σZ ib ib σ)
  (H' : IsPullback FZ ip ip F)

variable {Z U : Scheme.{0}} (iZ : Z ⟶ U) (π : Ub ⟶ U) (πZ : Zh ⟶ Z) (H : IsPullback πZ ip iZ π)

variable (hπ : F ≫ π = π) (hπZ : FZ ≫ πZ = πZ)

end ClosedR1Ab

section ClosedR1Lambda

variable (n : ℕ)

variable {Xb Ub Zb Zh Z U : Scheme.{0}} (ι : Ub ⟶ Xb) [IsOpenImmersion ι] (ib : Zb ⟶ Xb)
  [IsClosedImmersion ib] (ip : Zh ⟶ Ub) [IsClosedImmersion ip] (ιZ : Zh ⟶ Zb)
  [IsOpenImmersion ιZ] (S1 : IsPullback ip ιZ ι ib)
  (iZ : Z ⟶ U) (π : Ub ⟶ U) (πZ : Zh ⟶ Z) (H : IsPullback πZ ip iZ π)

variable (σ : Xb ⟶ Xb) [IsIso σ] (σZ : Zb ⟶ Zb) [IsIso σZ] (hσ : σZ ≫ ib = ib ≫ σ)
  (F : Ub ⟶ Ub) (FZ : Zh ⟶ Zh) (Hι : IsPullback F ι ι σ) (HιZ : IsPullback FZ ιZ ιZ σZ)
  (H' : IsPullback FZ ip ip F) (hπ : F ≫ π = π) (hπZ : FZ ≫ πZ = πZ)

end ClosedR1Lambda

section Closed

variable (n : ℕ) {κ : Type} [Field κ] [Finite κ] (p : ℕ) [Fact p.Prime] [CharP κ p]
  {X U Z : Scheme.{0}} (c : X ⟶ Spec (.of κ)) (jX : U ⟶ X) [IsOpenImmersion jX]
  (iZ : Z ⟶ U) [IsClosedImmersion iZ]

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves
attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryModuleCat

variable [IsProper c] [IsProper (iZ ≫ jX ≫ c)]

/-- The pushed-forward total resolution computes derived sections. Registered as an instance. -/
instance closedPushedTotal_unit_isIso (P : CochainComplex (Sheaves Z n) ℤ) (m : ℤ)
    [P.IsStrictlyGE m] :
    IsIso ((nativeSections (geom c) n).rightDerivedFunctorPlusUnit.app
      ((HomotopyCategory.Plus.quotient _).obj (closedPushedTotal n c jX iZ P m))) :=
  push_unit_isIso n (closedGeomMap c jX iZ) _ m
    (fun q => nativeSheafTotal_underlying_acyclic (geom (iZ ≫ jX ≫ c)) n _ m q)

variable (P : CochainComplex (Sheaves Z n) ℤ) (m : ℤ) [P.IsStrictlyGE m]
  [CochainComplex.IsStrictlyGE (((CoefficientFibre.coefficientPushforward n iZ).mapHomologicalComplex
    (ComplexShape.up ℤ)).obj P) m]

end Closed

end WeilConjectures.CurveTrace.Trace


