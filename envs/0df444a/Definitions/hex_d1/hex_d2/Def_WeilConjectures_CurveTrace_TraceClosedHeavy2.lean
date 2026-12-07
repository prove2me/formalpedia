-- Prove2me | Definitions.hex_d1.hex_d2.Def_WeilConjectures_CurveTrace_TraceClosedHeavy2
-- name    : WeilConjectures_CurveTrace_TraceClosedHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T09:56:11.613304+00:00
-- url     : https://prove2.me/theorems/d1d28d18-19bd-5023-9a01-167bd978ec3f
-- title:
--   The comparison of compactly supported complexes for the closed part is a quasi-isomorphism
-- statement:
--   Let $\kappa$ be a finite field of characteristic $p$, $c:X\to\operatorname{Spec}\kappa$ proper, $j_X:U\to X$ an open immersion and $i_Z:Z\to U$ a closed immersion with $Z$ proper over $\kappa$; write $X_{\bar\kappa}$, $Z_{\bar\kappa}$ for the base changes and $\sigma$ for the inverse of the arithmetic Frobenius. Given an identification of the compactly supported complex of $i_{Z*}P$ with the pushforward of that of $P$, the pushed-forward total unit is a quasi-isomorphism (instance `closedUnit_quasiIso`). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Stacks Project, chapter The Trace Formula (chapter PDF compiled 2026-07-14), Theorem 16.1 (tag 03UG), proof, Steps 1 and 2: additivity of $\mathrm{Tr}(\pi^*_X|R\Gamma_c)$ along $0\to j_!j^{-1}K\to K\to i_*i^{-1}K\to0$ for a closed complement, and the case of dimension $0$, p. 19. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_1f.hex_32.Def_WeilConjectures_CurveTrace_TraceCoefficientPushforwardHeavy
import Definitions.hex_79.hex_9f.Def_WeilConjectures_CurveTrace_TraceClosed

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The comparison of compactly supported complexes for the closed part is a quasi-isomorphism -/

set_option Elab.async false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale CategoryTheory.Abelian

namespace WeilConjectures.CurveTrace.Trace

open CoefficientComplex CoefficientComplex.Coefficients CompactFrobenius FrameClass.DerivedLocal

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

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

variable (P : CochainComplex (Sheaves Z n) ℤ) (m : ℤ) [P.IsStrictlyGE m]
  [CochainComplex.IsStrictlyGE (((CoefficientFibre.coefficientPushforward n iZ).mapHomologicalComplex
    (ComplexShape.up ℤ)).obj P) m]

set_option maxHeartbeats 300000 in
/-- The pushed-forward total unit for the closed part is a quasi-isomorphism. Registered as an instance. -/
instance closedUnit_quasiIso
    (Φ : shriekPullPlus n c jX (((CoefficientFibre.coefficientPushforward n iZ).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj P) m ≅
        (CoefficientFibre.coefficientPushforward n (closedGeomMap c jX iZ)).mapCochainComplexPlus.obj
          (shriekPullPlus n (iZ ≫ jX ≫ c) (𝟙 Z) P m)) :
    QuasiIso (Φ.hom ≫ closedPushedUnit n c jX iZ P m).hom := by
  haveI : QuasiIso ((CochainComplex.Plus.ι _).map Φ.hom) := inferInstance
  haveI : ((CochainComplex.Plus.ι _).obj (shriekPullPlus n (iZ ≫ jX ≫ c) (𝟙 Z) P m)).IsStrictlyGE m :=
    shriekPullPlus_strictlyGE n (iZ ≫ jX ≫ c) (𝟙 Z) P m
  haveI : QuasiIso ((CochainComplex.Plus.ι _).map (nativeTotalUnitPlus (geom (iZ ≫ jX ≫ c)) n
      (shriekPullPlus n (iZ ≫ jX ≫ c) (𝟙 Z) P m) m)) :=
    nativeTotalUnit_quasiIso (geom (iZ ≫ jX ≫ c)) n _ m
  haveI : QuasiIso (closedPushedUnit n c jX iZ P m).hom :=
    HomologicalComplex.quasiIso_map_of_preservesHomology _ _
  exact quasiIso_comp ((CochainComplex.Plus.ι _).map Φ.hom) (closedPushedUnit n c jX iZ P m).hom

end Closed

end WeilConjectures.CurveTrace.Trace


