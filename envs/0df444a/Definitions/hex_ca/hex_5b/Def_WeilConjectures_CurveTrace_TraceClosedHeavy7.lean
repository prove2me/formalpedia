-- Prove2me | Definitions.hex_ca.hex_5b.Def_WeilConjectures_CurveTrace_TraceClosedHeavy7
-- name    : WeilConjectures_CurveTrace_TraceClosedHeavy7
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T07:23:29.310629+00:00
-- url     : https://prove2.me/theorems/ca5b582a-6fa9-5bd3-83f6-d3ea8644c02d
-- title:
--   The compactly supported complex of a closed pushforward
-- statement:
--   Let $\kappa$ be a finite field of characteristic $p$, $c:X\to\operatorname{Spec}\kappa$ proper, $j_X:U\to X$ an open immersion and $i_Z:Z\to U$ a closed immersion with $Z$ proper over $\kappa$; write $X_{\bar\kappa}$, $Z_{\bar\kappa}$ for the base changes and $\sigma$ for the inverse of the arithmetic Frobenius. `closedShriekStrictIso`: the compactly supported complex on $X_{\bar\kappa}$ of $i_{Z*}P$ is the pushforward along $Z_{\bar\kappa}\to X_{\bar\kappa}$ of that of $P$. This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Stacks Project, chapter The Trace Formula (chapter PDF compiled 2026-07-14), Theorem 16.1 (tag 03UG), proof, Steps 1 and 2: additivity of $\mathrm{Tr}(\pi^*_X|R\Gamma_c)$ along $0\to j_!j^{-1}K\to K\to i_*i^{-1}K\to0$ for a closed complement, and the case of dimension $0$, p. 19. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_49.hex_f4.Def_WeilConjectures_CurveTrace_TraceClosedHeavy3
import Definitions.hex_e3.hex_7d.Def_WeilConjectures_CurveTrace_TraceClosedHeavy6

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The compactly supported complex of a closed pushforward -/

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

/-- The compactly supported complex of a closed pushforward as a pushforward. -/
def closedShriekStrictIso :
    shriekPullPlus n c jX (((CoefficientFibre.coefficientPushforward n iZ).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj P) m ≅
      (CoefficientFibre.coefficientPushforward n (closedGeomMap c jX iZ)).mapCochainComplexPlus.obj
        (shriekPullPlus n (iZ ≫ jX ≫ c) (𝟙 Z) P m) :=
  (CochainComplex.Plus.fullyFaithfulι _).preimageIso
    (HomologicalComplex.Hom.isoOfComponents
      (fun q => @asIso _ _ _ _ (closedShriekΦΛc n c jX iZ (P.X q)) (closedShriekΦΛc_isIso n c jX iZ (P.X q)))
      (fun q q' _ => (closedShriekPhiΛ_naturality n (compactGeometricInclusion c jX)
        (closedGeomMap c jX iZ) (closedLift c jX iZ) (closedHatIncl c jX iZ) (closedShriek_S1 c jX iZ) iZ
        (compactGeometricProjection c jX) (closedHatProj c jX iZ) (closedLift_isPullback c jX iZ)
        (P.d q q')).symm))

end Closed

end WeilConjectures.CurveTrace.Trace


