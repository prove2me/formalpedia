-- Prove2me | Definitions.hex_72.hex_e2.Def_WeilConjectures_CurveTrace_PerfectDescendedFrameDerivedHeavy
-- name    : WeilConjectures_CurveTrace_PerfectDescendedFrameDerivedHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T10:52:20.071179+00:00
-- url     : https://prove2.me/theorems/72e2223c-deb8-5b31-bc1b-b7aaaa9120de
-- title:
--   A perfect model with Frobenius for the coefficient sheaf over a finite field
-- statement:
--   For $X$ proper, smooth, geometrically integral of relative dimension $1$ over a finite field $k$, a finite frame cover over an open $U$ and $n$ invertible in $k$:
--   - `descendedPerfectComplex`: a perfect complex of $\mathbb Z/n[\operatorname{Aut}M]$-modules, with `descendedPerfectEquiv`, a homotopy equivalence to the descended regular complex; its terms are finite projective.
--   - `descendedPerfectFrobenius p`: the endomorphism induced by the geometric Frobenius ($p$ the characteristic).
--   - `descendedPerfectDerivedIso`: identification with derived global sections of the coefficient sheaf on $X_{\bar k}$. This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Stacks Project, chapter The Trace Formula (chapter PDF compiled 2026-07-14), Theorem 16.1 (tag 03UG), proof, Steps 3 to 7: Galois covering trivializing a finite locally constant sheaf, modules over $\Lambda[G]$ and perfect complexes, p. 20. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_35.hex_51.Thm_WeilConjectures_CurveTrace_FrameShriek_exists_perfect_descended_regular

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # A perfect model with Frobenius for the coefficient sheaf over a finite field -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale HomologicalComplex

namespace WeilConjectures.CurveTrace.FrameShriek

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type} [Field k] [Finite k]
  {X : Scheme.{0}} (c : X ⟶ Spec (.of k))
  [SmoothOfRelativeDimension 1 c] [IsProper c] [GeometricallyIntegral c]
  (U : X.Opens) {L : SmallEtaleAbelianSheaf U.toScheme}
  {M : Type} [AddCommGroup M] [Finite M] (R : FiniteFrameCover L M)
  (n : ℕ) [NeZero n] (hn : (n : k) ≠ 0)

/-- A perfect complex of group-ring modules modelling the descended regular complex. -/
def descendedPerfectComplex : CochainComplex (ModuleCat.{1} (FrameFibreModule.algebra R n)) ℤ :=
  (WeilConjectures.CurveTrace.FrameShriek.exists_perfect_descended_regular c U R n hn).choose

/-- The homotopy equivalence with the descended regular complex. -/
def descendedPerfectEquiv :
    HomotopyEquiv (descendedPerfectComplex c U R n hn) (descendedRegularComplex c U R n) :=
  (WeilConjectures.CurveTrace.FrameShriek.exists_perfect_descended_regular c U R n hn).choose_spec.1.some

theorem descendedPerfect_finite (i : ℤ) : Finite ((descendedPerfectComplex c U R n hn).X i) :=
  (WeilConjectures.CurveTrace.FrameShriek.exists_perfect_descended_regular c U R n hn).choose_spec.2.1 i

theorem descendedPerfect_projective (i : ℤ) :
    Module.Projective (FrameFibreModule.algebra R n) ((descendedPerfectComplex c U R n hn).X i) :=
  (WeilConjectures.CurveTrace.FrameShriek.exists_perfect_descended_regular c U R n hn).choose_spec.2.2.1 i

variable (p : ℕ) [Fact p.Prime] [CharP k p]

/-- The Frobenius endomorphism transported to the perfect model. -/
def descendedPerfectFrobenius : End (descendedPerfectComplex c U R n hn) :=
  (descendedPerfectEquiv c U R n hn).hom ≫
    descendedGroupFrobenius p c (coefficients U R n) n (killed U R n) (action U R n) ≫
      (descendedPerfectEquiv c U R n hn).inv

attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryAb
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

/-- The perfect model identified with derived global sections over the algebraic closure. -/
def descendedPerfectDerivedIso :
    DerivedCategory.Plus.ι.obj (CompactSupportModel.derivedGlobalSections.obj
      (DerivedCategory.Plus.Q.obj (DerivedResolution.singlePlus
        (descendedCoefficient c (coefficients U R n))))) ≅
      DerivedCategory.Q.obj
        (((forget₂ (ModuleCat.{1} (FrameFibreModule.algebra R n)) Ab.{1}).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj (descendedPerfectComplex c U R n hn)) := by
  let e := (forget₂ (ModuleCat.{1} (FrameFibreModule.algebra R n)) Ab.{1}).mapHomotopyEquiv
    (descendedPerfectEquiv c U R n hn)
  let : QuasiIso e.hom := e.quasiIso_hom
  exact Godement.Normalized.groupDerivedIso (geom c)
      (descendedCoefficient c (coefficients U R n)) n
      (descendedCoefficientKilled c (coefficients U R n) n (killed U R n))
      (descendedCoefficientAction c (coefficients U R n) (action U R n)) ≪≫
    (asIso (DerivedCategory.Q.map e.hom)).symm

end WeilConjectures.CurveTrace.FrameShriek


