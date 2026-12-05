-- Prove2me | Definitions.hex_ea.hex_6a.Def_WeilConjectures_PoincareDuality_TraceFKLerayForgetCoefficients
-- name    : WeilConjectures_PoincareDuality_TraceFKLerayForgetCoefficients
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T08:06:33.824842+00:00
-- url     : https://prove2.me/theorems/ea6af89d-cf17-5f8e-bfc5-60b0a6336953
-- title:
--   Forgetting coefficients in compactly supported pushforward
-- statement:
--   Here `lerayShriekAb j p` $=Rp_*\circ j_!$ is compactly supported pushforward along an open $j:X\to P$ followed by $p:P\to S$, and `constantLevelComplex ℓ X` the system of constant sheaves $\Lambda_\nu=\mathbb Z/\ell^{\nu+1}$ in degree 0. Forgetting $\mathbb Z/n$-coefficients commutes with $j_!$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_28.hex_11.Def_WeilConjectures_PoincareDuality_TraceFKLerayCompactificationGraph

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Forgetting coefficients in compactly supported pushforward -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.TraceFormula.Glue
open WeilConjectures.CurveTrace WeilConjectures.CurveTrace.Trace
open CoefficientComplex CoefficientComplex.Coefficients CompactFrobenius FrameClass.DerivedLocal
open WeilConjectures.TraceFormula.Additivity (mapPlus)
open WeilConjectures.TraceFormula.Proj (derivedPush)

namespace WeilConjectures.PoincareDuality.TraceFK

attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves
attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

local instance instPreservesFiniteLimitsSmallEtaleAbelianSheafShriek {X P : Scheme.{0}} (j : X ⟶ P) [IsOpenImmersion j] :
    PreservesFiniteLimits (shriek j) := RfShriek.preservesFiniteLimits_shriek j

/-- `Rp_* ∘ j_!` on bounded-below derived categories of abelian étale sheaves. -/
abbrev lerayShriekAb {X P S : Scheme.{0}} (j : X ⟶ P) [IsOpenImmersion j] (p : P ⟶ S) :
    DerivedCategory.Plus (SmallEtaleAbelianSheaf X) ⥤
      DerivedCategory.Plus (SmallEtaleAbelianSheaf S) :=
  mapPlus (shriek j) ⋙ derivedPush p

/-- Forgetting coefficients, on derived categories. -/
private abbrev forgetD (X : Scheme.{0}) (n : ℕ) :=
  exactDerivedPlusFunctor (forgetFunctor X n)

set_option backward.isDefEq.respectTransparency.types false in

/-- Forgetting coefficients commutes with extension by zero. -/
def forgetLerayOpenShriekIso (n : ℕ) {X P : Scheme.{0}} (j : X ⟶ P) [IsOpenImmersion j]
    (E : DerivedCategory.Plus (Sheaves X n)) :
    (forgetD P n).obj ((nativeDerivedShriekPlus j n).obj E) ≅
      (mapPlus (shriek j)).obj ((forgetD X n).obj E) :=
  DerivedCategory.Plus.ι.preimageIso <|
    (exactDerivedPlusFactors (forgetFunctor P n)).app _ ≪≫
    (forgetFunctor P n).mapDerivedCategory.mapIso ((nativeDerivedShriekPlusFactors j n).app E) ≪≫
    (derivedCompIso (nativeShriek j n) (forgetFunctor P n)).app E.obj ≪≫
    (derivedNatIso (nativeShriekForgetIso j n)).app E.obj ≪≫
    (derivedCompIso (forgetFunctor X n) (shriek j)).symm.app E.obj ≪≫
    (shriek j).mapDerivedCategory.mapIso ((exactDerivedPlusFactors (forgetFunctor X n)).symm.app E)

end WeilConjectures.PoincareDuality.TraceFK


