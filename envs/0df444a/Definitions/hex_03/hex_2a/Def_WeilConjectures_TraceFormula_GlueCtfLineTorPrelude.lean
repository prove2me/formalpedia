-- Prove2me | Definitions.hex_03.hex_2a.Def_WeilConjectures_TraceFormula_GlueCtfLineTorPrelude
-- name    : WeilConjectures_TraceFormula_GlueCtfLineTorPrelude
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T07:34:18.696916+00:00
-- url     : https://prove2.me/theorems/032a98bb-0dbc-5697-be95-c4636a0e3a6f
-- title:
--   A Tor-amplitude condition
-- statement:
--   `TorLower K a`: for every bound $c$ with $K\le c$ and every $\mathbb Z/n$-module $N$, the Tor test complex of $K$ with $N$ is exact in degrees $<a$.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_d7.hex_eb.Def_WeilConjectures_TraceFormula_GlueCtfLineDevissage

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # A Tor-amplitude condition -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale ZeroObject Opposite
open WeilConjectures.Etale
namespace WeilConjectures.TraceFormula.Glue
open WeilConjectures.CurveTrace WeilConjectures.CurveTrace.Trace WeilConjectures.ProjLine
open CoefficientComplex CoefficientComplex.Coefficients CompactFrobenius FrameClass.DerivedLocal
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable (n : ℕ) [NeZero n]
attribute [local instance] WeilConjectures.CurveTrace.CoefficientComplex.Coefficients.hasDerivedCategorySheaves
attribute [local instance] WeilConjectures.Etale.hasDerivedCategoryModuleCat
local instance pointSheafFiber_additive {Y : Scheme.{0}}
    (Φ : GrothendieckTopology.Point.{0} (smallEtaleSiteTopology Y)) :
    (Φ.sheafFiber (A := ModuleCat.{1} (ZMod n))).Additive :=
  Functor.additive_of_preserves_binary_products _

/-- The Tor test complex of `K` against every module is exact below degree `a`. -/
def TorLower (K : DerivedCategory (ModuleCat.{1} (ZMod n))) (a : ℤ) : Prop :=
  ∀ (c : ℤ) [K.IsLE c] (N : ModuleCat.{1} (ZMod n)) (q : ℤ), q < a →
    (ProjectiveCoeff.Tor.moduleTensorTest K c N).ExactAt q

end WeilConjectures.TraceFormula.Glue


