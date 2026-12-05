-- Prove2me | Definitions.hex_ce.hex_22.Def_WeilConjectures_CurveTrace_TraceCurveComponentSplit
-- name    : WeilConjectures_CurveTrace_TraceCurveComponentSplit
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T03:30:20.478171+00:00
-- url     : https://prove2.me/theorems/ce2223fd-7441-5287-8bed-62d51385d6c9
-- title:
--   Components of a sheaf of $\mathbb Z/n$-modules
-- statement:
--   `nativeComponentSheaf Y n F i`: for $Y$ noetherian and a connected component $i$ with inclusion $\iota_i$, the sheaf $\iota_{i!}\iota_i^{*}F$ of $\mathbb Z/n$-modules.
--
--   **Formalization Note.** This bundle carries a local limit `set_option maxHeartbeats 400000`.
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_9d.hex_f9.Def_WeilConjectures_CurveTrace_PerfectComponentsCurves
import Definitions.hex_93.hex_2e.Def_WeilConjectures_CurveTrace_PerfectComponentsDisjointSheaves
import Definitions.hex_18.hex_04.Def_WeilConjectures_CurveTrace_PerfectFiniteTorComplexNativeShriek
import Definitions.hex_7a.hex_35.Def_WeilConjectures_CurveTrace_TraceDerivedDescent
import Definitions.hex_4e.hex_7d.Def_WeilConjectures_Etale_ShriekFiniteEtale

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Components of a sheaf of $\mathbb Z/n$-modules -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.CurveTrace
open WeilConjectures.CurveTrace.ParallelComponents
open WeilConjectures.CurveTrace.ParallelComponents.Coproduct
open WeilConjectures.CurveTrace.CoefficientComplex
open WeilConjectures.CurveTrace.CoefficientComplex.Coefficients
open WeilConjectures.CurveTrace.FrameClass.DerivedLocal

namespace WeilConjectures.CurveTrace.Trace.Curve
set_option Elab.async false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

local instance splitNativeBiproducts (Y : Scheme.{0}) (n : ℕ) : HasFiniteBiproducts (Sheaves Y n) :=
  Abelian.hasFiniteBiproducts

section General
variable (Y : Scheme.{0}) [IsNoetherian Y] (n : ℕ)

/-- The extension by zero of the restriction of a sheaf to a connected component. -/
abbrev nativeComponentSheaf (F : Sheaves Y n) (i : Index Y) : Sheaves Y n :=
  (nativeShriek (inclusion Y i) n).obj ((coefficientPullback n (inclusion Y i)).obj F)

end General

section GeometricCurve
variable {k : Type} [Field k] [Finite k] {X : Scheme.{0}}
  (c : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c] [IsProper c]

private theorem split_geometric_noetherian : IsNoetherian (geom c) := by
  have : IsLocallyNoetherian (geom c) := LocallyOfFiniteType.isLocallyNoetherian (geomToSpec c)
  have : CompactSpace (geom c) := compactSpace_of_isProper (geomToSpec c)
  exact ⟨⟩
local instance splitGeometricNoetherian : IsNoetherian (geom c) := split_geometric_noetherian c

end GeometricCurve
end WeilConjectures.CurveTrace.Trace.Curve


