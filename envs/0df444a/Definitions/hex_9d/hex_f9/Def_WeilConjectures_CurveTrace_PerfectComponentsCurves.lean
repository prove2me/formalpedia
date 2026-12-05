-- Prove2me | Definitions.hex_9d.hex_f9.Def_WeilConjectures_CurveTrace_PerfectComponentsCurves
-- name    : WeilConjectures_CurveTrace_PerfectComponentsCurves
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T23:11:34.571055+00:00
-- url     : https://prove2.me/theorems/9df96f97-3351-5981-98e1-53c1b98dc3c1
-- title:
--   Connected components of a geometric frame cover of a curve
-- statement:
--   For a smooth quasi-compact curve $c$ over $k$ and a finite frame cover $R$: `frameComponentStructure c R i`: a connected component of $P_{\bar k}$ mapping to $\operatorname{Spec}\bar k$; it is smooth of relative dimension $1$ and integral.
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_c2.hex_74.Def_WeilConjectures_CurveTrace_PerfectComponentsFrame

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Connected components of a geometric frame cover of a curve -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
namespace WeilConjectures.CurveTrace.ParallelComponents

variable {k : Type} [Field k] {X : Scheme.{0}}
  (c : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c] [QuasiCompact c]
  {L : SmallEtaleAbelianSheaf X} {M : Type} [AddCommGroup M] (R : FiniteFrameCover L M)

local instance perfectParallelComponentsCurvesIsNoetherian : IsNoetherian (geom (frameStructure c R)) := geometricFrameNoetherian c R

/-- The structure map of a connected component of the geometric frame cover. -/
abbrev frameComponentStructure (i : _root_.ConnectedComponents (geom (frameStructure c R))) :=
  (componentOpen i).ι ≫ geomToSpec (frameStructure c R)

theorem frameComponent_smooth (i : _root_.ConnectedComponents (geom (frameStructure c R))) :
    SmoothOfRelativeDimension 1 (frameComponentStructure c R i) := by
  have : AlgebraicGeometry.Etale R.P.hom := R.etale
  have : SmoothOfRelativeDimension 1 (frameStructure c R) :=
    inferInstanceAs (SmoothOfRelativeDimension (0 + 1) (R.P.hom ≫ c))
  have : SmoothOfRelativeDimension 1 (geomToSpec (frameStructure c R)) := inferInstance
  exact inferInstanceAs (SmoothOfRelativeDimension (0 + 1) (frameComponentStructure c R i))

theorem frameComponent_integral (i : _root_.ConnectedComponents (geom (frameStructure c R))) :
    IsIntegral (componentOpen i).toScheme := by
  have : ConnectedSpace (componentOpen i).toScheme :=
    Subtype.connectedSpace (componentOpen_connected i)
  have := frameComponent_smooth c R i
  exact integral_of_connected_smooth_curve (frameComponentStructure c R i)

variable [IsSeparated c]

end WeilConjectures.CurveTrace.ParallelComponents


