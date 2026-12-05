-- Prove2me | Definitions.hex_d9.hex_a5.Def_WeilConjectures_PoincareDuality_TraceFKChartComponentGeometry
-- name    : WeilConjectures_PoincareDuality_TraceFKChartComponentGeometry
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T00:31:11.413344+00:00
-- url     : https://prove2.me/theorems/d9a5ca6a-e46c-4dd9-b5fb-d14939098600
-- title:
--   Connected components of a finite cover
-- statement:
--   Connected components of a noetherian scheme finite over an affine are affine, finite over it, and integral when the local rings are domains.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_e3.hex_33.Def_WeilConjectures_CurveTrace_PerfectComponentsGeometry
import Definitions.hex_ca.hex_8f.Def_WeilConjectures_Etale_CurveCdReduced

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Connected components of a finite cover -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open WeilConjectures.CurveTrace.ParallelComponents (componentOpen componentOpen_clopen componentOpen_connected)

namespace WeilConjectures.PoincareDuality.TraceFK

variable {W V : Scheme.{0}} [IsNoetherian W]

set_option backward.isDefEq.respectTransparency.types false in

theorem chartComponent_finite (i : _root_.ConnectedComponents W) :
    IsFinite (componentOpen i).ι := by
  have h : IsClosed (Set.range (componentOpen i).ι) := by
    rw [Scheme.Opens.range_ι]
    exact (componentOpen_clopen i).1
  have : IsClosedImmersion (componentOpen i).ι := IsClosedImmersion.of_isPreimmersion _ h
  infer_instance

set_option backward.isDefEq.respectTransparency.types false in

theorem chartComponent_isAffine (f : W ⟶ V) [IsFinite f] [IsAffine V]
    (i : _root_.ConnectedComponents W) :
    IsAffine (componentOpen i).toScheme := by
  have : IsFinite (componentOpen i).ι := chartComponent_finite i
  let g := (componentOpen i).ι ≫ f
  have : IsFinite g := inferInstanceAs (IsFinite ((componentOpen i).ι ≫ f))
  exact isAffine_of_isAffineHom g

theorem chartComponent_isIntegral (h : ∀ x : W, IsDomain (W.presheaf.stalk x))
    (i : _root_.ConnectedComponents W) :
    IsIntegral (componentOpen i).toScheme :=
  WeilConjectures.Etale.CurveCd.isIntegral_of_isConnected h (componentOpen i)
    (componentOpen_connected i)

end WeilConjectures.PoincareDuality.TraceFK


