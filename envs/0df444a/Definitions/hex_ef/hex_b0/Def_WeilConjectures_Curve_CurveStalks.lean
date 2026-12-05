-- Prove2me | Definitions.hex_ef.hex_b0.Def_WeilConjectures_Curve_CurveStalks
-- name    : WeilConjectures_Curve_CurveStalks
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-01T21:02:40.838871+00:00
-- url     : https://prove2.me/theorems/efb08ce2-57eb-5d50-85f5-4b19a33ca5ee
-- title:
--   Local rings at closed points of a smooth curve are discrete valuation rings
-- statement:
--   Let $k$ be a field.
--
--   - `isDVR_stalk`: if $C$ is an integral scheme, smooth of relative dimension $1$ over $k$, and $x\in C$ is a closed point, the local ring $\mathcal O_{C,x}$ is a discrete valuation ring.
--   - `isDVR_localization_of_smooth`: the same for a domain $A$ with $\operatorname{Spec}A$ smooth of relative dimension $1$ over $k$ and a maximal ideal $\mathfrak p$: $A_{\mathfrak p}$ is a discrete valuation ring.
-- source:
--   Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 119.7 (tag 00PD): a regular local ring of dimension 1 is a discrete valuation ring, p. 285. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_1a.hex_70.Def_WeilConjectures_Curve_EtaleAlgebra
import Theorems.hex_df.hex_0f.Thm_AlgebraicGeometry_SmoothOfRelativeDimension_isDiscreteValuationRing_stalk_of_isClosed

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Local rings at closed points of a smooth curve are discrete valuation rings -/

open CategoryTheory AlgebraicGeometry

namespace WeilConjectures.Curve

set_option backward.isDefEq.respectTransparency.types false

universe u

theorem isDVR_stalk {k : Type u} [Field k] {C : Scheme.{u}} (c : C ⟶ Spec (CommRingCat.of k))
    [IsIntegral C] [SmoothOfRelativeDimension 1 c] (x : C) (hx : IsClosed ({x} : Set C)) :
    IsDiscreteValuationRing (C.presheaf.stalk x) :=

  AlgebraicGeometry.SmoothOfRelativeDimension.isDiscreteValuationRing_stalk_of_isClosed c x hx

theorem isDVR_localization_of_smooth {k : Type u} [Field k] {A : CommRingCat.{u}} [IsDomain A]
    (φ : Spec A ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 1 φ] (p : Ideal A)
    [p.IsMaximal] : IsDiscreteValuationRing (Localization.AtPrime p) := by
  let x : Spec A := ⟨p, inferInstance⟩
  have hx : IsClosed ({x} : Set (Spec A)) :=
    (PrimeSpectrum.isClosed_singleton_iff_isMaximal x).2 inferInstance
  have := isDVR_stalk φ x hx
  let : Algebra A ((Spec A).presheaf.stalk x) := StructureSheaf.stalkAlgebra A x
  have : IsLocalization.AtPrime ((Spec A).presheaf.stalk x) p :=
    StructureSheaf.IsLocalization.to_stalk A x
  let e := IsLocalization.algEquiv p.primeCompl ((Spec A).presheaf.stalk x)
    (Localization.AtPrime p)
  exact IsDiscreteValuationRing.RingEquivClass.isDiscreteValuationRing e

end WeilConjectures.Curve


