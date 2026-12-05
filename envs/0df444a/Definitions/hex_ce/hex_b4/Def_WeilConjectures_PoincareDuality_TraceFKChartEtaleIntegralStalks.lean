-- Prove2me | Definitions.hex_ce.hex_b4.Def_WeilConjectures_PoincareDuality_TraceFKChartEtaleIntegralStalks
-- name    : WeilConjectures_PoincareDuality_TraceFKChartEtaleIntegralStalks
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T05:09:47.532383+00:00
-- url     : https://prove2.me/theorems/ceb4fbdd-8bed-5589-afa3-28713c9bd446
-- title:
--   Stalks of étale objects over a smooth curve are domains
-- statement:
--   For $X$ an integral smooth curve, the stalks of every scheme étale over $X$ are domains.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_52.hex_2d.Def_WeilConjectures_Etale_GenericLeray

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Stalks of étale objects over a smooth curve are domains -/

noncomputable section

open CategoryTheory AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.PoincareDuality.TraceFK

set_option backward.isDefEq.respectTransparency.types false in

theorem chartEtale_stalk_isDomain {k : Type} [Field k] {X : Scheme.{0}}
    [IsIntegral X] (c : X ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c]
    (V : X.Etale) (v : V.left) : IsDomain (V.left.presheaf.stalk v) := by
  obtain ⟨U, hU, _, B, φ, hφ, hB, e, w, rfl⟩ := exists_chart c V v
  have : IsDomain B := hB
  have : IsIntegral (chart hU φ hφ).left := inferInstanceAs (IsIntegral (Spec B))
  have : Etale e.left := inferInstance
  let m := (e.left.stalkMap w).hom
  let : Algebra (V.left.presheaf.stalk (e.left w)) ((chart hU φ hφ).left.presheaf.stalk w) :=
    m.toAlgebra
  have hflat : Module.FaithfullyFlat (V.left.presheaf.stalk (e.left w))
      ((chart hU φ hφ).left.presheaf.stalk w) :=
    @Module.FaithfullyFlat.of_flat_of_isLocalHom _ _ _ _ _ _ _
      (Flat.stalkMap e.left w) (e.left.toLRSHom.prop w)
  have hm : m.FaithfullyFlat := hflat
  exact hm.injective.isDomain m

end WeilConjectures.PoincareDuality.TraceFK


