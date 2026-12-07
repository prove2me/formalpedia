-- Prove2me | Definitions.hex_03.hex_79.Def_WeilConjectures_TraceFormula_NoetherCountField
-- name    : WeilConjectures_TraceFormula_NoetherCountField
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T18:04:53.695902+00:00
-- url     : https://prove2.me/theorems/03798d7d-0957-515a-8a72-bb39f1ef782b
-- title:
--   Points over a subfield and fixed points of an endomorphism
-- statement:
--   Let $k$ be a field, $K$ a field over $k$ with an endomorphism $\varphi$, and $E$ a finite field extension of $k$ embedded in $K$. `PointsOver c E` are the $E$-valued points of a $k$-scheme and `FixedPointsOver φ c` the $K$-points fixed by $\varphi$; `pointsToFixed` maps the former to the latter.
-- source:
--   Auxiliary material of this formalization (point counting), with no single counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_2f.hex_92.Def_AlgebraicGeometry_NeronModelPropertyBundleCarrier
import Definitions.hex_34.hex_9c.Def_WeilConjectures_TraceFormula_NoetherFixedDescent

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Points over a subfield and fixed points of an endomorphism -/

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace WeilConjectures.TraceFormula.Noether

set_option backward.isDefEq.respectTransparency.types false

variable {k K E : Type} [Field k] [Field K] [Field E] [Algebra k K] [Algebra k E]
  (φ : K →+* K) (j : E →+* K) (hjk : ∀ a : k, j (algebraMap k E a) = algebraMap k K a)
  (hj : ∀ a, φ (j a) = j a) {X : Scheme.{0}} (c : X ⟶ Spec (.of k))

abbrev PointsOver (F : Type) [Field F] [Algebra k F] : Type :=
  {y : Spec (.of F) ⟶ X // y ≫ c = Spec.map (CommRingCat.ofHom (algebraMap k F))}

abbrev FixedPointsOver : Type :=
  {x : Spec (.of K) ⟶ X //
    x ≫ c = Spec.map (CommRingCat.ofHom (algebraMap k K)) ∧
      Spec.map (CommRingCat.ofHom φ) ≫ x = x}

include hjk in
lemma spec_j_comp_algebraMap :
    Spec.map (CommRingCat.ofHom j) ≫ Spec.map (CommRingCat.ofHom (algebraMap k E)) =
      Spec.map (CommRingCat.ofHom (algebraMap k K)) := by
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  exact RingHom.ext hjk

def pointsToFixed : PointsOver c E → FixedPointsOver φ c := fun y ↦
  ⟨Spec.map (CommRingCat.ofHom j) ≫ y.1, by
    rw [Category.assoc, y.2, spec_j_comp_algebraMap j hjk], by
    rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 3
    exact RingHom.ext hj⟩

lemma pointsToFixed_coe (y : PointsOver c E) :
    (pointsToFixed φ j hjk hj c y).1 = Spec.map (CommRingCat.ofHom j) ≫ y.1 := rfl

end WeilConjectures.TraceFormula.Noether


