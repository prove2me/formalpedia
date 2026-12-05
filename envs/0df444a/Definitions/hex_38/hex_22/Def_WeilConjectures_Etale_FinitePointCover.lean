-- Prove2me | Definitions.hex_38.hex_22.Def_WeilConjectures_Etale_FinitePointCover
-- name    : WeilConjectures_Etale_FinitePointCover
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-01T15:13:40.560975+00:00
-- url     : https://prove2.me/theorems/3822220e-2417-57ca-81e4-b1f4f9cefd62
-- title:
--   Geometric points of a fibre and their lifts to base-changed étale neighbourhoods
-- statement:
--   For $f:Y\to X$ (universe $u$) and $s:\operatorname{Spec}\Omega\to X$ with $\Omega$ a field:
--   - `FibPt f s`: the set of $t:\operatorname{Spec}\Omega\to Y$ with $f\circ t=s$ (points of the fibre over $s$);
--   - `fibLift`: given an étale $X$-scheme $V$ and a lift $l$ of $s$ to $V$, the induced point $(l,t)$ of $V\times_XY$; its two projections are $l$ and $t$.
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_a0.hex_19.Def_WeilConjectures_Etale_FiniteGeometricPoints
import Definitions.hex_92.hex_26.Def_WeilConjectures_Etale_FinitePushforward

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Geometric points of a fibre and their lifts to base-changed étale neighbourhoods -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TensorProduct FiniteFields.Etale

namespace WeilConjectures.Etale

universe u

set_option backward.isDefEq.respectTransparency.types false

variable {X Y : Scheme.{u}} (f : Y ⟶ X) {Ω : Type u} [Field Ω] (s : Spec (.of Ω) ⟶ X)

/-- The `Ω`-points of `Y` over the geometric point `s` of `X`. -/
def FibPt := {t : Spec (.of Ω) ⟶ Y // t ≫ f = s}

/-- The point `(l, t)` of the base change `V ×_X Y`. -/
def fibLift {V : X.Etale} (l : Spec (.of Ω) ⟶ V.left) (hl : l ≫ V.hom = s) (t : FibPt f s) :
    Spec (.of Ω) ⟶ ((smallEtaleBaseChange f).obj V).left :=
  (pullback.lift l t.1 (by rw [hl, t.2]) : Spec (.of Ω) ⟶ pullback V.hom f)

@[reassoc (attr := simp)]
lemma fibLift_fst {V : X.Etale} (l : Spec (.of Ω) ⟶ V.left) (hl : l ≫ V.hom = s)
    (t : FibPt f s) : fibLift f s l hl t ≫ pullback.fst V.hom f = l :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
lemma fibLift_snd {V : X.Etale} (l : Spec (.of Ω) ⟶ V.left) (hl : l ≫ V.hom = s)
    (t : FibPt f s) : fibLift f s l hl t ≫ pullback.snd V.hom f = t.1 :=
  pullback.lift_snd _ _ _

variable [IsFinite f]

end WeilConjectures.Etale


