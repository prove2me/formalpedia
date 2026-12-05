-- Prove2me | Definitions.hex_39.hex_63.Def_WeilConjectures_Etale_FinitePushforwardStalkHeavy1
-- name    : WeilConjectures_Etale_FinitePushforwardStalkHeavy1
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T04:57:44.287161+00:00
-- url     : https://prove2.me/theorems/3963e7c6-8dd8-4634-91d9-acff1b6790c1
-- title:
--   Geometric fibres of a finite morphism are finite
-- statement:
--   For a finite morphism $f:Y\to X$ (universe $u$) and a geometric point $s:\operatorname{Spec}\Omega\to X$ with $\Omega$ algebraically closed, the set of points $t:\operatorname{Spec}\Omega\to Y$ with $f\circ t=s$ is finite (`fibPt_finite`). This heavy companion holds this statement, which the corresponding light bundle leaves aside.
-- source:
--   Standard fact (a finite algebra over a field has finitely many maps to an algebraically closed field); auxiliary lemma. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_33.hex_b3.Thm_WeilConjectures_Etale_exists_point_cover
import Definitions.hex_e2.hex_4e.Def_WeilConjectures_Etale_FinitePushforwardStalk

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Geometric fibres of a finite morphism are finite -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite FiniteFields.Etale

namespace WeilConjectures.Etale

universe u

set_option backward.isDefEq.respectTransparency.types false

variable {X Y : Scheme.{u}} (f : Y ⟶ X) {Ω : Type u} [Field Ω] [IsSepClosed Ω]
  (s : Spec (.of Ω) ⟶ X)

variable {f s}

variable [IsFinite f] [IsAlgClosed Ω]

omit [IsSepClosed Ω] in

theorem fibPt_finite : Finite (FibPt f s) := by
  let V := topEtale X
  exact (exists_point_cover f s V s (Category.comp_id s) (fun _ ↦ (smallEtaleBaseChange f).obj V)
    (fun _ ↦ 𝟙 _) (fun t ↦ fibLift f s s (Category.comp_id s) t)
    (fun t ↦ Category.comp_id _)).1

end WeilConjectures.Etale


