-- Prove2me | Definitions.hex_26.hex_71.Def_WeilConjectures_PoincareDuality_TraceFKRelativeAffineStep
-- name    : WeilConjectures_PoincareDuality_TraceFKRelativeAffineStep
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T11:03:28.679189+00:00
-- url     : https://prove2.me/theorems/26712c17-c81f-5f75-a38e-4f42e8a5077e
-- title:
--   Relative affine space by induction: setup
-- statement:
--   Preliminaries for the induction on the dimension of relative affine space.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_45.hex_c0.Def_WeilConjectures_PoincareDuality_TraceFKAffineLineHigher
import Definitions.hex_2a.hex_e8.Def_WeilConjectures_PoincareDuality_TraceFKKummerMapLevels
import Definitions.hex_07.hex_49.Def_WeilConjectures_PoincareDuality_TraceFKLerayNativeLevels
import Definitions.hex_d5.hex_d7.Def_WeilConjectures_PoincareDuality_TraceFKProjectiveLineKummerIso

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Relative affine space by induction: setup -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.ProjLine


namespace WeilConjectures.PoincareDuality.TraceFK

private lemma relativeAffine_fibreDimension_le {X Y : Scheme.{0}}
    (f : X ⟶ Y) (d : ℕ) [SmoothOfRelativeDimension d f] (y : Y) :
    topologicalKrullDim ↥(f.base ⁻¹' {y}) ≤ d := by
  by_cases h : (f.base ⁻¹' {y}).Nonempty
  · exact le_of_eq
      (SmoothOfRelativeDimension.topologicalKrullDim_preimage_singleton_eq f d y h)
  · have : IsEmpty (TopologicalSpace.IrreducibleCloseds ↥(f.base ⁻¹' {y})) :=
      ⟨fun T ↦ by
        obtain ⟨x, _⟩ := T.isIrreducible'.nonempty
        exact h ⟨x.val, x.property⟩⟩
    rw [topologicalKrullDim, Order.krullDim_eq_bot]
    exact bot_le

end WeilConjectures.PoincareDuality.TraceFK


