-- Prove2me | Definitions.hex_32.hex_9a.Def_WeilConjectures_ArtinApprox_ReductionCauchyHeavy2
-- name    : WeilConjectures_ArtinApprox_ReductionCauchyHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-01T21:02:29.732248+00:00
-- url     : https://prove2.me/theorems/329ad39f-5840-5025-8a4d-b43d2d18e808
-- title:
--   Congruent arguments give congruent values
-- statement:
--   If $x_j-y_j\in J$ for all $j$, then $p(x)-p(y)\in J$ for every polynomial $p$.
--
--   **Formalization Note.** This file uses the separately published statement `WeilConjectures.ArtinApprox.sub_mem_of_forall_X` (imported as a statement).
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_34.hex_d3.Thm_WeilConjectures_ArtinApprox_sub_mem_of_forall_X
import Definitions.hex_e7.hex_f0.Def_WeilConjectures_ArtinApprox_ReductionCauchy

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Congruent arguments give congruent values -/

noncomputable section

open MvPolynomial IsLocalRing

namespace WeilConjectures.ArtinApprox

universe u v w

section Def

variable {A : Type u} [CommRing A]

theorem aeval_sub_mem {σ : Type w} {J : Ideal A} {x y : σ → A} (h : ∀ j, x j - y j ∈ J)
    (p : MvPolynomial σ A) : aeval x p - aeval y p ∈ J :=
  sub_mem_of_forall_X (aeval x) (aeval y) J (fun j ↦ by simpa using h j) p

end Def

end WeilConjectures.ArtinApprox


