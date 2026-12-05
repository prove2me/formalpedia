-- Prove2me | Definitions.hex_05.hex_5e.Def_WeilConjectures_ArtinApprox_ReductionMain
-- name    : WeilConjectures_ArtinApprox_ReductionMain
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T06:57:01.065288+00:00
-- url     : https://prove2.me/theorems/055e5eb3-d023-5a60-b647-656c06ca07cb
-- title:
--   Finite separable field extensions are étale
-- statement:
--   The file proves: a finite separable extension $K_1/K$ is étale.
-- source:
--   Stacks Project, chapter Commutative Algebra (chapter PDF compiled 2026-07-14), Lemma 143.4 (tag 00U3), p. 384. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_63.hex_76.Def_WeilConjectures_ArtinApprox_ReductionPoint

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Finite separable field extensions are étale -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open IsLocalRing MvPolynomial
open WeilConjectures.Etale.Henselization

namespace WeilConjectures.ArtinApprox

universe u

variable {K : Type u} [Field K]

theorem etale_of_isSeparable (K₁ : Type u) [Field K₁] [Algebra K K₁] [Module.Finite K K₁]
    [Algebra.IsSeparable K K₁] : Algebra.Etale K K₁ := by
  have : Algebra.FormallyEtale K K₁ := Algebra.FormallyEtale.of_isSeparable K K₁
  exact ⟨inferInstance, Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩

end WeilConjectures.ArtinApprox


