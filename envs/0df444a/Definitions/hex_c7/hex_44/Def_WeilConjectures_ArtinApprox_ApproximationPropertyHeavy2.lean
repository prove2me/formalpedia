-- Prove2me | Definitions.hex_c7.hex_44.Def_WeilConjectures_ArtinApprox_ApproximationPropertyHeavy2
-- name    : WeilConjectures_ArtinApprox_ApproximationPropertyHeavy2
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T19:24:55.290608+00:00
-- url     : https://prove2.me/theorems/c744281f-bd4c-5450-b123-17e91d7d693b
-- title:
--   The two forms of the core approximation property agree
-- statement:
--   For a field $K$ and $n\in\mathbb N$, `T_K K n ↔ T_K' K n`: approximation for solutions with zero constant term is equivalent to approximation for arbitrary solutions.
--
--   **Formalization Note.** Companion file of `WeilConjectures_ArtinApprox_ApproximationProperty`: it holds the results of that file whose proofs use separately published theorems (imported as statements), so that the main file stays free of them.
-- source:
--   Auxiliary material of this formalization (Artin approximation), with no single counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib.Algebra.Category.Ring.Colimits
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.CommAlgCat.FiniteType
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.Algebra.Category.Ring.FinitePresentation
import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
import Mathlib.CategoryTheory.Filtered.Basic
import Mathlib.CategoryTheory.Limits.Connected
import Mathlib.CategoryTheory.Limits.MorphismProperty
import Mathlib.CategoryTheory.MorphismProperty.Ind
import Mathlib.RingTheory.Etale.Basic
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RingHom.Etale
import Mathlib.RingTheory.Smooth.NoetherianDescent
import Mathlib.RingTheory.Smooth.StandardSmoothOfFree
import Mathlib.RingTheory.TensorProduct.Quotient
import Definitions.hex_23.hex_a2.Def_FiniteFields_Etale_AlgebraicHenselization
import Definitions.hex_3d.hex_39.Def_FiniteFields_Etale_IndEtale
import Definitions.hex_25.hex_8c.Def_WeilConjectures_Etale_HenselizationPair
import Theorems.hex_bb.hex_ba.Thm_WeilConjectures_ArtinApprox_T_K_prime_of_T_K
import Definitions.hex_98.hex_46.Def_WeilConjectures_ArtinApprox_ApproximationProperty

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The two forms of the core approximation property agree -/

noncomputable section

namespace WeilConjectures.ArtinApprox

open IsLocalRing MvPolynomial

universe u v

section Core

variable (K : Type u) [Field K]

variable {K}

theorem T_K_iff_T_K' {n : ℕ} : T_K K n ↔ T_K' K n :=
  ⟨WeilConjectures.ArtinApprox.T_K_prime_of_T_K, T_K.of_T_K'⟩

end Core

end WeilConjectures.ArtinApprox


