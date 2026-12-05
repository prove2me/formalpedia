-- Prove2me | Definitions.hex_a7.hex_97.Def_WeilConjectures_ArtinApprox_AlgPSCompletion
-- name    : WeilConjectures_ArtinApprox_AlgPSCompletion
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T06:14:18.227217+00:00
-- url     : https://prove2.me/theorems/a797df08-e05c-55b1-9f0d-a63a6838c17c
-- title:
--   The ideal $(x)$ of $K[[x]]$ and completeness
-- statement:
--   `spanX K n` is the ideal $(x_1,\dots,x_n)$ of $K[[x]]$; it is the maximal ideal, $K[[x]]$ is $(x)$-adically complete (instance `isAdicComplete_spanX`), and two series congruent modulo every $(x)^k$ are equal. The file also records that the evaluation maps of an adic completion commute with the projections.
--
--   **Formalization Note.** This file uses the separately published statement `MvPowerSeries.mem_pow_span_X_of_coeff_eq_zero` (imported as a statement).
-- source:
--   Auxiliary result of this formalization, with no specific counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_74.hex_fc.Def_WeilConjectures_ArtinApprox_AlgPS
import Theorems.hex_24.hex_f7.Thm_MvPowerSeries_mem_pow_span_X_of_coeff_eq_zero

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The ideal $(x)$ of $K[[x]]$ and completeness -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open IsLocalRing MvPolynomial

namespace WeilConjectures.ArtinApprox

universe u

theorem factorPow_evalₐ {R : Type*} [CommRing R] (I : Ideal R) {m k : ℕ} (hle : m ≤ k)
    (z : AdicCompletion I R) :
    Ideal.Quotient.factorPow I hle (AdicCompletion.evalₐ I k z) = AdicCompletion.evalₐ I m z := by
  obtain ⟨x, rfl⟩ := AdicCompletion.mk_surjective I R z
  rw [AdicCompletion.evalₐ_mk, AdicCompletion.evalₐ_mk, Ideal.Quotient.factor_mk,
    AdicCompletion.Ideal.mk_eq_mk I hle]

variable (K : Type u) [Field K] (n : ℕ)

/-- The ideal `(x₁, …, x_n)` of `K[[x]]`. -/
abbrev spanX : Ideal (MvPowerSeries (Fin n) K) :=
  Ideal.span (Set.range (MvPowerSeries.X : Fin n → MvPowerSeries (Fin n) K))

theorem maximalIdeal_mvPowerSeries_eq_spanX :
    maximalIdeal (MvPowerSeries (Fin n) K) = spanX K n := by
  ext f
  rw [mem_maximalIdeal_mvPowerSeries_iff]
  constructor
  · intro h
    have := MvPowerSeries.mem_pow_span_X_of_coeff_eq_zero 1 f fun d hd ↦ by
      rw [Nat.lt_one_iff, Finsupp.degree_eq_zero_iff] at hd
      subst hd
      simpa using h
    rwa [pow_one] at this
  · intro h
    have h1 : f ∈ spanX K n ^ 1 := by rwa [pow_one]
    have := pow_span_X_le_vanishBelow 1 h1 0 (by simp)
    simpa using this

/-- `K[[x]]` is `(x)`-adically complete. Registered as an instance. -/
instance isAdicComplete_spanX : IsAdicComplete (spanX K n) (MvPowerSeries (Fin n) K) := by
  have := MvPowerSeries.isAdicComplete_maximalIdeal (σ := Fin n) (R := K)
  rwa [maximalIdeal_mvPowerSeries_eq_spanX] at this

theorem eq_of_forall_sub_mem_pow {f g : MvPowerSeries (Fin n) K}
    (h : ∀ k, f - g ∈ spanX K n ^ k) : f = g := by
  rw [← sub_eq_zero]
  ext d
  have := pow_span_X_le_vanishBelow (d.degree + 1) (h _) d (Nat.lt_succ_self _)
  simpa using this

variable {K n}

end WeilConjectures.ArtinApprox


