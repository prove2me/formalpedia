-- Prove2me | Definitions.hex_bd.hex_f6.Def_RNotes_Upstream_RRThetaForms
-- name    : RNotes_Upstream_RRThetaForms
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T08:15:25.122972+00:00
-- url     : https://prove2.me/theorems/bdf63a65-1469-5c3d-a43f-b5942f2ce190
-- title:
--   Lost Notebook formalization support module Upstream.RRThetaForms
-- statement:
--   Support module `RNotes.Upstream.RRThetaForms` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 9 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.Upstream.RRThetaForms of the rnote repository at 70aab5fc.

import Definitions.hex_91.hex_13.Def_RNotes_Upstream_RogersRamanujan
import Definitions.hex_75.hex_0e.Def_RNotes_Upstream_RogersRamanujanSecond
import Definitions.hex_c5.hex_dd.Def_RNotesQseries_Chapter07_RRStep5
import Definitions.hex_b3.hex_a3.Def_RNotesQseries_Chapter07_RRStep5H

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Rogers-Ramanujan theta series forms

This file bridges the qseries_formalization dependency's theta series forms
of the Rogers-Ramanujan identities to RNotes' G and H functions.

The dependency proves:
  - G(q) * (q;q)_∞ = ∑'_{j:ℤ} (-1)^j * q^(j(5j+1)/2)
  - H(q) * (q;q)_∞ = ∑'_{j:ℤ} (-1)^j * q^(j(5j+3)/2)

These theta series forms are the foundation for proving the forty
bilinear identities in Chapter 8.
-/

namespace RNotes.Upstream

open Complex
open scoped Topology

open RNotesQseries.PartII.Ch07
open RNotesQseries.PartI.Ch04

/--
The theta series appearing in the first Rogers-Ramanujan identity:
  θ₁(q) = ∑'_{j:ℤ} (-1)^j * q^(j(5j+1)/2)

This equals G(q) * (q;q)_∞ by the first RR identity.
-/
noncomputable def theta1 (q : ℂ) : ℂ :=
  ∑' j : ℤ, (-1 : ℂ) ^ j * q ^ (j * (5 * j + 1) / 2)

/--
The theta series appearing in the second Rogers-Ramanujan identity:
  θ₂(q) = ∑'_{j:ℤ} (-1)^j * q^(j(5j+3)/2)

This equals H(q) * (q;q)_∞ by the second RR identity.
-/
noncomputable def theta2 (q : ℂ) : ℂ :=
  ∑' j : ℤ, (-1 : ℂ) ^ j * q ^ (j * (5 * j + 3) / 2)

/--
First Rogers-Ramanujan identity in theta series form:
  G(q) * (q;q)_∞ = θ₁(q)
-/
theorem G_mul_euler_eq_theta1 (q : ℂ) (hq : ‖q‖ < 1) :
    rogersRamanujanFirstSeries q * RNotes.eulerFunction q = theta1 q := by
  have h := rrJInf_one_mul_eulerPentagonal_eq q hq
  unfold rogersRamanujanFirstSeries theta1
  unfold RNotes.eulerFunction
  rw [← eulerPentagonalInfiniteProduct_eq_qPochhammer]
  exact h

/--
Second Rogers-Ramanujan identity in theta series form:
  H(q) * (q;q)_∞ = θ₂(q)
-/
theorem H_mul_euler_eq_theta2 (q : ℂ) (hq : ‖q‖ < 1) :
    rogersRamanujanSecondSeries q * RNotes.eulerFunction q = theta2 q := by
  have h := RNotesQseries.PartII.Ch07.rrJInf_q_mul_eulerPentagonal_eq q hq
  unfold rogersRamanujanSecondSeries theta2
  unfold RNotes.eulerFunction
  rw [← eulerPentagonalInfiniteProduct_eq_qPochhammer]
  exact h

/--
The Euler function is nonzero for |q| < 1.
-/
theorem eulerFunction_ne_zero (q : ℂ) (hq : ‖q‖ < 1) :
    RNotes.eulerFunction q ≠ 0 := by
  unfold RNotes.eulerFunction
  apply qPochhammerInfinity_ne_zero q q hq
  intro n
  unfold qPochhammerFactor
  intro h
  simp [sub_eq_zero] at h
  have hq_pow : ‖q ^ (n + 1)‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by
      have : n + 1 > 0 := by linarith
      omega)
  have h_pow : q ^ (n + 1) = q ^ n * q := by
    rw [pow_succ]
  have h_comm : q ^ n * q = q * q ^ n := by ring
  have hq_pow' : ‖q * q ^ n‖ < 1 := by
    calc
      ‖q * q ^ n‖ = ‖q ^ n * q‖ := by rw [h_comm]
      _ = ‖q ^ (n + 1)‖ := by rw [← h_pow]
      _ < 1 := hq_pow
  rw [← h] at hq_pow'
  norm_num at hq_pow'

/--
Theta series form of G(q):
  G(q) = θ₁(q) / (q;q)_∞
-/
theorem G_eq_theta1_div_euler (q : ℂ) (hq : ‖q‖ < 1) :
    rogersRamanujanFirstSeries q = theta1 q / RNotes.eulerFunction q := by
  have h := G_mul_euler_eq_theta1 q hq
  have hE := eulerFunction_ne_zero q hq
  field_simp [hE] at h ⊢
  rw [h]

/--
Theta series form of H(q):
  H(q) = θ₂(q) / (q;q)_∞
-/
theorem H_eq_theta2_div_euler (q : ℂ) (hq : ‖q‖ < 1) :
    rogersRamanujanSecondSeries q = theta2 q / RNotes.eulerFunction q := by
  have h := H_mul_euler_eq_theta2 q hq
  have hE := eulerFunction_ne_zero q hq
  field_simp [hE] at h ⊢
  rw [h]

/--
The theta series θ₁(q) is nonzero for |q| < 1, q ≠ 0.
-/
theorem theta1_ne_zero (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    theta1 q ≠ 0 := by
  have hG : rogersRamanujanFirstSeries q ≠ 0 := by
    have hRR := rogersRamanujan_first q hq hq0
    have hP1 : modFiveProduct q 1 ≠ 0 := by
      intro h
      have := tprod_rrMod5Factor_ne_zero q hq 1 (by norm_num)
      contradiction
    have hP4 : modFiveProduct q 4 ≠ 0 := by
      intro h
      have := tprod_rrMod5Factor_ne_zero q hq 4 (by norm_num)
      contradiction
    field_simp [hP1, hP4] at hRR
    intro hG0
    simp [hG0] at hRR
  have hE := eulerFunction_ne_zero q hq
  have h := G_mul_euler_eq_theta1 q hq
  intro h_theta0
  simp [h_theta0] at h
  cases h with
  | inl hG0 => exact hG hG0
  | inr hE0 => exact hE hE0

/--
The theta series θ₂(q) is nonzero for |q| < 1, q ≠ 0.
-/
theorem theta2_ne_zero (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    theta2 q ≠ 0 := by
  have hH : rogersRamanujanSecondSeries q ≠ 0 := by
    have hRR := rogersRamanujan_second q hq hq0
    have hP2 : modFiveProduct q 2 ≠ 0 := by
      intro h
      have := tprod_rrMod5Factor_ne_zero q hq 2 (by norm_num)
      contradiction
    have hP3 : modFiveProduct q 3 ≠ 0 := by
      intro h
      have := tprod_rrMod5Factor_ne_zero q hq 3 (by norm_num)
      contradiction
    field_simp [hP2, hP3] at hRR
    intro hH0
    simp [hH0] at hRR
  have hE := eulerFunction_ne_zero q hq
  have h := H_mul_euler_eq_theta2 q hq
  intro h_theta0
  simp [h_theta0] at h
  cases h with
  | inl hH0 => exact hH hH0
  | inr hE0 => exact hE hE0

end RNotes.Upstream


