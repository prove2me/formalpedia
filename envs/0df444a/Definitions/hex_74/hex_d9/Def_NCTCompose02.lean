-- Prove2me | Definitions.hex_74.hex_d9.Def_NCTCompose02
-- name    : NCTCompose02
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:26:18.072597+00:00
-- url     : https://prove2.me/theorems/74d9ec7a-543c-52ff-84b7-01797ba1a9d1
-- title:
--   Composition of tailored compression stages
-- statement:
--   A question reduction at level seven, an answer reduction at level five and repetition at level seven yield a single gap compressor for tailored verifiers. The size and margin estimates ensure that the stages can be composed at the chosen scales.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Tailored/Compose.lean
--   Companion modules in the same revision include MIPRE.Foundations.Pipeline.Margin, MIPRE.Foundations.Pipeline.Compress.

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Definitions.hex_3e.hex_2b.Def_NCTCompose01
import Definitions.hex_94.hex_aa.Def_NCTSof01
import Definitions.hex_04.hex_9f.Def_NCTSof20
import Definitions.hex_eb.hex_d3.Def_NCTSof19

/- MIPRE.Foundations.Pipeline.Margin -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/







section

/-!
# The parameter arithmetic of the compression theorem

Blueprint `lem:compress-margin` and `lem:compress-tau` (paper `recursive.tex`, the proof of
`thm:compression`; ledger nodes `1.5.3`, `1.5.5`): the four stages of `Compress` are chained
through a budget of margins, and these are the arithmetic facts about the imported constants
that make each application of a soundness clause, taken contrapositively, land strictly inside
the gap it is handed.

Write `x = λn`, `(a₁, b₁)` for the constants of introspection and `(a₂, b₂)` for those of
answer reduction (`a₁, a₂ ≥ 1`, `0 < b₁, b₂ ≤ 1`).

* `ε₁(x) = (8 a₁ x^{a₁})^{-1/b₁}` makes the introspection loss `δ₁(ε₁, n) < 1/2` once
  `x ≥ (4a₁)^{1/b₁}` (`intro_margin`): the first term of `δ₁` is exactly `1/8`, the second at
  most `1/4`.
* `ε₂ = (ε₁ / (3 σ^{a₂} x^{μ a₂}))^{1/b₂}` makes the first term of the answer-reduction loss
  `δ₂(ε₂, n)` exactly `ε₁/3`; the second, `σ^{a₂} x^{-μ b₂}`, is below `ε₁/2` for `μ` large
  (`exists_mu`, the margin claim): with `σ ≤ x^K`, any `μ b₂ ≥ K a₂ + a₁/b₁ + 1` works past a
  threshold on `x`. The paper fixes `μ = ⌈max{C_intro, (9a₁ + 2a₂ C_intro)/(b₁ b₂)}⌉` and
  `n ≥ 2`; the threshold here is absorbed by `C₀`.
* `1/ε₂` is bounded by a fixed power of `x` (`exists_eps2_lower`), so a universal repetition
  exponent `τ` brings the repetition bound `exp(-c ε₂^{13} k / (B + 1))` below `1/2` for any
  `k ≥ z^τ` and `B ≤ z^β`, `z = λn + 1`, for `n ≥ τ` (`exists_tau`).

Everything is real arithmetic with `Real.rpow`; nothing depends on the verifiers.
-/

namespace MIPRE.Pipeline

open Real

/-! ## The introspection margin -/

/-- `ε₁(x) = (8 a x^a)^{-1/b}`. -/
noncomputable def eps1 (a b x : ℝ) : ℝ := (8 * a * x ^ a) ^ (-(1 / b))

theorem eps1_pos {a b x : ℝ} (ha : 1 ≤ a) (hx : 0 < x) : 0 < eps1 a b x :=
  rpow_pos_of_pos (by positivity) _

theorem eps1_le_one {a b x : ℝ} (ha : 1 ≤ a) (hb : 0 < b) (hx : 1 ≤ x) : eps1 a b x ≤ 1 := by
  refine rpow_le_one_of_one_le_of_nonpos ?_ (by rw [neg_nonpos]; positivity)
  have : 1 ≤ x ^ a := one_le_rpow hx (by linarith)
  nlinarith

/-- `ε₁^b = (8 a x^a)⁻¹`. -/
theorem eps1_rpow {a b x : ℝ} (ha : 1 ≤ a) (hb : 0 < b) (hx : 0 < x) :
    eps1 a b x ^ b = (8 * a * x ^ a)⁻¹ := by
  rw [eps1, ← rpow_mul (by positivity), neg_mul, one_div, inv_mul_cancel₀ hb.ne', rpow_neg_one]

/-- `ε₁(x) = (8a)^{-1/b} · x^{-a/b}`. -/
theorem eps1_eq {a b x : ℝ} (ha : 1 ≤ a) (hx : 0 < x) :
    eps1 a b x = (8 * a) ^ (-(1 / b)) * x ^ (-(a / b)) := by
  rw [eps1, mul_rpow (by positivity) (rpow_nonneg hx.le _), ← rpow_mul hx.le]
  congr 2; ring

/-- **The introspection step lands below `1/2`**: `δ₁(ε₁, n) < 1/2` once `x = λn` is at least
`(4a)^{1/b}`. -/
theorem intro_margin {a b x : ℝ} (ha : 1 ≤ a) (hb : 0 < b) (hx : 1 ≤ x)
    (hx' : (4 * a) ^ (1 / b) ≤ x) :
    a * (x ^ a * eps1 a b x ^ b + x ^ (-b)) < 1 / 2 := by
  have hx0 : 0 < x := by linarith
  rw [eps1_rpow ha hb hx0]
  have h1 : x ^ a * (8 * a * x ^ a)⁻¹ = (8 * a)⁻¹ := by
    have : 0 < x ^ a := rpow_pos_of_pos hx0 a
    field_simp
  have h2 : 4 * a ≤ x ^ b := by
    have := rpow_le_rpow (by positivity) hx' hb.le
    rwa [← rpow_mul (by positivity), one_div, inv_mul_cancel₀ hb.ne', rpow_one] at this
  have h3 : a * x ^ (-b) ≤ 1 / 4 := by
    rw [rpow_neg hx0.le, ← div_eq_mul_inv, div_le_iff₀ (rpow_pos_of_pos hx0 b)]
    linarith
  have h4 : a * (8 * a)⁻¹ = 1 / 8 := by field_simp
  calc a * (x ^ a * (8 * a * x ^ a)⁻¹ + x ^ (-b)) = a * (8 * a)⁻¹ + a * x ^ (-b) := by
        rw [h1]; ring
    _ ≤ 1 / 8 + 1 / 4 := by rw [h4]; linarith
    _ < 1 / 2 := by norm_num

/-! ## The margin claim -/

/-- **The margin claim** (blueprint `lem:compress-margin`). Given the constants of introspection
and answer reduction, a bound `σ ≤ x^K` on the size parameter and a lower bound `C` wanted of
`μ`, there is a universal `μ ≥ C` and a threshold `N` such that for `x ≥ N`,
`σ^{a₂} x^{-μ b₂} < ε₁(x) / 2`. -/
theorem exists_mu {a₁ b₁ a₂ b₂ : ℝ} (ha₁ : 1 ≤ a₁) (ha₂ : 1 ≤ a₂) (hb₂ : 0 < b₂)
    (K C : ℕ) :
    ∃ mu : ℕ, C ≤ mu ∧ ∃ N : ℕ, ∀ x : ℝ, (N : ℝ) ≤ x → ∀ s : ℝ, 1 ≤ s → s ≤ x ^ (K : ℝ) →
      s ^ a₂ * x ^ (-((mu : ℝ) * b₂)) < eps1 a₁ b₁ x / 2 := by
  refine ⟨C + ⌈(K * a₂ + a₁ / b₁ + 1) / b₂⌉₊, by omega, ⌈2 * (8 * a₁) ^ (1 / b₁)⌉₊ + 2,
    fun x hx s hs hsx => ?_⟩
  have hN : (2 * (8 * a₁) ^ (1 / b₁) : ℝ) + 2 ≤ x := by
    have := Nat.le_ceil (2 * (8 * a₁) ^ (1 / b₁))
    push_cast at hx; linarith
  have h8 : 0 < (8 * a₁) ^ (1 / b₁) := rpow_pos_of_pos (by positivity) _
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  -- the exponent of `x` on the left is at most `-(a₁/b₁) - 1`
  have hmu : K * a₂ + a₁ / b₁ + 1 ≤ ((C + ⌈(K * a₂ + a₁ / b₁ + 1) / b₂⌉₊ : ℕ) : ℝ) * b₂ := by
    have h := Nat.le_ceil ((K * a₂ + a₁ / b₁ + 1) / b₂)
    have hC : (0 : ℝ) ≤ C := by positivity
    push_cast
    rw [div_le_iff₀ hb₂] at h
    nlinarith
  have hs' : s ^ a₂ ≤ x ^ ((K : ℝ) * a₂) := by
    rw [rpow_mul hx0.le]
    exact rpow_le_rpow (by linarith) hsx (by linarith)
  have hleft : s ^ a₂ * x ^ (-(((C + ⌈(K * a₂ + a₁ / b₁ + 1) / b₂⌉₊ : ℕ) : ℝ) * b₂)) ≤
      x ^ (-(a₁ / b₁) - 1) := by
    calc s ^ a₂ * x ^ (-(((C + ⌈(K * a₂ + a₁ / b₁ + 1) / b₂⌉₊ : ℕ) : ℝ) * b₂))
        ≤ x ^ ((K : ℝ) * a₂) * x ^ (-(((C + ⌈(K * a₂ + a₁ / b₁ + 1) / b₂⌉₊ : ℕ) : ℝ) * b₂)) :=
          mul_le_mul_of_nonneg_right hs' (rpow_nonneg hx0.le _)
      _ = x ^ ((K : ℝ) * a₂ - ((C + ⌈(K * a₂ + a₁ / b₁ + 1) / b₂⌉₊ : ℕ) : ℝ) * b₂) := by
          rw [← rpow_add hx0]; ring_nf
      _ ≤ x ^ (-(a₁ / b₁) - 1) := rpow_le_rpow_of_exponent_le hx1 (by linarith)
  -- the right-hand side is `(8a₁)^{-1/b₁} x^{-a₁/b₁} / 2`
  rw [eps1_eq ha₁ hx0]
  refine hleft.trans_lt ?_
  rw [show -(a₁ / b₁) - 1 = -(a₁ / b₁) + (-1) by ring, rpow_add hx0, rpow_neg_one,
    rpow_neg (by positivity : (0:ℝ) ≤ 8 * a₁)]
  have hpos : 0 < x ^ (-(a₁ / b₁)) := rpow_pos_of_pos hx0 _
  have hx' : 2 * (8 * a₁) ^ (1 / b₁) < x := by linarith
  have key : x⁻¹ < ((8 * a₁) ^ (1 / b₁))⁻¹ / 2 := by
    have := one_div_lt_one_div_of_lt (by positivity : (0:ℝ) < 2 * (8 * a₁) ^ (1 / b₁)) hx'
    rw [one_div, one_div, mul_inv, mul_comm] at this
    rwa [div_eq_mul_inv]
  calc x ^ (-(a₁ / b₁)) * x⁻¹ < x ^ (-(a₁ / b₁)) * (((8 * a₁) ^ (1 / b₁))⁻¹ / 2) :=
        mul_lt_mul_of_pos_left key hpos
    _ = ((8 * a₁) ^ (1 / b₁))⁻¹ * x ^ (-(a₁ / b₁)) / 2 := by ring

/-! ## The answer-reduction step -/

/-- `ε₂ = (ε₁ / (3 σ^{a₂} x^{μ a₂}))^{1/b₂}`. -/
noncomputable def eps2 (a₁ b₁ a₂ b₂ : ℝ) (mu : ℕ) (s x : ℝ) : ℝ :=
  (eps1 a₁ b₁ x / (3 * s ^ a₂ * x ^ ((mu : ℝ) * a₂))) ^ (1 / b₂)

theorem eps2_pos {a₁ b₁ a₂ b₂ : ℝ} {mu : ℕ} {s x : ℝ} (ha₁ : 1 ≤ a₁) (hs : 0 < s)
    (hx : 0 < x) : 0 < eps2 a₁ b₁ a₂ b₂ mu s x := by
  unfold eps2
  have := eps1_pos (b := b₁) ha₁ hx
  have := rpow_pos_of_pos hs a₂
  have := rpow_pos_of_pos hx ((mu : ℝ) * a₂)
  positivity

theorem eps2_le_one {a₁ b₁ a₂ b₂ : ℝ} {mu : ℕ} {s x : ℝ} (ha₁ : 1 ≤ a₁) (hb₁ : 0 < b₁)
    (ha₂ : 1 ≤ a₂) (hb₂ : 0 < b₂) (hs : 1 ≤ s) (hx : 1 ≤ x) :
    eps2 a₁ b₁ a₂ b₂ mu s x ≤ 1 := by
  unfold eps2
  have h0 := eps1_pos (b := b₁) ha₁ (by linarith : 0 < x)
  have h1 := eps1_le_one ha₁ hb₁ hx
  have h2 : 1 ≤ s ^ a₂ := one_le_rpow hs (by linarith)
  have h3 : 1 ≤ x ^ ((mu : ℝ) * a₂) := one_le_rpow hx (by positivity)
  have hden : 0 < 3 * s ^ a₂ * x ^ ((mu : ℝ) * a₂) := by positivity
  refine rpow_le_one (div_nonneg h0.le hden.le) ?_ (by positivity)
  rw [div_le_one hden]
  nlinarith

/-- `ε₂^{b₂} · 3 σ^{a₂} x^{μ a₂} = ε₁`. -/
theorem eps2_rpow {a₁ b₁ a₂ b₂ : ℝ} {mu : ℕ} {s x : ℝ} (ha₁ : 1 ≤ a₁) (hb₂ : 0 < b₂)
    (hs : 0 < s) (hx : 0 < x) :
    eps2 a₁ b₁ a₂ b₂ mu s x ^ b₂ = eps1 a₁ b₁ x / (3 * s ^ a₂ * x ^ ((mu : ℝ) * a₂)) := by
  rw [eps2, ← rpow_mul, one_div, inv_mul_cancel₀ hb₂.ne', rpow_one]
  have := eps1_pos (b := b₁) ha₁ hx
  have := rpow_pos_of_pos hs a₂
  have := rpow_pos_of_pos hx ((mu : ℝ) * a₂)
  positivity

/-- **The answer-reduction step lands inside the introspection margin**: with the margin claim,
`δ₂(ε₂, n) < ε₁`. -/
theorem ar_margin {a₁ b₁ a₂ b₂ : ℝ} {mu : ℕ} {s x : ℝ} (ha₁ : 1 ≤ a₁) (hb₂ : 0 < b₂)
    (hs : 0 < s) (hx : 0 < x)
    (hmargin : s ^ a₂ * x ^ (-((mu : ℝ) * b₂)) < eps1 a₁ b₁ x / 2) :
    s ^ a₂ * (x ^ ((mu : ℝ) * a₂) * eps2 a₁ b₁ a₂ b₂ mu s x ^ b₂ + x ^ (-((mu : ℝ) * b₂))) <
      eps1 a₁ b₁ x := by
  rw [eps2_rpow ha₁ hb₂ hs hx]
  have h1 : 0 < s ^ a₂ := rpow_pos_of_pos hs a₂
  have h2 : 0 < x ^ ((mu : ℝ) * a₂) := rpow_pos_of_pos hx _
  have h3 : s ^ a₂ * (x ^ ((mu : ℝ) * a₂) *
      (eps1 a₁ b₁ x / (3 * s ^ a₂ * x ^ ((mu : ℝ) * a₂)))) = eps1 a₁ b₁ x / 3 := by
    field_simp
  have h0 := eps1_pos (b := b₁) ha₁ hx
  rw [mul_add, h3]
  linarith

/-- **`1/ε₂` is a fixed power of `x`**: `x^{-P} ≤ ε₂` for a universal `P` and `x` past a
threshold, whenever `1 ≤ σ ≤ x^K`. -/
theorem exists_eps2_lower {a₁ b₁ a₂ b₂ : ℝ} (ha₁ : 1 ≤ a₁) (hb₁ : 0 < b₁) (ha₂ : 1 ≤ a₂)
    (hb₂ : 0 < b₂) (mu K : ℕ) :
    ∃ P : ℕ, ∃ N : ℕ, ∀ x : ℝ, (N : ℝ) ≤ x → ∀ s : ℝ, 1 ≤ s → s ≤ x ^ (K : ℝ) →
      x ^ (-(P : ℝ)) ≤ eps2 a₁ b₁ a₂ b₂ mu s x := by
  refine ⟨⌈(1 + K * a₂ + mu * a₂ + (1 + a₁) / b₁) / b₂⌉₊, ⌈8 * a₁⌉₊ + 3, fun x hx s hs hsx => ?_⟩
  have hx8 : 8 * a₁ ≤ x := by
    have := Nat.le_ceil (8 * a₁); push_cast at hx; linarith
  have hx3 : (3 : ℝ) ≤ x := by push_cast at hx; linarith
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  -- `1/ε₂ ≤ x^P`
  set E : ℝ := (1 + K * a₂ + mu * a₂ + (1 + a₁) / b₁) / b₂ with hE
  have hE0 : 0 ≤ E := by positivity
  have hP : E ≤ (⌈E⌉₊ : ℝ) := Nat.le_ceil E
  -- the base of `ε₂`, `ε₁ / (3 s^{a₂} x^{μ a₂})`, is at least `x^{-(E b₂)}`
  have hbase : x ^ (-(E * b₂)) ≤ eps1 a₁ b₁ x / (3 * s ^ a₂ * x ^ ((mu : ℝ) * a₂)) := by
    have hs' : s ^ a₂ ≤ x ^ ((K : ℝ) * a₂) := by
      rw [rpow_mul hx0.le]; exact rpow_le_rpow (by linarith) hsx (by linarith)
    have h8 : (8 * a₁) ^ (1 / b₁) ≤ x ^ (1 / b₁) :=
      rpow_le_rpow (by positivity) hx8 (by positivity)
    have hden : 3 * s ^ a₂ * x ^ ((mu : ℝ) * a₂) * (8 * a₁) ^ (1 / b₁) * x ^ (a₁ / b₁) ≤
        x ^ (E * b₂) := by
      have hEb : E * b₂ = 1 + K * a₂ + mu * a₂ + 1 / b₁ + a₁ / b₁ := by
        rw [hE, div_mul_cancel₀ _ hb₂.ne']; ring
      rw [hEb, rpow_add hx0, rpow_add hx0, rpow_add hx0, rpow_add hx0]
      have h3' : (3 : ℝ) ≤ x ^ (1 : ℝ) := by rwa [rpow_one]
      have p1 : 0 ≤ s ^ a₂ := rpow_nonneg (by linarith) _
      have p2 : 0 ≤ x ^ ((mu : ℝ) * a₂) := rpow_nonneg hx0.le _
      have p3 : 0 ≤ (8 * a₁) ^ (1 / b₁) := rpow_nonneg (by positivity) _
      have p4 : 0 ≤ x ^ (a₁ / b₁) := rpow_nonneg hx0.le _
      have p5 : 0 ≤ x ^ ((K : ℝ) * a₂) := rpow_nonneg hx0.le _
      have p6 : 0 ≤ x ^ (1 / b₁) := rpow_nonneg hx0.le _
      have p7 : (0 : ℝ) ≤ x ^ (1 : ℝ) := rpow_nonneg hx0.le _
      have L1 : 3 * s ^ a₂ ≤ x ^ (1 : ℝ) * x ^ ((K : ℝ) * a₂) := mul_le_mul h3' hs' p1 p7
      have L2 : 3 * s ^ a₂ * x ^ ((mu : ℝ) * a₂) ≤
          x ^ (1 : ℝ) * x ^ ((K : ℝ) * a₂) * x ^ ((mu : ℝ) * a₂) :=
        mul_le_mul L1 le_rfl p2 (mul_nonneg p7 p5)
      have L3 : 3 * s ^ a₂ * x ^ ((mu : ℝ) * a₂) * (8 * a₁) ^ (1 / b₁) ≤
          x ^ (1 : ℝ) * x ^ ((K : ℝ) * a₂) * x ^ ((mu : ℝ) * a₂) * x ^ (1 / b₁) :=
        mul_le_mul L2 h8 p3 (mul_nonneg (mul_nonneg p7 p5) p2)
      exact mul_le_mul L3 le_rfl p4 (mul_nonneg (mul_nonneg (mul_nonneg p7 p5) p2) p6)
    have hinv : eps1 a₁ b₁ x = ((8 * a₁) ^ (1 / b₁) * x ^ (a₁ / b₁))⁻¹ := by
      rw [eps1_eq ha₁ hx0, rpow_neg (by positivity), rpow_neg hx0.le, mul_inv]
    have hpos1 : 0 < (8 * a₁) ^ (1 / b₁) * x ^ (a₁ / b₁) := by positivity
    have hpos2 : 0 < 3 * s ^ a₂ * x ^ ((mu : ℝ) * a₂) := by
      have := rpow_pos_of_pos (by linarith : (0:ℝ) < s) a₂
      have := rpow_pos_of_pos hx0 ((mu : ℝ) * a₂)
      positivity
    have hprod : 3 * s ^ a₂ * x ^ ((mu : ℝ) * a₂) * ((8 * a₁) ^ (1 / b₁) * x ^ (a₁ / b₁)) ≤
        x ^ (E * b₂) := by
      calc 3 * s ^ a₂ * x ^ ((mu : ℝ) * a₂) * ((8 * a₁) ^ (1 / b₁) * x ^ (a₁ / b₁))
          = 3 * s ^ a₂ * x ^ ((mu : ℝ) * a₂) * (8 * a₁) ^ (1 / b₁) * x ^ (a₁ / b₁) := by ring
        _ ≤ x ^ (E * b₂) := hden
    rw [hinv, rpow_neg hx0.le]
    calc (x ^ (E * b₂))⁻¹
        ≤ (3 * s ^ a₂ * x ^ ((mu : ℝ) * a₂) * ((8 * a₁) ^ (1 / b₁) * x ^ (a₁ / b₁)))⁻¹ :=
          inv_anti₀ (mul_pos hpos2 hpos1) hprod
      _ = ((8 * a₁) ^ (1 / b₁) * x ^ (a₁ / b₁))⁻¹ / (3 * s ^ a₂ * x ^ ((mu : ℝ) * a₂)) := by
          rw [mul_inv, mul_comm]; exact (div_eq_mul_inv _ _).symm
  -- raise to the power `1/b₂`
  have hfin : x ^ (-E) ≤ eps2 a₁ b₁ a₂ b₂ mu s x := by
    rw [eps2]
    have := rpow_le_rpow (rpow_nonneg hx0.le _) hbase (by positivity : (0:ℝ) ≤ 1 / b₂)
    rwa [← rpow_mul hx0.le, neg_mul, mul_one_div, mul_div_cancel_right₀ _ hb₂.ne'] at this
  refine le_trans ?_ hfin
  exact rpow_le_rpow_of_exponent_le hx1 (by linarith)

/-! ## A universal repetition exponent -/

/-- **A universal repetition exponent** (blueprint `lem:compress-tau`). For the constant `c`
of repetition, a bound `ε ≥ z^{-P}` on the gap and an exponent `β` on the parse length, there
is `τ` such that `exp(-c ε^{13} k / (B + 1)) ≤ 1/2` for all `z ≥ τ`, `k ≥ z^τ` and
`0 ≤ B ≤ z^β`. -/
theorem exists_tau {c : ℝ} (hc : 0 < c) (P beta : ℕ) :
    ∃ tau : ℕ, ∀ z : ℝ, (tau : ℝ) ≤ z → ∀ k : ℝ, z ^ tau ≤ k → ∀ B : ℝ, 0 ≤ B → B ≤ z ^ beta →
      ∀ ε : ℝ, 0 < ε → z ^ (-(P : ℝ)) ≤ ε →
      Real.exp (-(c * ε ^ 13 * k / (B + 1))) ≤ 1 / 2 := by
  refine ⟨13 * P + beta + 1 + ⌈2 / c⌉₊, fun z hz k hk B hB0 hB ε hε hεz => ?_⟩
  have hz2 : 2 / c ≤ z := by
    have := Nat.le_ceil (2 / c); push_cast at hz; linarith
  have hz1 : 1 ≤ z := by
    have : (1 : ℝ) ≤ ((13 * P + beta + 1 + ⌈2 / c⌉₊ : ℕ) : ℝ) := Nat.one_le_cast.2 (by omega)
    linarith
  have hz0 : 0 < z := by linarith
  have hztau : ((13 * P + beta + 1 + ⌈2 / c⌉₊ : ℕ) : ℝ) ≤ z := hz
  -- `ε^13 ≥ z^{-13P}`
  have h13 : z ^ (-(13 * P : ℝ)) ≤ ε ^ 13 := by
    have : (z ^ (-(P : ℝ))) ^ 13 ≤ ε ^ 13 := pow_le_pow_left₀ (rpow_nonneg hz0.le _) hεz 13
    rwa [← rpow_natCast, ← rpow_mul hz0.le, show -(P : ℝ) * (13 : ℕ) = -(13 * P : ℝ) by
      push_cast; ring] at this
  -- `z^τ ≥ z^{13P + β + 1}` and `z^β + 1 ≤ 2 z^β`
  have hnum : z ^ (13 * P + beta + 1) ≤ z ^ (13 * P + beta + 1 + ⌈2 / c⌉₊) :=
    pow_le_pow_right₀ hz1 (by omega)
  have hden : z ^ beta + 1 ≤ 2 * z ^ beta := by
    have : 1 ≤ z ^ beta := one_le_pow₀ hz1
    linarith
  -- the exponent is at least `log 2`
  have hexp : Real.log 2 ≤ c * ε ^ 13 * k / (B + 1) := by
    have hpb : 0 < z ^ beta := pow_pos hz0 _
    have hkey : c * z / 2 ≤ c * ε ^ 13 * k / (B + 1) := by
      rw [le_div_iff₀ (by positivity)]
      have e1 : z ^ (13 * P + beta + 1) = z ^ (13 * P) * z ^ beta * z := by
        rw [pow_add, pow_add, pow_one]
      have e2 : z ^ (-(13 * P : ℝ)) * z ^ (13 * P) = 1 := by
        rw [← rpow_natCast, ← rpow_add hz0]; push_cast; simp
      have h13' : 1 ≤ ε ^ 13 * z ^ (13 * P) := by
        have := mul_le_mul_of_nonneg_right h13 (pow_nonneg hz0.le (13 * P))
        rwa [e2] at this
      calc c * z / 2 * (B + 1) ≤ c * z / 2 * (z ^ beta + 1) := by gcongr
        _ ≤ c * z / 2 * (2 * z ^ beta) := by gcongr
        _ = c * (z ^ beta * z) := by ring
        _ ≤ c * (ε ^ 13 * z ^ (13 * P) * (z ^ beta * z)) := by
            refine mul_le_mul_of_nonneg_left ?_ hc.le
            have := mul_le_mul_of_nonneg_right h13' (by positivity : 0 ≤ z ^ beta * z)
            linarith
        _ = c * ε ^ 13 * z ^ (13 * P + beta + 1) := by rw [e1]; ring
        _ ≤ c * ε ^ 13 * z ^ (13 * P + beta + 1 + ⌈2 / c⌉₊) := by gcongr
        _ ≤ c * ε ^ 13 * k := by gcongr
    have hlog : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2); linarith
    have hcz : 1 ≤ c * z / 2 := by
      rw [div_le_iff₀ hc] at hz2; linarith
    linarith
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num), show (1 / 2 : ℝ)⁻¹ = 2 by norm_num]
  exact (Real.log_le_iff_le_exp (by norm_num)).1 hexp

end MIPRE.Pipeline

end

/- MIPRE.Foundations.Pipeline.Compress -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/




section

/-!
# The compression theorem from its three stages

Blueprint `thm:compression`, its proof (paper `recursive.tex`, Section "Proof of Theorem
compression"; ledger nodes `1.5`, `1.5.7`, `1.5.8`): `Compress` is introspection at `ℓ = 7`,
then answer reduction at `(λ, μ, σ(λ))`, then parallel repetition at `(λ, τ, β)`, and its
guarantees are those of the three stages chained through the margins of
`MIPRE.Foundations.Pipeline.Margin`. `GapCompression.ofPipeline` is that composition: from an
`Introspection 7`, an `AnswerReduction 5` and a `Repetition 7` it builds a `GapCompression`.
Oracularization is not a stage of `Compress` (it is the first step of the proof of answer
reduction) and is not consumed here.

The parameters, all determined by the three structures:

* `σ(λ)`: the paper's `⌈C λ^C⌉`, any polynomial in `λ` computable in polynomial time that
  dominates the size `C(λ + 1)^C` of the introspective decider and the size `s₁(λ)` of the
  introspective sampler — the second because answer reduction runs the input sampler through
  the universal machine, whose overhead grows with the program simulated, so its complexity
  clause asks `|𝒮|, |𝒟| ≤ σ`. It is `sigmaFun C_σ λ`, the
  `C_σ`-fold iterate of `n ↦ 2^{2·size n}` on `2λ + 1`, which is `2^{C(size λ + 2)}` at least
  and is computed by iterating `lamProg`; there is no polynomial-time arithmetic in the
  toolkit to compute the paper's expression directly, and any dominating polynomial serves.
* `μ`: the margin claim `exists_mu`, at least `C + 1`: at least `C` so that the introspective
  verifier is within answer reduction's input budget, and positive, as answer reduction's
  completeness asks.
* `β`: an exponent with `poly((λn + 1)^μ + σ(λ) + λ + n)^(μ + 1) ≤ (λn + 1)^β`, the parse length
  handed to repetition, dominating the ambient answer bound of the answer-reduced verifier.
* `τ`: the repetition exponent `exists_tau`, from the lower bound `ε₂ ≥ x^{-P}` of
  `exists_eps2_lower`, against the parse length `2^{β(|λ| + |n|)} ≤ (λn + 1)^{6β}`.
* `C₀`: the largest of the thresholds — `2`, the introspection margin's, the margin claim's,
  the lower bound's, answer reduction's own `C_ar`, and `τ`.

The complexity accounting is `PolyBounded` arithmetic: every bound of the repeated verifier at
`(λ, n)` is a monotone polynomial expression in `λ`, `n`, `σ(λ)` and the sizes of the programs
along the chain, hence at most a polynomial in `n + λ` (`bound`). The value chain is the one
of `rem:compression-chain`: each soundness clause contrapositively, landing inside the margin
the previous stage left.
-/

namespace MIPRE.Pipeline

open Cost Polynomial

/-! ## The size parameter `σ` -/

/-- `n ↦ 2^{2·size n}` as a polynomial-time function (`lamProg`). -/
noncomputable def twoPowFun : PolyTimeFun ℕ ℕ where
  toFun n := 2 ^ (2 * Nat.size n)
  code := Prog.lamProg
  closed := Prog.lamProg_wellScoped
  timeBound := 50 * (X + C 5) ^ 2
  computes n := by
    obtain ⟨t, ht, h⟩ := Prog.lamProg_runs n
    exact ⟨t, by simpa using ht, h⟩

/-- `sigmaFun C`: the `C`-fold iterate of `n ↦ 2^{2·size n}` on `2n + 1`, a polynomial-time
function of `n` bounded below by `2^{C(size n + 2)}` and above by a polynomial in `n`. -/
noncomputable def sigmaFun : ℕ → PolyTimeFun ℕ ℕ
  | 0 => PolyTimeFun.next
  | C + 1 => twoPowFun.comp (sigmaFun C)

theorem sigmaFun_zero (n : ℕ) : sigmaFun 0 n = 2 * n + 1 := rfl

theorem sigmaFun_succ (C n : ℕ) : sigmaFun (C + 1) n = 2 ^ (2 * Nat.size (sigmaFun C n)) := rfl

theorem size_sigmaFun (C n : ℕ) :
    C * (Nat.size n + 2) + Nat.size n + 1 ≤ Nat.size (sigmaFun C n) := by
  induction C with
  | zero => rw [sigmaFun_zero, size_two_mul_add_one]; omega
  | succ C ih =>
    rw [sigmaFun_succ, Nat.size_pow]
    nlinarith [ih, Nat.zero_le (C * (Nat.size n + 2))]

theorem one_le_sigmaFun (C n : ℕ) : 1 ≤ sigmaFun C n :=
  Nat.size_pos.1 (by have := size_sigmaFun C n; omega)

/-- `C (n + 1)^C ≤ sigmaFun C n`: the size of the introspective decider is dominated. -/
theorem le_sigmaFun (C n : ℕ) : C * (n + 1) ^ C ≤ sigmaFun C n := by
  have h1 : C * (n + 1) ^ C ≤ 2 ^ (C * (Nat.size n + 1)) := by
    calc C * (n + 1) ^ C ≤ 2 ^ C * (2 ^ Nat.size n) ^ C :=
          Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.pow_le_pow_left (Nat.lt_size_self n) C)
      _ = 2 ^ (C * (Nat.size n + 1)) := by rw [← pow_mul, ← pow_add]; congr 1; ring
  have h2 : 2 ^ (C * (Nat.size n + 1)) ≤ sigmaFun C n := by
    rw [← Nat.lt_size]; have := size_sigmaFun C n; nlinarith
  exact h1.trans h2

theorem sigmaFun_mono (C : ℕ) {m n : ℕ} (h : m ≤ n) : sigmaFun C m ≤ sigmaFun C n := by
  induction C with
  | zero => simp only [sigmaFun_zero]; omega
  | succ C ih =>
    rw [sigmaFun_succ, sigmaFun_succ]
    exact Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ (Nat.size_le_size ih))

theorem polyBounded_sigmaFun (C : ℕ) : PolyBounded (sigmaFun C) := by
  induction C with
  | zero => exact PolyBounded.two_mul_add_one.mono fun n => (sigmaFun_zero n).le
  | succ C ih =>
    refine (((ih.const_mul 2).add_const 1).pow 2).mono fun n => ?_
    rw [sigmaFun_succ, pow_mul']
    exact Nat.pow_le_pow_left (two_pow_size_le _) 2

/-! ## The parameters -/

variable (I : Introspection 7) (A : AnswerReduction 5) (R : Repetition 7)

/-- A bound on the size of the introspective sampler's program. -/
noncomputable def s₁ (lam : ℕ) : ℕ := I.samplerProg.timeBound.eval (4 * Nat.size lam + 1)

theorem sampler_size_le_s₁ (lam : ℕ) : (I.sampler lam).size ≤ s₁ I lam := by
  show esize (I.sampler lam).prog ≤ _
  rw [← I.samplerProg_eq]
  exact (I.samplerProg.esize_apply_le lam).trans (polynomial_eval_mono _ (esize_nat_le lam))

/-- The coefficient of the monomial bound on `s₁`. -/
noncomputable def cS : ℕ :=
  (∑ i ∈ Finset.range (I.samplerProg.timeBound.natDegree + 1), I.samplerProg.timeBound.coeff i) *
    4 ^ I.samplerProg.timeBound.natDegree

theorem s₁_le (lam : ℕ) : s₁ I lam ≤ cS I * (lam + 1) ^ I.samplerProg.timeBound.natDegree := by
  have hs : 4 * Nat.size lam + 1 ≤ 4 * (lam + 1) := by
    have := Nat.size_le.mpr (Nat.lt_two_pow_self (n := lam)); omega
  refine (polynomial_eval_mono _ hs).trans ((polynomial_eval_le_sum_coeff_mul_pow _
    (by omega)).trans (le_of_eq ?_))
  rw [cS, mul_pow, Nat.mul_assoc]

/-- The exponent of `σ`: large enough that `C_σ (λ + 1)^{C_σ}` dominates both the introspective
decider's size `C(λ + 1)^C` and the introspective sampler's size `s₁`. -/
noncomputable def Csig : ℕ := I.C + cS I + I.samplerProg.timeBound.natDegree

theorem mul_pow_le_Csig {c d : ℕ} (hc : c ≤ Csig I) (hd : d ≤ Csig I) (lam : ℕ) :
    c * (lam + 1) ^ d ≤ Csig I * (lam + 1) ^ Csig I :=
  Nat.mul_le_mul hc (Nat.pow_le_pow_right (by omega) hd)

/-- `σ(λ) = sigmaFun C_σ λ`. -/
noncomputable def sigma (lam : ℕ) : ℕ := sigmaFun (Csig I) lam

theorem decider_size_le_sigma (V : Prog × Prog) (lam : ℕ) :
    (I.output V lam).decider.size ≤ sigma I lam :=
  ((I.decider_size V lam).trans (mul_pow_le_Csig I (by unfold Csig; omega)
    (by unfold Csig; omega) lam)).trans (le_sigmaFun _ _)

theorem sampler_size_le_sigma (V : Prog × Prog) (lam : ℕ) :
    (I.output V lam).sampler.size ≤ sigma I lam := by
  rw [I.output_sampler]
  exact (((sampler_size_le_s₁ I lam).trans (s₁_le I lam)).trans (mul_pow_le_Csig I
    (by unfold Csig; omega) (by unfold Csig; omega) lam)).trans (le_sigmaFun _ _)

/-- Both programs of the introspective verifier are within `σ(λ)`. -/
theorem size_le_sigma (V : Prog × Prog) (lam : ℕ) : (I.output V lam).size ≤ sigma I lam :=
  max_le (sampler_size_le_sigma I V lam) (decider_size_le_sigma I V lam)

theorem one_le_sigma (lam : ℕ) : 1 ≤ sigma I lam := one_le_sigmaFun _ _

theorem sigma_mono {m n : ℕ} (h : m ≤ n) : sigma I m ≤ sigma I n := sigmaFun_mono _ h

/-- The exponent `K` with `σ(z) ≤ z^K` for `z ≥ 2`. -/
noncomputable def K : ℕ := (polyBounded_sigmaFun (Csig I)).exists_le_pow.choose

theorem sigma_le_pow : ∀ z, 2 ≤ z → sigma I z ≤ z ^ K I :=
  (polyBounded_sigmaFun (Csig I)).exists_le_pow.choose_spec

/-- `μ`, from the margin claim. -/
noncomputable def mu : ℕ :=
  (exists_mu (b₁ := I.b) I.one_le_a A.one_le_a A.b_pos (K I) (I.C + 1)).choose

theorem C_succ_le_mu : I.C + 1 ≤ mu I A :=
  (exists_mu (b₁ := I.b) I.one_le_a A.one_le_a A.b_pos (K I) (I.C + 1)).choose_spec.1

theorem C_le_mu : I.C ≤ mu I A := (Nat.le_succ _).trans (C_succ_le_mu I A)

/-- `μ ≥ 1`, which answer reduction's completeness asks. -/
theorem one_le_mu : 1 ≤ mu I A := (Nat.le_add_left 1 _).trans (C_succ_le_mu I A)

/-- The threshold of the margin claim. -/
noncomputable def N₁ : ℕ :=
  (exists_mu (b₁ := I.b) I.one_le_a A.one_le_a A.b_pos (K I) (I.C + 1)).choose_spec.2.choose

theorem margin_spec : ∀ x : ℝ, (N₁ I A : ℝ) ≤ x → ∀ s : ℝ, 1 ≤ s → s ≤ x ^ (K I : ℝ) →
    s ^ A.a * x ^ (-((mu I A : ℝ) * A.b)) < eps1 I.a I.b x / 2 :=
  (exists_mu (b₁ := I.b) I.one_le_a A.one_le_a A.b_pos (K I) (I.C + 1)).choose_spec.2.choose_spec

theorem polyBounded_arBound :
    PolyBounded fun z => (A.bound.eval (z ^ mu I A + sigma I z + z + z)) ^ (mu I A + 1) :=
  (PolyBounded.eval A.bound ((((PolyBounded.id.pow _).add (polyBounded_sigmaFun (Csig I))).add
    PolyBounded.id).add PolyBounded.id)).pow _

/-- `β`, the parse-length exponent handed to repetition. -/
noncomputable def beta : ℕ := (polyBounded_arBound I A).exists_le_pow.choose

theorem arBound_le_pow :
    ∀ z, 2 ≤ z → (A.bound.eval (z ^ mu I A + sigma I z + z + z)) ^ (mu I A + 1) ≤ z ^ beta I A :=
  (polyBounded_arBound I A).exists_le_pow.choose_spec

/-- `P`, with `ε₂ ≥ x^{-P}`. -/
noncomputable def P : ℕ :=
  (exists_eps2_lower I.one_le_a I.b_pos A.one_le_a A.b_pos (mu I A) (K I)).choose

/-- The threshold of the lower bound on `ε₂`. -/
noncomputable def N₂ : ℕ :=
  (exists_eps2_lower I.one_le_a I.b_pos A.one_le_a A.b_pos (mu I A) (K I)).choose_spec.choose

theorem eps2_lower_spec : ∀ x : ℝ, (N₂ I A : ℝ) ≤ x → ∀ s : ℝ, 1 ≤ s → s ≤ x ^ (K I : ℝ) →
    x ^ (-(P I A : ℝ)) ≤ eps2 I.a I.b A.a A.b (mu I A) s x :=
  (exists_eps2_lower I.one_le_a I.b_pos A.one_le_a A.b_pos (mu I A) (K I)).choose_spec.choose_spec

/-- `τ`, the repetition exponent, against the parse length `2^{β(|λ| + |n|)} ≤ (λn + 1)^{6β}`. -/
noncomputable def tau : ℕ := (exists_tau R.c_pos (P I A) (6 * beta I A)).choose

theorem tau_spec : ∀ z : ℝ, (tau I A R : ℝ) ≤ z → ∀ k : ℝ, z ^ tau I A R ≤ k →
    ∀ B : ℝ, 0 ≤ B → B ≤ z ^ (6 * beta I A) → ∀ ε : ℝ, 0 < ε → z ^ (-(P I A : ℝ)) ≤ ε →
    Real.exp (-(R.c * ε ^ 13 * k / (B + 1))) ≤ 1 / 2 :=
  (exists_tau R.c_pos (P I A) (6 * beta I A)).choose_spec

/-- `|λn + 1| ≤ |λ| + |n|` for `λ ≥ 1`. -/
theorem size_mul_add_one_le {lam n : ℕ} (hl : 1 ≤ lam) :
    Nat.size (lam * n + 1) ≤ Nat.size lam + Nat.size n := by
  rw [Nat.size_le, pow_add]
  have h1 : lam + 1 ≤ 2 ^ Nat.size lam := Nat.lt_size_self lam
  have h2 : n + 1 ≤ 2 ^ Nat.size n := Nat.lt_size_self n
  have := Nat.mul_le_mul h1 h2
  nlinarith

/-- `(λn + 1)^τ ≤ k(n)`. -/
theorem pow_le_reps {lam n : ℕ} (hl : 1 ≤ lam) (tau : ℕ) :
    (lam * n + 1) ^ tau ≤ Repetition.reps lam tau n := by
  calc (lam * n + 1) ^ tau ≤ (2 ^ Nat.size (lam * n + 1)) ^ tau :=
        Nat.pow_le_pow_left (Nat.lt_size_self _).le _
    _ = 2 ^ (tau * Nat.size (lam * n + 1)) := by rw [← pow_mul, Nat.mul_comm]
    _ ≤ Repetition.reps lam tau n :=
        Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ (size_mul_add_one_le hl))

/-- `B(n) ≤ (λn + 1)^{6β}` for `λ, n ≥ 1`. -/
theorem parseBound_le {lam n : ℕ} (hl : 1 ≤ lam) (hn : 1 ≤ n) (beta : ℕ) :
    Repetition.parseBound lam beta n ≤ (lam * n + 1) ^ (6 * beta) := by
  have h1 : 2 ^ Nat.size lam ≤ 3 * (lam * n + 1) := by
    have := two_pow_size_le lam; nlinarith
  have h2 : 2 ^ Nat.size n ≤ 3 * (lam * n + 1) := by
    have := two_pow_size_le n; nlinarith
  have h9 : 9 ≤ (lam * n + 1) ^ 4 := by
    have : 2 ≤ lam * n + 1 := by nlinarith
    calc 9 ≤ 2 ^ 4 := by norm_num
      _ ≤ (lam * n + 1) ^ 4 := Nat.pow_le_pow_left this 4
  calc Repetition.parseBound lam beta n = (2 ^ Nat.size lam) ^ beta * (2 ^ Nat.size n) ^ beta := by
        rw [Repetition.parseBound, ← pow_mul, ← pow_mul, ← pow_add, Nat.mul_add, Nat.mul_comm beta,
          Nat.mul_comm beta]
    _ ≤ (3 * (lam * n + 1)) ^ beta * (3 * (lam * n + 1)) ^ beta :=
        Nat.mul_le_mul (Nat.pow_le_pow_left h1 _) (Nat.pow_le_pow_left h2 _)
    _ = 9 ^ beta * (lam * n + 1) ^ (2 * beta) := by
        rw [← mul_pow, show 3 * (lam * n + 1) * (3 * (lam * n + 1)) =
          9 * (lam * n + 1) ^ 2 by ring, mul_pow, ← pow_mul]
    _ ≤ ((lam * n + 1) ^ 4) ^ beta * (lam * n + 1) ^ (2 * beta) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h9 _)
    _ = (lam * n + 1) ^ (6 * beta) := by rw [← pow_mul, ← pow_add]; congr 1; ring

/-- The threshold of the introspection margin, `⌈(4a)^{1/b}⌉`. -/
noncomputable def C₁ : ℕ := ⌈(4 * I.a) ^ (1 / I.b)⌉₊

/-- `C₀`, the threshold of the compression theorem. -/
noncomputable def C₀ : ℕ :=
  max (max (max 2 (C₁ I)) (max (N₁ I A) (N₂ I A))) (max A.C (tau I A R))

theorem C₀_spec {n : ℕ} (hn : C₀ I A R ≤ n) :
    2 ≤ n ∧ C₁ I ≤ n ∧ N₁ I A ≤ n ∧ N₂ I A ≤ n ∧ A.C ≤ n ∧ tau I A R ≤ n := by
  unfold C₀ at hn
  omega

/-! ## The data -/

/-- The answer-reduced verifier, at level `7 = max (5 + 2) 5`. -/
noncomputable def arOutput (V₁ : Verifier 5) (lam : ℕ) : Verifier 7 :=
  A.output V₁ lam (mu I A) (sigma I lam)

/-- The answer-reduced sampler, at level `7`. -/
noncomputable def arSampler (S : CL.Sampler 5) (lam : ℕ) : CL.Sampler 7 :=
  A.sampler S lam (mu I A) (sigma I lam)

theorem arOutput_sampler (V₁ : Verifier 5) (lam : ℕ) :
    (arOutput I A V₁ lam).sampler = arSampler I A V₁.sampler lam :=
  A.output_sampler V₁ lam _ _

theorem arSampler_prog (S : CL.Sampler 5) (lam : ℕ) :
    A.samplerProg (S.prog, lam, mu I A, sigma I lam) = (arSampler I A S lam).prog :=
  A.samplerProg_eq S lam _ _

theorem arOutput_decider (V₁ : Verifier 5) (lam : ℕ) :
    (arOutput I A V₁ lam).decider.prog =
      A.compute ((V₁.sampler.prog, V₁.decider.prog), lam, mu I A, sigma I lam) :=
  A.output_decider V₁ lam _ _

/-- The compressed sampler `𝒮^compr_λ`. -/
noncomputable def sampler (lam : ℕ) : CL.Sampler 7 :=
  R.sampler (arSampler I A (I.sampler lam) lam) lam (tau I A R)

/-- Its program, as a polynomial-time function of `λ`. -/
noncomputable def samplerProg : PolyTimeFun ℕ Prog :=
  R.samplerProg.comp
    ((A.samplerProg.comp
      (I.samplerProg.pair
        ((PolyTimeFun.id ℕ).pair ((PolyTimeFun.const (mu I A)).pair (sigmaFun (Csig I)))))).pair
      ((PolyTimeFun.id ℕ).pair (PolyTimeFun.const (tau I A R))))

theorem samplerProg_eq (lam : ℕ) : samplerProg I A R lam = (sampler I A R lam).prog := by
  simp only [samplerProg, sampler, PolyTimeFun.comp_apply, PolyTimeFun.pair_apply,
    PolyTimeFun.id_apply, PolyTimeFun.const_apply]
  change R.samplerProg (A.samplerProg (I.samplerProg lam, lam, mu I A, sigma I lam), lam,
    tau I A R) = _
  rw [I.samplerProg_eq, arSampler_prog, R.samplerProg_eq]

/-- `Compress`: the program of the compressed decider, as a polynomial-time function of the
input programs and `λ`. -/
noncomputable def compress : PolyTimeFun ((Prog × Prog) × ℕ) Prog :=
  let lamF : PolyTimeFun ((Prog × Prog) × ℕ) ℕ := PolyTimeFun.snd
  let S₁ := I.samplerProg.comp lamF
  let params := lamF.pair ((PolyTimeFun.const (mu I A)).pair ((sigmaFun (Csig I)).comp lamF))
  let S₂ := A.samplerProg.comp (S₁.pair params)
  let D₂ := A.compute.comp ((S₁.pair I.compute).pair params)
  R.compute.comp ((S₂.pair D₂).pair
    (lamF.pair ((PolyTimeFun.const (tau I A R)).pair (PolyTimeFun.const (beta I A)))))

/-- The output of `Compress` on any input, as a `7`-level normal form verifier. -/
noncomputable def output (V : Prog × Prog) (lam : ℕ) : Verifier 7 :=
  R.output (arOutput I A (I.output V lam) lam) lam (tau I A R) (beta I A)

theorem output_sampler (V : Prog × Prog) (lam : ℕ) : (output I A R V lam).sampler = sampler I A R lam := by
  rw [output, R.output_sampler, arOutput_sampler, I.output_sampler, sampler]

theorem output_decider (V : Prog × Prog) (lam : ℕ) :
    (output I A R V lam).decider.prog = compress I A R (V, lam) := by
  simp only [compress, PolyTimeFun.comp_apply, PolyTimeFun.pair_apply, PolyTimeFun.snd_apply,
    PolyTimeFun.const_apply]
  rw [output, R.output_decider, arOutput_decider, arOutput_sampler, ← arSampler_prog,
    I.output_sampler, I.output_decider, I.samplerProg_eq]
  rfl

/-! ## The accounting -/

/-- A bound on the size of the encoded parameters `(λ, μ, σ(λ))`. -/
noncomputable def pArg (lam : ℕ) : ℕ :=
  4 * Nat.size lam + 1 + (esize (mu I A) + (4 * Nat.size (sigma I lam) + 1) + 1) + 1

theorem esize_params_le (lam : ℕ) : esize (lam, mu I A, sigma I lam) ≤ pArg I A lam := by
  simp only [esize_prod, pArg]
  have := esize_nat_le lam
  have := esize_nat_le (sigma I lam)
  omega

/-- A bound on the size of the answer-reduced verifier, as a function of `λ`. -/
noncomputable def wSize (lam : ℕ) : ℕ :=
  max (A.samplerProg.timeBound.eval (s₁ I lam + pArg I A lam + 1))
    (A.compute.timeBound.eval (s₁ I lam + I.C * (lam + 1) ^ I.C + 1 + pArg I A lam + 1))

theorem arOutput_size_le (V : Prog × Prog) (lam : ℕ) :
    (arOutput I A (I.output V lam) lam).size ≤ wSize I A lam := by
  have hS : (I.output V lam).sampler.size ≤ s₁ I lam := by
    rw [I.output_sampler]; exact sampler_size_le_s₁ I lam
  have hD : (I.output V lam).decider.size ≤ I.C * (lam + 1) ^ I.C := I.decider_size V lam
  have hp := esize_params_le I A lam
  simp only [esize_prod] at hp
  refine max_le ?_ ?_
  · show esize (arOutput I A (I.output V lam) lam).sampler.prog ≤ _
    rw [arOutput_sampler, ← arSampler_prog]
    refine (A.samplerProg.esize_apply_le _).trans ((polynomial_eval_mono _ ?_).trans (le_max_left _ _))
    simp only [esize_prod]
    have : esize (I.output V lam).sampler.prog = (I.output V lam).sampler.size := rfl
    omega
  · show esize (arOutput I A (I.output V lam) lam).decider.prog ≤ _
    rw [arOutput_decider]
    refine (A.compute.esize_apply_le _).trans ((polynomial_eval_mono _ ?_).trans (le_max_right _ _))
    simp only [esize_prod]
    have : esize (I.output V lam).sampler.prog = (I.output V lam).sampler.size := rfl
    have : esize (I.output V lam).decider.prog = (I.output V lam).decider.size := rfl
    omega

/-- The bound of the answer-reduced verifier at `(λ, n)`. -/
noncomputable def arBound (lam n : ℕ) : ℕ :=
  AnswerReduction.outBound A.bound lam (mu I A) (sigma I lam) n

/-- The answer-reduced verifier's input-size degree. The pipeline fixes `μ`, so this
degree is independent of `λ`, `n`, and the input verifier. -/
noncomputable def arDegree : ℕ := AnswerReduction.outDegree A.deg (mu I A)

/-- The running-time bound of the compressed verifier at `(λ, n)`. -/
noncomputable def timeB (lam n : ℕ) : ℕ :=
  R.bound.eval (Repetition.arg lam (tau I A R) (beta I A) n
    (Budget.uniform (arBound I A lam n) (arDegree I A)) (wSize I A lam))

/-- The answer bound of the compressed verifier at `(λ, n)`. -/
noncomputable def ansB (lam n : ℕ) : ℕ :=
  R.ansBound.eval (Repetition.ansArg lam (tau I A R) (beta I A) n)

/-- Both bounds, as one function of `z = n + λ`. -/
noncomputable def G (z : ℕ) : ℕ := timeB I A R z z + ansB I A R z z

attribute [local gcongr] polynomial_eval_mono Nat.size_le_size sigmaFun_mono

theorem timeB_mono {lam n lam' n' : ℕ} (hl : lam ≤ lam') (hn : n ≤ n') :
    timeB I A R lam n ≤ timeB I A R lam' n' := by
  unfold timeB Repetition.arg Repetition.reps Repetition.parseBound arBound
    AnswerReduction.outBound AnswerReduction.arg wSize pArg s₁ sigma
  simp only [Budget.uniform_S, Budget.uniform_d, Budget.uniform_D, Budget.uniform_B, Budget.uniform_k]
  gcongr <;> norm_num

theorem ansB_mono {lam n lam' n' : ℕ} (hl : lam ≤ lam') (hn : n ≤ n') :
    ansB I A R lam n ≤ ansB I A R lam' n' := by
  unfold ansB Repetition.ansArg Repetition.reps Repetition.parseBound
  gcongr <;> norm_num

theorem timeB_le_G (lam n : ℕ) : timeB I A R lam n ≤ G I A R (n + lam) :=
  (timeB_mono I A R (by omega) (by omega)).trans (Nat.le_add_right _ _)

theorem ansB_le_G (lam n : ℕ) : ansB I A R lam n ≤ G I A R (n + lam) :=
  (ansB_mono I A R (by omega) (by omega)).trans (Nat.le_add_left _ _)

theorem polyBounded_G : PolyBounded (G I A R) := by
  have hz : PolyBounded fun z : ℕ => z * z + 1 := (PolyBounded.id.mul PolyBounded.id).add_const 1
  have hpow2 : ∀ e : ℕ, PolyBounded fun z : ℕ => 2 ^ (e * (Nat.size z + Nat.size z)) := fun e =>
    (PolyBounded.two_pow_size 0 (2 * e)).mono fun z => le_of_eq (by ring_nf)
  have hsig : PolyBounded fun z : ℕ => sigma I z := polyBounded_sigmaFun (Csig I)
  have hs₁ : PolyBounded fun z : ℕ => s₁ I z :=
    PolyBounded.eval _ ((PolyBounded.size.const_mul 4).add_const 1)
  have hp : PolyBounded fun z : ℕ => pArg I A z := by
    unfold pArg
    exact ((((PolyBounded.size.const_mul 4).add_const 1).add
      ((PolyBounded.const _).add (((PolyBounded.size.comp hsig).const_mul 4).add_const 1)
        |>.add_const 1)).add_const 1)
  have hw : PolyBounded fun z : ℕ => wSize I A z := by
    refine ((PolyBounded.eval A.samplerProg.timeBound ((hs₁.add hp).add_const 1)).add
      (PolyBounded.eval A.compute.timeBound ((((hs₁.add ((PolyBounded.const I.C).mul
        ((PolyBounded.id.add_const 1).pow I.C))).add_const 1).add hp).add_const 1))).mono
      fun z => ?_
    exact max_le_add_of_nonneg (Nat.zero_le _) (Nat.zero_le _)
  have har : PolyBounded fun z : ℕ => arBound I A z z :=
    (PolyBounded.eval _ ((((hz.pow _).add hsig).add PolyBounded.id).add PolyBounded.id)).pow _
  have ht : PolyBounded fun z : ℕ => timeB I A R z z := by
    unfold timeB Repetition.arg
    simp only [Budget.uniform_S, Budget.uniform_d, Budget.uniform_D, Budget.uniform_B,
      Budget.uniform_k]
    exact PolyBounded.eval _ ((((((hpow2 _).add (hpow2 _)).add har).add har).add har).add har
      |>.add hw |>.add PolyBounded.id |>.add (PolyBounded.const _) |>.add (PolyBounded.const _)
      |>.add PolyBounded.id |>.add (PolyBounded.const _))
  have ha : PolyBounded fun z : ℕ => ansB I A R z z := by
    unfold ansB Repetition.ansArg
    exact PolyBounded.eval _ ((hpow2 _).add (hpow2 _))
  exact ht.add ha

/-- The polynomial `poly(n, λ)` of the compression theorem. -/
noncomputable def bound : Polynomial ℕ := (polyBounded_G I A R).poly

theorem timeB_le_bound (lam n : ℕ) : timeB I A R lam n ≤ (bound I A R).eval (n + lam) :=
  (timeB_le_G I A R lam n).trans ((polyBounded_G I A R).le_poly_eval _)

theorem ansB_le_bound (lam n : ℕ) : ansB I A R lam n ≤ (bound I A R).eval (n + lam) :=
  (ansB_le_G I A R lam n).trans ((polyBounded_G I A R).le_poly_eval _)

/-- The introspective verifier is within answer reduction's input budget. -/
theorem introOutput_within (V : Prog × Prog) (lam n : ℕ) :
    (I.output V lam).Within n (AnswerReduction.inBudget lam (mu I A) n) := by
  refine (I.within V lam n).mono ⟨?_, ?_, ?_, C_le_mu I A, ?_⟩ <;>
    simp only [Introspection.budget, AnswerReduction.inBudget, Introspection.ansBound,
      AnswerReduction.inAns]
  · exact Nat.pow_le_pow_right (by omega) (C_le_mu I A)
  · exact Nat.pow_le_pow_right (by omega) (C_le_mu I A)
  · exact Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by omega) (C_le_mu I A))
  · exact Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by omega) (C_le_mu I A))

theorem ansBound_le_inAns (lam n : ℕ) :
    Introspection.ansBound I.C lam n ≤ AnswerReduction.inAns lam (mu I A) n :=
  Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by omega) (C_le_mu I A))

/-- The answer-reduced verifier is within its bound. -/
theorem arOutput_within (V : Prog × Prog) (lam n : ℕ) :
    (arOutput I A (I.output V lam) lam).Within n
      (Budget.uniform (arBound I A lam n) (arDegree I A)) :=
  A.within (I.output V lam) lam (mu I A) (sigma I lam) n (introOutput_within I A V lam n)
    (size_le_sigma I V lam)

/-- The compressed verifier is within its bounds. -/
theorem output_within (V : Prog × Prog) (lam n : ℕ) :
    (output I A R V lam).Within n
      ⟨timeB I A R lam n, timeB I A R lam n, timeB I A R lam n, R.deg * (arDegree I A + 1),
        ansB I A R lam n⟩ := by
  have h := R.within (arOutput I A (I.output V lam) lam) lam (tau I A R) (beta I A) n _
    (arOutput_within I A V lam n)
  refine h.mono ⟨?_, ?_, ?_, le_rfl, le_rfl⟩ <;>
  · show R.bound.eval _ ≤ timeB I A R lam n
    unfold timeB
    exact polynomial_eval_mono _ (by
      unfold Repetition.arg
      have := arOutput_size_le I A V lam
      omega)

/-- The answer bound of the answer-reduced verifier is below the parse length handed to
repetition, for `λ ≥ 1` and `n ≥ 1`. -/
theorem arBound_le_parseBound {lam n : ℕ} (hl : 1 ≤ lam) (hn : 1 ≤ n) :
    arBound I A lam n ≤ Repetition.parseBound lam (beta I A) n := by
  have hz : 2 ≤ lam * n + 1 := by nlinarith
  have hs : sigma I lam ≤ sigma I (lam * n + 1) := sigma_mono I (by nlinarith)
  calc arBound I A lam n ≤
        (A.bound.eval ((lam * n + 1) ^ mu I A + sigma I (lam * n + 1) + (lam * n + 1) +
          (lam * n + 1))) ^ (mu I A + 1) :=
        Nat.pow_le_pow_left (polynomial_eval_mono _ (by
          unfold AnswerReduction.arg
          have h1 : lam ≤ lam * n + 1 := by nlinarith
          have h2 : n ≤ lam * n + 1 := by nlinarith
          omega)) _
    _ ≤ (lam * n + 1) ^ beta I A := arBound_le_pow I A _ hz
    _ ≤ _ := pow_le_reps hl _

/-! ## The value chain -/

/-- **Completeness of `Compress`**: the three completeness clauses chained. -/
theorem output_hasPerfectPCC (V : Verifier 7) (lam n : ℕ) (hB : V.IsBounded lam)
    (hn : C₀ I A R ≤ n) (h : V.HasPerfectPCC (2 ^ n) ((2 ^ n) ^ lam)) :
    (output I A R (V.sampler.prog, V.decider.prog) lam).HasPerfectPCC n (ansB I A R lam n) := by
  obtain ⟨h2, -, -, -, hC, -⟩ := C₀_spec I A R hn
  have hlam : 1 ≤ lam := by have := hB.two_le; omega
  have h₁ := I.completeness V lam n hB h
  have h₁' := (I.output _ lam).hasPerfectPCC_of_le (ansBound_le_inAns I A lam n) h₁
  have h₂ := A.completeness (I.output _ lam) lam (mu I A) (sigma I lam) n hC hlam (one_le_mu I A)
    (introOutput_within I A _ lam n) (decider_size_le_sigma I _ lam) h₁'
  have h₂' : (arOutput I A (I.output _ lam) lam).HasPerfectPCC n
      (Repetition.parseBound lam (beta I A) n) :=
    Verifier.hasPerfectPCC_of_le _ (arBound_le_parseBound I A hlam (by omega)) h₂
  exact R.completeness _ lam (tau I A R) (beta I A) n h₂'

/-- **Soundness of `Compress` in a value model**, value form: the three stages' soundness
clauses in the model, contrapositively, through the margins. The margins and the parameters are
the same in every model; only the clauses are the model's. -/
theorem output_val_le (ω : ValueModel) (hI : I.SoundIn ω) (hA : A.SoundIn ω) (hR : R.SoundIn ω)
    (V : Verifier 7) (lam n : ℕ) (hB : V.IsBounded lam) (hn : C₀ I A R ≤ n)
    (h : V.val ω (2 ^ n) ((2 ^ n) ^ lam) ≤ 1 / 2) :
    (output I A R (V.sampler.prog, V.decider.prog) lam).val ω n (ansB I A R lam n) ≤ 1 / 2 := by
  obtain ⟨h2, hC₁, hN₁, hN₂, hC, htau⟩ := C₀_spec I A R hn
  have hlam : 1 ≤ lam := by have := hB.two_le; omega
  -- the real parameters
  set x : ℝ := (lam : ℝ) * n with hx
  have hnx : (n : ℝ) ≤ x := by
    rw [hx]; exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast hlam)
  have hx1 : 1 ≤ x := le_trans (by exact_mod_cast (show 1 ≤ n by omega)) hnx
  have hx0 : 0 < x := by linarith
  set s : ℝ := (sigma I lam : ℝ) with hs
  have hs1 : 1 ≤ s := by rw [hs]; exact_mod_cast one_le_sigma I lam
  have hsx : s ≤ x ^ (K I : ℝ) := by
    have h1 : sigma I lam ≤ (lam * n) ^ K I :=
      (sigma_mono I (by nlinarith)).trans (sigma_le_pow I _ (by nlinarith))
    rw [hs, hx, Real.rpow_natCast]
    exact_mod_cast h1
  set ε₁ := eps1 I.a I.b x with hε₁
  set ε₂ := eps2 I.a I.b A.a A.b (mu I A) s x with hε₂
  have hε₁0 : 0 < ε₁ := eps1_pos I.one_le_a hx0
  have hε₂0 : 0 < ε₂ := eps2_pos I.one_le_a (by linarith) hx0
  have hε₂1 : ε₂ ≤ 1 := eps2_le_one I.one_le_a I.b_pos A.one_le_a A.b_pos hs1 hx1
  -- step 1: the introspective verifier has value at most `1 - ε₁`
  have h₁ : (I.output (V.sampler.prog, V.decider.prog) lam).val ω n
      (Introspection.ansBound I.C lam n) ≤ 1 - ε₁ := by
    by_contra hc
    push Not at hc
    have hsound := hI V lam n ε₁ hB (by omega) hε₁0 hc
    have hC₁' : (4 * I.a) ^ (1 / I.b) ≤ x := by
      have := Nat.le_ceil ((4 * I.a) ^ (1 / I.b))
      have : ((C₁ I : ℕ) : ℝ) ≤ n := by exact_mod_cast hC₁
      unfold C₁ at this
      linarith
    have hm := intro_margin I.one_le_a I.b_pos hx1 hC₁'
    unfold Introspection.delta at hsound
    linarith
  -- step 2: the answer-reduced verifier has value at most `1 - ε₂`
  have h₂ : (arOutput I A (I.output (V.sampler.prog, V.decider.prog) lam) lam).val ω n
      (arBound I A lam n) ≤ 1 - ε₂ := by
    by_contra hc
    push Not at hc
    have hsound := hA (I.output _ lam) lam (mu I A) (sigma I lam) n ε₂ hC h2 hlam
      (introOutput_within I A _ lam n) (decider_size_le_sigma I _ lam) hε₂0 hc
    have hN₁' : (N₁ I A : ℝ) ≤ x := le_trans (by exact_mod_cast hN₁) hnx
    have hm := ar_margin I.one_le_a A.b_pos (by linarith : 0 < s) hx0
      (margin_spec I A x hN₁' s hs1 hsx)
    have heq : (I.output (V.sampler.prog, V.decider.prog) lam).val ω n
        (AnswerReduction.inAns lam (mu I A) n) =
        (I.output (V.sampler.prog, V.decider.prog) lam).val ω n
          (Introspection.ansBound I.C lam n) :=
      (I.within _ lam n).val_eq ω (ansBound_le_inAns I A lam n)
    unfold AnswerReduction.delta at hsound
    rw [heq] at hsound
    linarith
  -- step 3: the same at the parse length
  have h₃ : (arOutput I A (I.output (V.sampler.prog, V.decider.prog) lam) lam).val ω n
      (Repetition.parseBound lam (beta I A) n) ≤ 1 - ε₂ := by
    rwa [(arOutput_within I A _ lam n).val_eq ω (arBound_le_parseBound I A hlam (by omega))]
  -- step 4: repetition
  have h₄ := hR _ lam (tau I A R) (beta I A) n ε₂ hε₂0 hε₂1 h₃
  refine h₄.trans ?_
  have hz : (tau I A R : ℝ) ≤ ((lam * n + 1 : ℕ) : ℝ) := by
    have : tau I A R ≤ lam * n + 1 := by nlinarith
    exact_mod_cast this
  have hxz : x ≤ ((lam * n + 1 : ℕ) : ℝ) := by rw [hx]; push_cast; linarith
  have hlow : ((lam * n + 1 : ℕ) : ℝ) ^ (-(P I A : ℝ)) ≤ ε₂ := by
    refine le_trans ?_ (eps2_lower_spec I A x (le_trans (by exact_mod_cast hN₂) hnx) s hs1 hsx)
    rw [Real.rpow_neg hx0.le, Real.rpow_neg (by positivity)]
    exact inv_anti₀ (Real.rpow_pos_of_pos hx0 _) (Real.rpow_le_rpow hx0.le hxz (by positivity))
  have hk : ((lam * n + 1 : ℕ) : ℝ) ^ tau I A R ≤ (Repetition.reps lam (tau I A R) n : ℝ) := by
    exact_mod_cast pow_le_reps hlam (tau I A R)
  have hBle : (Repetition.parseBound lam (beta I A) n : ℝ) ≤
      ((lam * n + 1 : ℕ) : ℝ) ^ (6 * beta I A) := by
    exact_mod_cast parseBound_le hlam (by omega) (beta I A)
  exact tau_spec I A R _ hz _ hk _ (by positivity) hBle ε₂ hε₂0 hlow

/-- **Soundness of `Compress`**, value form: `output_val_le` in the tensor-product model, where
the stages' own soundness fields are the clauses. -/
theorem output_valStar_le (V : Verifier 7) (lam n : ℕ) (hB : V.IsBounded lam)
    (hn : C₀ I A R ≤ n) (h : V.valStar (2 ^ n) ((2 ^ n) ^ lam) ≤ 1 / 2) :
    (output I A R (V.sampler.prog, V.decider.prog) lam).valStar n (ansB I A R lam n) ≤ 1 / 2 :=
  output_val_le I A R .tensor I.soundIn_tensor A.soundIn_tensor R.soundIn_tensor V lam n hB hn h

end MIPRE.Pipeline

namespace MIPRE

open Cost

/-- **The compression theorem from its stages** (blueprint `thm:compression`, proof): an
`Introspection 7`, an `AnswerReduction 5` and a `Repetition 7` give a `GapCompression`. -/
noncomputable def GapCompression.ofPipeline (I : Introspection 7) (A : AnswerReduction 5)
    (R : Repetition 7) : GapCompression where
  C₀ := Pipeline.C₀ I A R
  sampler := Pipeline.sampler I A R
  samplerProg := Pipeline.samplerProg I A R
  samplerProg_eq := Pipeline.samplerProg_eq I A R
  compress := Pipeline.compress I A R
  output := Pipeline.output I A R
  output_sampler := Pipeline.output_sampler I A R
  output_decider := Pipeline.output_decider I A R
  bound := Pipeline.bound I A R
  deg := R.deg * (Pipeline.arDegree I A + 1)
  sampler_time lam n := by
    have h := (Pipeline.output_within I A R (.nil, .nil) lam n).sampler_time
    rw [Pipeline.output_sampler] at h
    exact h.mono (Pipeline.timeB_le_bound I A R lam n) le_rfl
  sampler_dim lam n := by
    have h := (Pipeline.output_within I A R (.nil, .nil) lam n).sampler_dim
    rw [Pipeline.output_sampler] at h
    exact h.trans (Pipeline.timeB_le_bound I A R lam n)
  decider_time V lam n :=
    (Pipeline.output_within I A R V lam n).decider_time.mono
      (Pipeline.timeB_le_bound I A R lam n) le_rfl
  output_rejects_long V lam n x y a b hlen :=
    Verifier.RejectsLong.mono (Pipeline.ansB_le_bound I A R lam n)
      (Pipeline.output_within I A R V lam n).rejectsLong x y a b hlen
  completeness V lam n hB hn h :=
    Verifier.hasPerfectPCC_of_le _ (Pipeline.ansB_le_bound I A R lam n)
      (Pipeline.output_hasPerfectPCC I A R V lam n hB hn h)
  soundness V lam n hB hn h := by
    rw [(Pipeline.output_within I A R _ lam n).valStar_eq (Pipeline.ansB_le_bound I A R lam n)]
    exact Pipeline.output_valStar_le I A R V lam n hB hn h

/-- **The composed compression is sound in every value model in which its three stages are**
(item (c) of Phase 1 of `planning/mipco-track.md`). In the tensor-product model the stages'
own fields are the three clauses, and this is `GapCompression.sound_tensor`; in the
commuting-operator model it reduces the one hypothesis of the conditional `MIP^co = coRE` to the
three stages' clauses in `ω_co`. -/
theorem GapCompression.ofPipeline_sound {I : Introspection 7} {A : AnswerReduction 5}
    {R : Repetition 7} {ω : ValueModel} (hI : I.SoundIn ω) (hA : A.SoundIn ω)
    (hR : R.SoundIn ω) : (GapCompression.ofPipeline I A R).Sound ω := by
  intro V lam n hB hn h
  show (Pipeline.output I A R (V.sampler.prog, V.decider.prog) lam).val ω n
    ((Pipeline.bound I A R).eval (n + lam)) ≤ 1 / 2
  rw [(Pipeline.output_within I A R _ lam n).val_eq ω (Pipeline.ansB_le_bound I A R lam n)]
  exact Pipeline.output_val_le I A R ω hI hA hR V lam n hB hn h

end MIPRE

end

/- MIPRE.Tailored.Compose -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/



section

/-!
# Tailored compression from its three stages

Phase 5 of `planning/aldous-lyons-track.md`; paper II, `thm:h_level_compression` (II:5643), in
value form. `TailoredGapCompression.ofTailoredPipeline` composes question reduction
(`TailoredIntrospection 7`), answer reduction (`TailoredAnswerReduction 5`) and parallel
repetition (`TailoredRepetition 7`) into a `TailoredGapCompression 7`, along the route of the
existing pipeline's `GapCompression.ofPipeline` (`MIPRE/Foundations/Pipeline/Compress.lean`),
whose margins (`MIPRE/Foundations/Pipeline/Margin.lean`) it reuses.

What differs from the existing composition:

* every verifier has three programs, so the size parameter `σ(λ)` dominates the sizes of the
  introspective sampler, answer-length calculator and linear-constraints processor, and the
  accounting carries a third program in every line;
* the compressed answer-length calculator depends on `λ` only: it is repetition's calculator on
  the answer-reduced sampler and calculator at `λ`, which depend on `λ` only;
* completeness is read in perfect ZPC strategies, and the chain has no answer bounds to adjust;
* repetition reads its input's lengths from the calculator, so the parse exponent `β` becomes an
  exponent bounding the answer-reduced lengths, `B(λ, n) ≤ (λn + 1)^β`, which `τ` is chosen
  against.
-/

namespace MIPRE.Tailored

open Cost

namespace TailoredVerifier

variable {ℓ : ℕ} {V : TailoredVerifier ℓ}

theorem Within.mono {n : ℕ} {R R' : Budget} (h : V.Within n R) (hle : R.Le R') :
    V.Within n R' :=
  ⟨h.1.mono hle.1 hle.2.2.2.1, h.2.1.trans hle.2.1, h.2.2.1.mono hle.2.2.1 hle.2.2.2.1,
    h.2.2.2.1.mono hle.2.2.1 hle.2.2.2.1,
    fun x κ k hk => (h.2.2.2.2 x κ k hk).trans hle.2.2.2.2⟩

end TailoredVerifier

namespace Compose

open Polynomial

/-! ## The size of a program computed from `λ` -/

/-- The coefficient of the monomial bound on the size of `f λ`. -/
noncomputable def coefOf (f : PolyTimeFun ℕ Prog) : ℕ :=
  (∑ i ∈ Finset.range (f.timeBound.natDegree + 1), f.timeBound.coeff i) *
    4 ^ f.timeBound.natDegree

/-- `|f λ| ≤ c (λ + 1)^d` for a polynomial-time `f`. -/
theorem esize_le_coefOf (f : PolyTimeFun ℕ Prog) (lam : ℕ) :
    esize (f lam) ≤ coefOf f * (lam + 1) ^ f.timeBound.natDegree := by
  have hs : 4 * Nat.size lam + 1 ≤ 4 * (lam + 1) := by
    have := Nat.size_le.mpr (Nat.lt_two_pow_self (n := lam)); omega
  refine (f.esize_apply_le lam).trans ((polynomial_eval_mono _ (esize_nat_le lam)).trans
    ((polynomial_eval_mono _ hs).trans ((polynomial_eval_le_sum_coeff_mul_pow _
      (by omega)).trans (le_of_eq ?_))))
  rw [coefOf, mul_pow, Nat.mul_assoc]

/-- `|f λ| ≤ poly(|λ|)`, the bound monotone in `λ`. -/
noncomputable def sizeOf (f : PolyTimeFun ℕ Prog) (lam : ℕ) : ℕ :=
  f.timeBound.eval (4 * Nat.size lam + 1)

theorem esize_le_sizeOf (f : PolyTimeFun ℕ Prog) (lam : ℕ) : esize (f lam) ≤ sizeOf f lam :=
  (f.esize_apply_le lam).trans (polynomial_eval_mono _ (esize_nat_le lam))

theorem polyBounded_sizeOf (f : PolyTimeFun ℕ Prog) : PolyBounded (sizeOf f) :=
  PolyBounded.eval _ ((PolyBounded.size.const_mul 4).add_const 1)

/-! ## The parameters -/

variable (I : TailoredIntrospection 7) (A : TailoredAnswerReduction 5) (R : TailoredRepetition 7)

/-- The exponent of `σ`: `C_σ (λ + 1)^{C_σ}` dominates the sizes of the three introspective
programs. -/
noncomputable def Csig : ℕ :=
  I.C + coefOf I.samplerProg + I.samplerProg.timeBound.natDegree + coefOf I.lenProg +
    I.lenProg.timeBound.natDegree

theorem mul_pow_le_Csig {c d : ℕ} (hc : c ≤ Csig I) (hd : d ≤ Csig I) (lam : ℕ) :
    c * (lam + 1) ^ d ≤ Csig I * (lam + 1) ^ Csig I :=
  Nat.mul_le_mul hc (Nat.pow_le_pow_right (by omega) hd)

/-- `σ(λ)`. -/
noncomputable def sigma (lam : ℕ) : ℕ := MIPRE.Pipeline.sigmaFun (Csig I) lam

theorem le_sigma {c d : ℕ} (hc : c ≤ Csig I) (hd : d ≤ Csig I) (lam : ℕ) :
    c * (lam + 1) ^ d ≤ sigma I lam :=
  (mul_pow_le_Csig I hc hd lam).trans (MIPRE.Pipeline.le_sigmaFun _ _)

/-- **The introspective verifier is within `σ(λ)`**: all three of its programs. -/
theorem size_le_sigma (V : Prog × Prog × Prog) (lam : ℕ) :
    (I.output V lam).size ≤ sigma I lam := by
  refine max_le ?_ (max_le ?_ ?_)
  · show esize (I.output V lam).sampler.prog ≤ _
    rw [I.output_sampler, ← I.samplerProg_eq]
    exact (esize_le_coefOf _ lam).trans (le_sigma I (by unfold Csig; omega)
      (by unfold Csig; omega) lam)
  · show esize (I.output V lam).len.prog ≤ _
    rw [I.output_len, ← I.lenProg_eq]
    exact (esize_le_coefOf _ lam).trans (le_sigma I (by unfold Csig; omega)
      (by unfold Csig; omega) lam)
  · exact (I.lp_size V lam).trans (le_sigma I (by unfold Csig; omega) (by unfold Csig; omega) lam)

theorem one_le_sigma (lam : ℕ) : 1 ≤ sigma I lam := MIPRE.Pipeline.one_le_sigmaFun _ _

theorem sigma_mono {m n : ℕ} (h : m ≤ n) : sigma I m ≤ sigma I n :=
  MIPRE.Pipeline.sigmaFun_mono _ h

/-- The exponent `K` with `σ(z) ≤ z^K` for `z ≥ 2`. -/
noncomputable def K : ℕ := (MIPRE.Pipeline.polyBounded_sigmaFun (Csig I)).exists_le_pow.choose

theorem sigma_le_pow : ∀ z, 2 ≤ z → sigma I z ≤ z ^ K I :=
  (MIPRE.Pipeline.polyBounded_sigmaFun (Csig I)).exists_le_pow.choose_spec

/-- `μ`, from the margin claim, at least `C + 1`. -/
noncomputable def mu : ℕ :=
  (MIPRE.Pipeline.exists_mu (b₁ := I.b) I.one_le_a A.one_le_a A.b_pos (K I) (I.C + 1)).choose

theorem C_succ_le_mu : I.C + 1 ≤ mu I A :=
  (MIPRE.Pipeline.exists_mu (b₁ := I.b) I.one_le_a A.one_le_a A.b_pos (K I)
    (I.C + 1)).choose_spec.1

theorem C_le_mu : I.C ≤ mu I A := (Nat.le_succ _).trans (C_succ_le_mu I A)

theorem one_le_mu : 1 ≤ mu I A := (Nat.le_add_left 1 _).trans (C_succ_le_mu I A)

/-- The threshold of the margin claim. -/
noncomputable def N₁ : ℕ :=
  (MIPRE.Pipeline.exists_mu (b₁ := I.b) I.one_le_a A.one_le_a A.b_pos (K I)
    (I.C + 1)).choose_spec.2.choose

theorem margin_spec : ∀ x : ℝ, (N₁ I A : ℝ) ≤ x → ∀ s : ℝ, 1 ≤ s → s ≤ x ^ (K I : ℝ) →
    s ^ A.a * x ^ (-((mu I A : ℝ) * A.b)) < MIPRE.Pipeline.eps1 I.a I.b x / 2 :=
  (MIPRE.Pipeline.exists_mu (b₁ := I.b) I.one_le_a A.one_le_a A.b_pos (K I)
    (I.C + 1)).choose_spec.2.choose_spec

theorem polyBounded_arBound :
    PolyBounded fun z => (A.bound.eval (z ^ mu I A + sigma I z + z + z)) ^ (mu I A + 1) :=
  (PolyBounded.eval A.bound ((((PolyBounded.id.pow _).add
    (MIPRE.Pipeline.polyBounded_sigmaFun (Csig I))).add PolyBounded.id).add PolyBounded.id)).pow _

/-- `β`, an exponent bounding the answer-reduced lengths: `B(λ, n) ≤ (λn + 1)^β`. -/
noncomputable def beta : ℕ := (polyBounded_arBound I A).exists_le_pow.choose

theorem arBound_le_pow :
    ∀ z, 2 ≤ z → (A.bound.eval (z ^ mu I A + sigma I z + z + z)) ^ (mu I A + 1) ≤ z ^ beta I A :=
  (polyBounded_arBound I A).exists_le_pow.choose_spec

/-- `P`, with `ε₂ ≥ x^{-P}`. -/
noncomputable def P : ℕ :=
  (MIPRE.Pipeline.exists_eps2_lower I.one_le_a I.b_pos A.one_le_a A.b_pos (mu I A)
    (K I)).choose

/-- The threshold of the lower bound on `ε₂`. -/
noncomputable def N₂ : ℕ :=
  (MIPRE.Pipeline.exists_eps2_lower I.one_le_a I.b_pos A.one_le_a A.b_pos (mu I A)
    (K I)).choose_spec.choose

theorem eps2_lower_spec : ∀ x : ℝ, (N₂ I A : ℝ) ≤ x → ∀ s : ℝ, 1 ≤ s → s ≤ x ^ (K I : ℝ) →
    x ^ (-(P I A : ℝ)) ≤ MIPRE.Pipeline.eps2 I.a I.b A.a A.b (mu I A) s x :=
  (MIPRE.Pipeline.exists_eps2_lower I.one_le_a I.b_pos A.one_le_a A.b_pos (mu I A)
    (K I)).choose_spec.choose_spec

/-- `τ`, the repetition exponent, against the lengths `B(λ, n) ≤ (λn + 1)^β`. -/
noncomputable def tau : ℕ := (MIPRE.Pipeline.exists_tau R.c_pos (P I A) (beta I A)).choose

theorem tau_spec : ∀ z : ℝ, (tau I A R : ℝ) ≤ z → ∀ k : ℝ, z ^ tau I A R ≤ k →
    ∀ B : ℝ, 0 ≤ B → B ≤ z ^ beta I A → ∀ ε : ℝ, 0 < ε → z ^ (-(P I A : ℝ)) ≤ ε →
    Real.exp (-(R.c * ε ^ 13 * k / (B + 1))) ≤ 1 / 2 :=
  (MIPRE.Pipeline.exists_tau R.c_pos (P I A) (beta I A)).choose_spec

/-- The threshold of the introspection margin, `⌈(4a)^{1/b}⌉`. -/
noncomputable def C₁ : ℕ := ⌈(4 * I.a) ^ (1 / I.b)⌉₊

/-- `C₀`, the threshold of the compression theorem. -/
noncomputable def C₀ : ℕ :=
  max (max (max 2 (C₁ I)) (max (N₁ I A) (N₂ I A))) (max A.C (tau I A R))

theorem C₀_spec {n : ℕ} (hn : C₀ I A R ≤ n) :
    2 ≤ n ∧ C₁ I ≤ n ∧ N₁ I A ≤ n ∧ N₂ I A ≤ n ∧ A.C ≤ n ∧ tau I A R ≤ n := by
  unfold C₀ at hn
  omega

/-! ## The data -/

/-- The answer-reduced verifier at `λ`, at level `7 = max (5 + 2) 5`. -/
noncomputable def arOutput (V : Prog × Prog × Prog) (lam : ℕ) : TailoredVerifier 7 :=
  A.output (I.output V lam) lam (mu I A) (sigma I lam)

/-- The answer-reduced sampler at `λ`, which depends on `λ` only. -/
noncomputable def arSampler (lam : ℕ) : CL.Sampler 7 :=
  A.sampler (I.sampler lam) lam (mu I A) (sigma I lam)

/-- The answer-reduced calculator at `λ`. -/
noncomputable def arLen (lam : ℕ) : Decider := A.len lam (mu I A) (sigma I lam)

theorem arOutput_sampler (V : Prog × Prog × Prog) (lam : ℕ) :
    (arOutput I A V lam).sampler = arSampler I A lam := by
  rw [arOutput, A.output_sampler, I.output_sampler, arSampler]

theorem arOutput_len (V : Prog × Prog × Prog) (lam : ℕ) :
    (arOutput I A V lam).len = arLen I A lam := A.output_len _ _ _ _

/-- The parameters `(λ, μ, σ(λ))`, as a polynomial-time function of `λ`. -/
noncomputable def paramsF : PolyTimeFun ℕ (ℕ × ℕ × ℕ) :=
  (PolyTimeFun.id ℕ).pair ((PolyTimeFun.const (mu I A)).pair
    (MIPRE.Pipeline.sigmaFun (Csig I)))

theorem paramsF_apply (lam : ℕ) : paramsF I A lam = (lam, mu I A, sigma I lam) := rfl

/-- The answer-reduced sampler's program, from `λ`. -/
noncomputable def arSamplerProg : PolyTimeFun ℕ Prog :=
  A.samplerProg.comp (I.samplerProg.pair (paramsF I A))

theorem arSamplerProg_eq (lam : ℕ) : arSamplerProg I A lam = (arSampler I A lam).prog := by
  simp only [arSamplerProg, PolyTimeFun.comp_apply, PolyTimeFun.pair_apply, paramsF_apply]
  rw [I.samplerProg_eq, A.samplerProg_eq]
  rfl

/-- The answer-reduced calculator's program, from `λ`. -/
noncomputable def arLenProg : PolyTimeFun ℕ Prog := A.lenProg.comp (paramsF I A)

theorem arLenProg_eq (lam : ℕ) : arLenProg I A lam = (arLen I A lam).prog := by
  simp only [arLenProg, PolyTimeFun.comp_apply, paramsF_apply]
  exact A.lenProg_eq _ _ _

/-- The compressed sampler `S^λ`. -/
noncomputable def sampler (lam : ℕ) : CL.Sampler 7 :=
  R.sampler (arSampler I A lam) lam (tau I A R)

/-- Its program, as a polynomial-time function of `λ`. -/
noncomputable def samplerProg : PolyTimeFun ℕ Prog :=
  R.samplerProg.comp ((arSamplerProg I A).pair
    ((PolyTimeFun.id ℕ).pair (PolyTimeFun.const (tau I A R))))

theorem samplerProg_eq (lam : ℕ) : samplerProg I A R lam = (sampler I A R lam).prog := by
  simp only [samplerProg, PolyTimeFun.comp_apply, PolyTimeFun.pair_apply, PolyTimeFun.id_apply,
    PolyTimeFun.const_apply]
  rw [arSamplerProg_eq, R.samplerProg_eq]
  rfl

/-- The compressed answer-length calculator `L^λ`. -/
noncomputable def len (lam : ℕ) : Decider :=
  R.len (arSampler I A lam) (arLen I A lam) lam (tau I A R)

/-- Its program, as a polynomial-time function of `λ`. -/
noncomputable def lenProg : PolyTimeFun ℕ Prog :=
  R.lenProg.comp ((arSamplerProg I A).pair ((arLenProg I A).pair
    ((PolyTimeFun.id ℕ).pair (PolyTimeFun.const (tau I A R)))))

theorem lenProg_eq (lam : ℕ) : lenProg I A R lam = (len I A R lam).prog := by
  simp only [lenProg, PolyTimeFun.comp_apply, PolyTimeFun.pair_apply, PolyTimeFun.id_apply,
    PolyTimeFun.const_apply]
  rw [arSamplerProg_eq, arLenProg_eq, R.lenProg_eq]
  rfl

/-- `Compress`: the program of the compressed linear-constraints processor, from the input's
three programs and `λ`. -/
noncomputable def compress : PolyTimeFun ((Prog × Prog × Prog) × ℕ) Prog :=
  let lamF : PolyTimeFun ((Prog × Prog × Prog) × ℕ) ℕ := PolyTimeFun.snd
  let params := (paramsF I A).comp lamF
  let P₂ := A.compute.comp
    (((I.samplerProg.comp lamF).pair ((I.lenProg.comp lamF).pair I.compute)).pair params)
  R.compute.comp ((((arSamplerProg I A).comp lamF).pair (((arLenProg I A).comp lamF).pair P₂)).pair
    (lamF.pair (PolyTimeFun.const (tau I A R))))

/-- The output of `Compress`. -/
noncomputable def output (V : Prog × Prog × Prog) (lam : ℕ) : TailoredVerifier 7 :=
  R.output (arOutput I A V lam) lam (tau I A R)

theorem output_sampler (V : Prog × Prog × Prog) (lam : ℕ) :
    (output I A R V lam).sampler = sampler I A R lam := by
  rw [output, R.output_sampler, arOutput_sampler, sampler]

theorem output_len (V : Prog × Prog × Prog) (lam : ℕ) :
    (output I A R V lam).len = len I A R lam := by
  rw [output, R.output_len, arOutput_sampler, arOutput_len, len]

theorem arOutput_progs (V : Prog × Prog × Prog) (lam : ℕ) :
    (arOutput I A V lam).progs = (arSamplerProg I A lam, arLenProg I A lam,
      A.compute ((I.samplerProg lam, I.lenProg lam, I.compute (V, lam)), lam, mu I A,
        sigma I lam)) := by
  rw [TailoredVerifier.progs, arOutput_sampler, arOutput_len, ← arSamplerProg_eq,
    ← arLenProg_eq, arOutput, A.output_lp, TailoredVerifier.progs, I.output_sampler,
    I.output_len, I.output_lp, I.samplerProg_eq, I.lenProg_eq]

theorem output_lp (V : Prog × Prog × Prog) (lam : ℕ) :
    (output I A R V lam).lp.prog = compress I A R (V, lam) := by
  rw [output, R.output_lp, arOutput_progs]
  rfl

/-! ## The accounting -/

/-- A bound on the size of the encoded parameters `(λ, μ, σ(λ))`. -/
noncomputable def pArg (lam : ℕ) : ℕ :=
  4 * Nat.size lam + 1 + (esize (mu I A) + (4 * Nat.size (sigma I lam) + 1) + 1) + 1

theorem esize_params_le (lam : ℕ) : esize (lam, mu I A, sigma I lam) ≤ pArg I A lam := by
  simp only [esize_prod, pArg]
  have := esize_nat_le lam
  have := esize_nat_le (sigma I lam)
  omega

/-- A bound on the size of the answer-reduced verifier, as a function of `λ`. -/
noncomputable def wSize (lam : ℕ) : ℕ :=
  A.samplerProg.timeBound.eval (sizeOf I.samplerProg lam + pArg I A lam + 1) +
    A.lenProg.timeBound.eval (pArg I A lam) +
    A.compute.timeBound.eval (sizeOf I.samplerProg lam + sizeOf I.lenProg lam +
      I.C * (lam + 1) ^ I.C + 2 + pArg I A lam + 1)

theorem arOutput_size_le (V : Prog × Prog × Prog) (lam : ℕ) :
    (arOutput I A V lam).size ≤ wSize I A lam := by
  have hp := esize_params_le I A lam
  have hS := esize_le_sizeOf I.samplerProg lam
  have hL := esize_le_sizeOf I.lenProg lam
  have hP : esize (I.compute (V, lam)) ≤ I.C * (lam + 1) ^ I.C := by
    rw [← I.output_lp]; exact I.lp_size V lam
  have hprogs := arOutput_progs I A V lam
  simp only [TailoredVerifier.progs, Prod.mk.injEq] at hprogs
  obtain ⟨e1, e2, e3⟩ := hprogs
  refine max_le ?_ (max_le ?_ ?_)
  · show esize (arOutput I A V lam).sampler.prog ≤ _
    rw [e1, arSamplerProg, PolyTimeFun.comp_apply, PolyTimeFun.pair_apply, paramsF_apply]
    have hx : esize (I.samplerProg lam, lam, mu I A, sigma I lam) ≤
        sizeOf I.samplerProg lam + pArg I A lam + 1 := by
      simp only [esize_prod] at hp ⊢; omega
    refine (A.samplerProg.esize_apply_le _).trans ((polynomial_eval_mono _ hx).trans ?_)
    unfold wSize; omega
  · show esize (arOutput I A V lam).len.prog ≤ _
    rw [e2, arLenProg, PolyTimeFun.comp_apply, paramsF_apply]
    refine (A.lenProg.esize_apply_le _).trans ((polynomial_eval_mono _ hp).trans ?_)
    unfold wSize; omega
  · show esize (arOutput I A V lam).lp.prog ≤ _
    rw [e3]
    have hx : esize ((I.samplerProg lam, I.lenProg lam, I.compute (V, lam)), lam, mu I A,
        sigma I lam) ≤ sizeOf I.samplerProg lam + sizeOf I.lenProg lam +
          I.C * (lam + 1) ^ I.C + 2 + pArg I A lam + 1 := by
      simp only [esize_prod] at hp ⊢; omega
    refine (A.compute.esize_apply_le _).trans ((polynomial_eval_mono _ hx).trans ?_)
    unfold wSize; omega

/-- The bound of the answer-reduced verifier at `(λ, n)`. -/
noncomputable def arBound (lam n : ℕ) : ℕ :=
  AnswerReduction.outBound A.bound lam (mu I A) (sigma I lam) n

/-- The answer-reduced verifier's input-size degree. -/
noncomputable def arDegree : ℕ := AnswerReduction.outDegree A.deg (mu I A)

/-- The running-time bound of the compressed verifier at `(λ, n)`. -/
noncomputable def timeB (lam n : ℕ) : ℕ :=
  R.bound.eval (TailoredRepetition.arg lam (tau I A R) n
    (Budget.uniform (arBound I A lam n) (arDegree I A)) (wSize I A lam))

/-- The length bound of the compressed verifier at `(λ, n)`. -/
noncomputable def lenB (lam n : ℕ) : ℕ := Repetition.reps lam (tau I A R) n * arBound I A lam n

/-- Both bounds, as one function of `z = n + λ`. -/
noncomputable def G (z : ℕ) : ℕ := timeB I A R z z + lenB I A R z z

attribute [local gcongr] polynomial_eval_mono Nat.size_le_size MIPRE.Pipeline.sigmaFun_mono

theorem arBound_mono {lam n lam' n' : ℕ} (hl : lam ≤ lam') (hn : n ≤ n') :
    arBound I A lam n ≤ arBound I A lam' n' := by
  unfold arBound AnswerReduction.outBound AnswerReduction.arg sigma
  gcongr

theorem timeB_mono {lam n lam' n' : ℕ} (hl : lam ≤ lam') (hn : n ≤ n') :
    timeB I A R lam n ≤ timeB I A R lam' n' := by
  have ha := arBound_mono I A hl hn
  unfold timeB TailoredRepetition.arg Repetition.reps wSize pArg sizeOf sigma
  simp only [Budget.uniform_S, Budget.uniform_d, Budget.uniform_D, Budget.uniform_B,
    Budget.uniform_k]
  gcongr
  decide

theorem lenB_mono {lam n lam' n' : ℕ} (hl : lam ≤ lam') (hn : n ≤ n') :
    lenB I A R lam n ≤ lenB I A R lam' n' := by
  unfold lenB Repetition.reps
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (by gcongr))
    (arBound_mono I A hl hn)

theorem timeB_le_G (lam n : ℕ) : timeB I A R lam n ≤ G I A R (n + lam) :=
  (timeB_mono I A R (by omega) (by omega)).trans (Nat.le_add_right _ _)

theorem lenB_le_G (lam n : ℕ) : lenB I A R lam n ≤ G I A R (n + lam) :=
  (lenB_mono I A R (by omega) (by omega)).trans (Nat.le_add_left _ _)

theorem polyBounded_G : PolyBounded (G I A R) := by
  have hz : PolyBounded fun z : ℕ => z * z + 1 := (PolyBounded.id.mul PolyBounded.id).add_const 1
  have hpow2 : ∀ e : ℕ, PolyBounded fun z : ℕ => 2 ^ (e * (Nat.size z + Nat.size z)) := fun e =>
    (PolyBounded.two_pow_size 0 (2 * e)).mono fun z => le_of_eq (by ring_nf)
  have hsig : PolyBounded fun z : ℕ => sigma I z := MIPRE.Pipeline.polyBounded_sigmaFun (Csig I)
  have hp : PolyBounded fun z : ℕ => pArg I A z := by
    unfold pArg
    exact ((((PolyBounded.size.const_mul 4).add_const 1).add
      ((PolyBounded.const _).add (((PolyBounded.size.comp hsig).const_mul 4).add_const 1)
        |>.add_const 1)).add_const 1)
  have hS := polyBounded_sizeOf I.samplerProg
  have hL := polyBounded_sizeOf I.lenProg
  have hw : PolyBounded fun z : ℕ => wSize I A z := by
    unfold wSize
    exact ((PolyBounded.eval _ ((hS.add hp).add_const 1)).add (PolyBounded.eval _ hp)).add
      (PolyBounded.eval _ (((((hS.add hL).add ((PolyBounded.const I.C).mul
        ((PolyBounded.id.add_const 1).pow I.C))).add_const 2).add hp).add_const 1))
  have har : PolyBounded fun z : ℕ => arBound I A z z :=
    (PolyBounded.eval _ ((((hz.pow _).add hsig).add PolyBounded.id).add PolyBounded.id)).pow _
  have ht : PolyBounded fun z : ℕ => timeB I A R z z := by
    unfold timeB TailoredRepetition.arg
    simp only [Budget.uniform_S, Budget.uniform_d, Budget.uniform_D, Budget.uniform_B,
      Budget.uniform_k]
    exact PolyBounded.eval _ (((((((hpow2 _).add har).add har).add har).add har).add hw)
      |>.add PolyBounded.id |>.add (PolyBounded.const _) |>.add PolyBounded.id
      |>.add (PolyBounded.const _))
  have hl : PolyBounded fun z : ℕ => lenB I A R z z := by
    unfold lenB Repetition.reps
    exact (hpow2 _).mul har
  exact ht.add hl

/-- The polynomial `poly(n, λ)` of the compression theorem. -/
noncomputable def bound : Polynomial ℕ := (polyBounded_G I A R).poly

theorem timeB_le_bound (lam n : ℕ) : timeB I A R lam n ≤ (bound I A R).eval (n + lam) :=
  (timeB_le_G I A R lam n).trans ((polyBounded_G I A R).le_poly_eval _)

theorem lenB_le_bound (lam n : ℕ) : lenB I A R lam n ≤ (bound I A R).eval (n + lam) :=
  (lenB_le_G I A R lam n).trans ((polyBounded_G I A R).le_poly_eval _)

/-- The introspective verifier is within answer reduction's input budget. -/
theorem introOutput_within (V : Prog × Prog × Prog) (lam n : ℕ) :
    (I.output V lam).Within n (AnswerReduction.inBudget lam (mu I A) n) := by
  refine (I.within V lam n).mono ⟨?_, ?_, ?_, C_le_mu I A, ?_⟩ <;>
    simp only [Introspection.budget, AnswerReduction.inBudget, Introspection.ansBound,
      AnswerReduction.inAns]
  · exact Nat.pow_le_pow_right (by omega) (C_le_mu I A)
  · exact Nat.pow_le_pow_right (by omega) (C_le_mu I A)
  · exact Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by omega) (C_le_mu I A))
  · exact Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by omega) (C_le_mu I A))

/-- The answer-reduced verifier is within its bound. -/
theorem arOutput_within (V : Prog × Prog × Prog) (lam n : ℕ) :
    (arOutput I A V lam).Within n (Budget.uniform (arBound I A lam n) (arDegree I A)) :=
  A.within (I.output V lam) lam (mu I A) (sigma I lam) n (introOutput_within I A V lam n)
    (size_le_sigma I V lam)

/-- The compressed verifier is within its bounds. -/
theorem output_within (V : Prog × Prog × Prog) (lam n : ℕ) :
    (output I A R V lam).Within n
      ⟨timeB I A R lam n, timeB I A R lam n, timeB I A R lam n, R.deg * (arDegree I A + 1),
        lenB I A R lam n⟩ := by
  have h := R.within (arOutput I A V lam) lam (tau I A R) n _ (arOutput_within I A V lam n)
  have hs := arOutput_size_le I A V lam
  refine h.mono ⟨?_, ?_, ?_, le_rfl, le_rfl⟩ <;>
  · show R.bound.eval _ ≤ timeB I A R lam n
    unfold timeB
    exact polynomial_eval_mono _ (by unfold TailoredRepetition.arg; omega)

/-- `(λn + 1)^τ ≤ k(n)`, and the answer-reduced lengths are at most `(λn + 1)^β`. -/
theorem arBound_le_pow' {lam n : ℕ} (hl : 1 ≤ lam) (hn : 1 ≤ n) :
    arBound I A lam n ≤ (lam * n + 1) ^ beta I A := by
  have hz : 2 ≤ lam * n + 1 := by nlinarith
  have hs : sigma I lam ≤ sigma I (lam * n + 1) := sigma_mono I (by nlinarith)
  calc arBound I A lam n ≤
        (A.bound.eval ((lam * n + 1) ^ mu I A + sigma I (lam * n + 1) + (lam * n + 1) +
          (lam * n + 1))) ^ (mu I A + 1) :=
        Nat.pow_le_pow_left (polynomial_eval_mono _ (by
          unfold AnswerReduction.arg
          have h1 : lam ≤ lam * n + 1 := by nlinarith
          have h2 : n ≤ lam * n + 1 := by nlinarith
          omega)) _
    _ ≤ (lam * n + 1) ^ beta I A := arBound_le_pow I A _ hz

/-! ## The value chain -/

theorem one_le_of_isBounded {ℓ : ℕ} {V : TailoredVerifier ℓ} {lam : ℕ} (hB : V.IsBounded lam) :
    1 ≤ lam :=
  le_trans (le_trans (Data.size_pos _) (le_max_left _ _)) hB.2

/-- **Completeness of `Compress`**: the three completeness clauses chained. -/
theorem output_hasPerfectZPC (V : TailoredVerifier 7) (lam n : ℕ) (hB : V.IsBounded lam)
    (hn : C₀ I A R ≤ n) (h : V.HasPerfectZPC (2 ^ n)) :
    (output I A R V.progs lam).HasPerfectZPC n := by
  obtain ⟨-, -, -, -, hC, -⟩ := C₀_spec I A R hn
  have hlam := one_le_of_isBounded hB
  have h₁ := I.completeness V lam n hB h
  have h₂ := A.completeness (I.output V.progs lam) lam (mu I A) (sigma I lam) n hC hlam
    (one_le_mu I A) (introOutput_within I A _ lam n) (size_le_sigma I _ lam) h₁
  exact R.completeness _ lam (tau I A R) n h₂

/-- **Soundness of `Compress`**, value form: the three soundness clauses, contrapositively,
through the margins. -/
theorem output_valStar_le (V : TailoredVerifier 7) (lam n : ℕ) (hB : V.IsBounded lam)
    (hn : C₀ I A R ≤ n) (h : V.valStar (2 ^ n) ≤ 1 / 2) :
    (output I A R V.progs lam).valStar n ≤ 1 / 2 := by
  obtain ⟨h2, hC₁, hN₁, hN₂, hC, htau⟩ := C₀_spec I A R hn
  have hlam := one_le_of_isBounded hB
  set x : ℝ := (lam : ℝ) * n with hx
  have hnx : (n : ℝ) ≤ x := by
    rw [hx]; exact le_mul_of_one_le_left (by positivity) (by exact_mod_cast hlam)
  have hx1 : 1 ≤ x := le_trans (by exact_mod_cast (show 1 ≤ n by omega)) hnx
  have hx0 : 0 < x := by linarith
  set s : ℝ := (sigma I lam : ℝ) with hs
  have hs1 : 1 ≤ s := by rw [hs]; exact_mod_cast one_le_sigma I lam
  have hsx : s ≤ x ^ (K I : ℝ) := by
    have h1 : sigma I lam ≤ (lam * n) ^ K I :=
      (sigma_mono I (by nlinarith)).trans (sigma_le_pow I _ (by nlinarith))
    rw [hs, hx, Real.rpow_natCast]
    exact_mod_cast h1
  set ε₁ := MIPRE.Pipeline.eps1 I.a I.b x with hε₁
  set ε₂ := MIPRE.Pipeline.eps2 I.a I.b A.a A.b (mu I A) s x with hε₂
  have hε₁0 : 0 < ε₁ := MIPRE.Pipeline.eps1_pos I.one_le_a hx0
  have hε₂0 : 0 < ε₂ := MIPRE.Pipeline.eps2_pos I.one_le_a (by linarith) hx0
  have hε₂1 : ε₂ ≤ 1 :=
    MIPRE.Pipeline.eps2_le_one I.one_le_a I.b_pos A.one_le_a A.b_pos hs1 hx1
  -- step 1: the introspective verifier has value at most `1 - ε₁`
  have h₁ : (I.output V.progs lam).valStar n ≤ 1 - ε₁ := by
    by_contra hc
    push Not at hc
    have hsound := I.soundness V lam n ε₁ hB (by omega) hε₁0 hc
    have hC₁' : (4 * I.a) ^ (1 / I.b) ≤ x := by
      have := Nat.le_ceil ((4 * I.a) ^ (1 / I.b))
      have : ((C₁ I : ℕ) : ℝ) ≤ n := by exact_mod_cast hC₁
      unfold C₁ at this
      linarith
    have hm := MIPRE.Pipeline.intro_margin I.one_le_a I.b_pos hx1 hC₁'
    unfold Introspection.delta at hsound
    linarith
  -- step 2: the answer-reduced verifier has value at most `1 - ε₂`
  have h₂ : (arOutput I A V.progs lam).valStar n ≤ 1 - ε₂ := by
    by_contra hc
    push Not at hc
    have hsound := A.soundness (I.output V.progs lam) lam (mu I A) (sigma I lam) n ε₂ hC h2 hlam
      (introOutput_within I A _ lam n) (size_le_sigma I _ lam) hε₂0 hc
    have hN₁' : (N₁ I A : ℝ) ≤ x := le_trans (by exact_mod_cast hN₁) hnx
    have hm := MIPRE.Pipeline.ar_margin I.one_le_a A.b_pos (by linarith : 0 < s) hx0
      (margin_spec I A x hN₁' s hs1 hsx)
    unfold AnswerReduction.delta at hsound
    linarith
  -- step 3: repetition
  have hlen : LenBound (arOutput I A V.progs lam).len n (arBound I A lam n) :=
    (arOutput_within I A V.progs lam n).2.2.2.2
  have h₄ := R.soundness _ lam (tau I A R) n (arBound I A lam n) ε₂ hε₂0 hε₂1 hlen h₂
  refine h₄.trans ?_
  have hz : (tau I A R : ℝ) ≤ ((lam * n + 1 : ℕ) : ℝ) := by
    have : tau I A R ≤ lam * n + 1 := by nlinarith
    exact_mod_cast this
  have hxz : x ≤ ((lam * n + 1 : ℕ) : ℝ) := by rw [hx]; push_cast; linarith
  have hlow : ((lam * n + 1 : ℕ) : ℝ) ^ (-(P I A : ℝ)) ≤ ε₂ := by
    refine le_trans ?_ (eps2_lower_spec I A x (le_trans (by exact_mod_cast hN₂) hnx) s hs1 hsx)
    rw [Real.rpow_neg hx0.le, Real.rpow_neg (by positivity)]
    exact inv_anti₀ (Real.rpow_pos_of_pos hx0 _) (Real.rpow_le_rpow hx0.le hxz (by positivity))
  have hk : ((lam * n + 1 : ℕ) : ℝ) ^ tau I A R ≤ (Repetition.reps lam (tau I A R) n : ℝ) := by
    exact_mod_cast MIPRE.Pipeline.pow_le_reps hlam (tau I A R)
  have hBle : (arBound I A lam n : ℝ) ≤ ((lam * n + 1 : ℕ) : ℝ) ^ beta I A := by
    exact_mod_cast arBound_le_pow' I A hlam (by omega)
  exact tau_spec I A R _ hz _ hk _ (by positivity) hBle ε₂ hε₂0 hlow

end Compose

open Compose in
/-- **Tailored compression from its stages** (paper II, `thm:h_level_compression`, II:5643,
value form): a `TailoredIntrospection 7`, a `TailoredAnswerReduction 5` and a
`TailoredRepetition 7` give a `TailoredGapCompression 7`. -/
noncomputable def TailoredGapCompression.ofTailoredPipeline (I : TailoredIntrospection 7)
    (A : TailoredAnswerReduction 5) (R : TailoredRepetition 7) : TailoredGapCompression 7 where
  C₀ := Compose.C₀ I A R
  sampler := Compose.sampler I A R
  samplerProg := Compose.samplerProg I A R
  samplerProg_eq := Compose.samplerProg_eq I A R
  len := Compose.len I A R
  lenProg := Compose.lenProg I A R
  lenProg_eq := Compose.lenProg_eq I A R
  compress := Compose.compress I A R
  output := Compose.output I A R
  output_sampler := Compose.output_sampler I A R
  output_len := Compose.output_len I A R
  output_lp := Compose.output_lp I A R
  bound := Compose.bound I A R
  deg := R.deg * (Compose.arDegree I A + 1)
  sampler_time lam n := by
    have h := (Compose.output_within I A R (.nil, .nil, .nil) lam n).1
    rw [Compose.output_sampler] at h
    exact h.mono (Compose.timeB_le_bound I A R lam n) le_rfl
  sampler_dim lam n := by
    have h := (Compose.output_within I A R (.nil, .nil, .nil) lam n).2.1
    rw [Compose.output_sampler] at h
    exact h.trans (Compose.timeB_le_bound I A R lam n)
  len_time lam n := by
    have h := (Compose.output_within I A R (.nil, .nil, .nil) lam n).2.2.1
    rw [Compose.output_len] at h
    exact h.mono (Compose.timeB_le_bound I A R lam n) le_rfl
  lp_time V lam n :=
    (Compose.output_within I A R V lam n).2.2.2.1.mono (Compose.timeB_le_bound I A R lam n)
      le_rfl
  len_bound lam n := by
    have h := (Compose.output_within I A R (.nil, .nil, .nil) lam n).2.2.2.2
    rw [Compose.output_len] at h
    exact fun x κ k hk => (h x κ k hk).trans (Compose.lenB_le_bound I A R lam n)
  len_total lam n := by
    have hA := A.len_total (I.output (.nil, .nil, .nil) lam) lam (Compose.mu I A)
      (Compose.sigma I lam) n
    rw [← A.output_len, ← A.output_sampler] at hA
    have h := R.len_total (Compose.arOutput I A (.nil, .nil, .nil) lam) lam (Compose.tau I A R)
      n hA
    change LenTotal (Compose.output I A R (.nil, .nil, .nil) lam).len n
      ((Compose.output I A R (.nil, .nil, .nil) lam).sampler.dim n) at h
    rw [Compose.output_len, Compose.output_sampler] at h
    exact h
  completeness V lam n hB hn h := Compose.output_hasPerfectZPC I A R V lam n hB hn h
  soundness V lam n hB hn h := Compose.output_valStar_le I A R V lam n hB hn h

end MIPRE.Tailored

end


