-- Prove2me | solution 1 for Young.Hybrid.sum_pairs_div_eq
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T16:55:50.623394+00:00
-- url     : https://prove2.me/submissions/b485aff1-42fb-4d5e-9dca-e87e4ece4615

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_d3.hex_d8.Def_Young_Hybrid_Bootstrap
import Definitions.hex_fd.hex_50.Def_Young_Hybrid_CharDetect
import Definitions.hex_f6.hex_9b.Def_Young_Hybrid_Characters
import Definitions.hex_39.hex_73.Def_Young_Hybrid_ConductorSplit
import Definitions.hex_24.hex_2e.Def_Young_Hybrid_Delta2
import Definitions.hex_35.hex_1b.Def_Young_Hybrid_DeltaSep
import Definitions.hex_bb.hex_fa.Def_Young_Hybrid_Discrete
import Definitions.hex_36.hex_b3.Def_Young_Hybrid_Duality
import Definitions.hex_bd.hex_fd.Def_Young_Hybrid_DyadicPartition
import Definitions.hex_d9.hex_51.Def_Young_Hybrid_Gaussian
import Definitions.hex_9d.hex_07.Def_Young_Hybrid_GcdParam
import Definitions.hex_2b.hex_d0.Def_Young_Hybrid_HybridSieve
import Definitions.hex_ca.hex_40.Def_Young_Hybrid_Lemma54
import Definitions.hex_ce.hex_b9.Def_Young_Hybrid_MellinShift
import Definitions.hex_12.hex_13.Def_Young_Hybrid_MonoN
import Definitions.hex_a5.hex_02.Def_Young_Hybrid_MonoQ
import Definitions.hex_e3.hex_27.Def_Young_Hybrid_Norm
import Definitions.hex_0f.hex_e8.Def_Young_Hybrid_PrimeBlock
import Definitions.hex_fc.hex_57.Def_Young_Hybrid_Prop53Bound
import Definitions.hex_87.hex_f8.Def_Young_Hybrid_Prop53Chars
import Definitions.hex_b0.hex_f8.Def_Young_Hybrid_Prop53Expand
import Definitions.hex_5e.hex_7c.Def_Young_Hybrid_Prop53Regroup
import Definitions.hex_15.hex_24.Def_Young_Hybrid_Prop53Sep
import Definitions.hex_7e.hex_d8.Def_Young_Hybrid_Prop53Shift
import Definitions.hex_0d.hex_34.Def_Young_Hybrid_Reduction
import Definitions.hex_ff.hex_34.Def_Young_Hybrid_SInfty
import Definitions.hex_32.hex_fa.Def_Young_Hybrid_SInftyDetect
import Definitions.hex_64.hex_d3.Def_Young_Hybrid_SInftyDual
import Definitions.hex_85.hex_5f.Def_Young_Hybrid_SInftyLine
import Definitions.hex_b2.hex_96.Def_Young_Hybrid_SInftyMainShift
import Definitions.hex_04.hex_fe.Def_Young_Hybrid_SInftyPrim
import Definitions.hex_f8.hex_1c.Def_Young_Hybrid_SInftyReduce
import Definitions.hex_26.hex_94.Def_Young_Hybrid_Separation
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Definitions.hex_0f.hex_74.Def_Young_Hybrid_WHatDecay
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Theorems.hex_2f.hex_4f.Thm_Young_Hybrid_mem_pairs_iff
import Mathlib

/-!
# Reduced pairs in the shifted part of `O₊` (blueprint, Prop. 5.5, Step 8)

In the Möbius expansion the pairs satisfy `g₁e₁ ∣ a₁, a₂` and `g₂e₂ ∣ b₁, b₂`. Writing
`x = (g₁u₁, g₂u₂)`, `y = (g₁v₁, g₂v₂)` with reduced pairs `u, v ∈ pairs(N/(g₁g₂))`
(`sum_pairs_div_eq`), the cross terms become `m₁ = u₁v₂`, `m₂ = v₁u₂`, exactly the cross terms of
the pairs `u, v`. The integrand `H_∞` is then a sum of bilinear forms in the reduced coefficients
`A_u = 1[e₁ ∣ u₁, e₂ ∣ u₂, (g₁u₁, g₂u₂) ∈ pairs N] α_{(g₁u₁, g₂u₂)}` (`hTot_eq_reduced`).
-/

open Finset ArithmeticFunction Complex
open scoped ArithmeticFunction.Moebius ComplexConjugate

namespace Young.Hybrid







theorem reduce_mem_pairs {N : ℝ} {g₁ g₂ : ℕ} (hg₁ : g₁ ≠ 0) (hg₂ : g₂ ≠ 0) {x : ℕ × ℕ}
    (hx : x ∈ pairs N) (h₁ : g₁ ∣ x.1) (h₂ : g₂ ∣ x.2) :
    (x.1 / g₁, x.2 / g₂) ∈ pairs (N / (g₁ * g₂)) := by
  obtain ⟨⟨hx1, -⟩, ⟨hx2, -⟩, hc, hlo, hhi⟩ := mem_pairs_iff.1 hx
  have e1 : x.1 = g₁ * (x.1 / g₁) := (Nat.mul_div_cancel' h₁).symm
  have e2 : x.2 = g₂ * (x.2 / g₂) := (Nat.mul_div_cancel' h₂).symm
  have hg : (0 : ℝ) < g₁ * g₂ := by
    have : 0 < g₁ * g₂ := Nat.pos_of_ne_zero (mul_ne_zero hg₁ hg₂)
    exact_mod_cast this
  have hu1 : 1 ≤ x.1 / g₁ := Nat.div_pos (Nat.le_of_dvd hx1 h₁) (Nat.pos_of_ne_zero hg₁)
  have hu2 : 1 ≤ x.2 / g₂ := Nat.div_pos (Nat.le_of_dvd hx2 h₂) (Nat.pos_of_ne_zero hg₂)
  have hprod : ((x.1 * x.2 : ℕ) : ℝ) = (g₁ * g₂) * (((x.1 / g₁) * (x.2 / g₂) : ℕ) : ℝ) := by
    conv_lhs => rw [e1, e2]
    push_cast; ring
  have hlo' : N / (g₁ * g₂) / 2 < (((x.1 / g₁) * (x.2 / g₂) : ℕ) : ℝ) := by
    rw [hprod] at hlo
    rw [div_div, div_lt_iff₀ (by positivity)]
    nlinarith
  have hhi' : (((x.1 / g₁) * (x.2 / g₂) : ℕ) : ℝ) ≤ N / (g₁ * g₂) := by
    rw [hprod] at hhi
    rw [le_div_iff₀ hg]
    linarith
  refine mem_pairs_iff.2 ⟨⟨hu1, Nat.le_floor ?_⟩, ⟨hu2, Nat.le_floor ?_⟩, ?_, hlo', hhi'⟩
  · refine le_trans ?_ hhi'
    have : x.1 / g₁ ≤ (x.1 / g₁) * (x.2 / g₂) := Nat.le_mul_of_pos_right _ hu2
    exact_mod_cast this
  · refine le_trans ?_ hhi'
    have : x.2 / g₂ ≤ (x.1 / g₁) * (x.2 / g₂) := Nat.le_mul_of_pos_left _ hu1
    exact_mod_cast this
  · exact Nat.Coprime.coprime_div_left (Nat.Coprime.coprime_div_right hc h₂) h₁













end Young.Hybrid



open Finset ArithmeticFunction Complex
open scoped ArithmeticFunction.Moebius ComplexConjugate
open Young
open Young.Hybrid

open scoped Classical in
/-- **Reduced pairs**: `Σ_{x ∈ pairs N} 1[g₁e₁ ∣ a, g₂e₂ ∣ b] f(x) =
Σ_{u ∈ pairs(N/(g₁g₂))} 1[e₁ ∣ u₁, e₂ ∣ u₂, (g₁u₁, g₂u₂) ∈ pairs N] f(g₁u₁, g₂u₂)`. -/
theorem solution {N : ℝ} {g₁ g₂ e₁ e₂ : ℕ} (hg₁ : g₁ ≠ 0) (hg₂ : g₂ ≠ 0)
    (f : ℕ × ℕ → ℂ) :
    ∑ x ∈ pairs N, (if g₁ * e₁ ∣ x.1 ∧ g₂ * e₂ ∣ x.2 then f x else 0) =
      ∑ u ∈ pairs (N / (g₁ * g₂)),
        if e₁ ∣ u.1 ∧ e₂ ∣ u.2 ∧ liftPair g₁ g₂ u ∈ pairs N then f (liftPair g₁ g₂ u) else 0 := by
  refine sum_bij_ne_zero (fun x _ _ ↦ (x.1 / g₁, x.2 / g₂)) ?_ ?_ ?_ ?_
  · intro x hx hne
    have h : g₁ * e₁ ∣ x.1 ∧ g₂ * e₂ ∣ x.2 := by by_contra h; exact hne (if_neg h)
    exact reduce_mem_pairs hg₁ hg₂ hx ((Dvd.intro e₁ rfl).trans h.1) ((Dvd.intro e₂ rfl).trans h.2)
  · intro x _ hne x' _ hne' heq
    have h : g₁ * e₁ ∣ x.1 ∧ g₂ * e₂ ∣ x.2 := by by_contra h; exact hne (if_neg h)
    have h' : g₁ * e₁ ∣ x'.1 ∧ g₂ * e₂ ∣ x'.2 := by by_contra h; exact hne' (if_neg h)
    simp only [Prod.mk.injEq] at heq
    have a1 := Nat.mul_div_cancel' ((Dvd.intro e₁ rfl).trans h.1)
    have a2 := Nat.mul_div_cancel' ((Dvd.intro e₂ rfl).trans h.2)
    have b1 := Nat.mul_div_cancel' ((Dvd.intro e₁ rfl).trans h'.1)
    have b2 := Nat.mul_div_cancel' ((Dvd.intro e₂ rfl).trans h'.2)
    refine Prod.ext ?_ ?_
    · rw [← a1, ← b1, heq.1]
    · rw [← a2, ← b2, heq.2]
  · intro u hu hne
    have h : e₁ ∣ u.1 ∧ e₂ ∣ u.2 ∧ liftPair g₁ g₂ u ∈ pairs N := by
      by_contra h; exact hne (if_neg h)
    refine ⟨liftPair g₁ g₂ u, h.2.2, ?_, ?_⟩
    · rw [if_pos ⟨mul_dvd_mul_left g₁ h.1, mul_dvd_mul_left g₂ h.2.1⟩]
      rwa [if_pos h] at hne
    · simp [liftPair, Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hg₁),
        Nat.mul_div_cancel_left _ (Nat.pos_of_ne_zero hg₂)]
  · intro x hx hne
    have h : g₁ * e₁ ∣ x.1 ∧ g₂ * e₂ ∣ x.2 := by by_contra h; exact hne (if_neg h)
    have d1 : e₁ ∣ x.1 / g₁ := Nat.dvd_div_of_mul_dvd h.1
    have d2 : e₂ ∣ x.2 / g₂ := Nat.dvd_div_of_mul_dvd h.2
    have hl : liftPair g₁ g₂ (x.1 / g₁, x.2 / g₂) = x := by
      unfold liftPair
      exact Prod.ext (Nat.mul_div_cancel' ((Dvd.intro e₁ rfl).trans h.1))
        (Nat.mul_div_cancel' ((Dvd.intro e₂ rfl).trans h.2))
    rw [if_pos h, if_pos ⟨d1, d2, by rw [hl]; exact hx⟩, hl]
