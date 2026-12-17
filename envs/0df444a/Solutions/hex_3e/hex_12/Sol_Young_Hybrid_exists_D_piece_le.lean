-- Prove2me | solution 1 for Young.Hybrid.exists_D_piece_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-17T17:30:20.946913+00:00
-- url     : https://prove2.me/submissions/6324c115-fc2d-4c0f-8445-e9be5ef86c10

/-
Copyright 2026 Rasmus Rahbek Østergaard and contributors. Licensed under the Apache License 2.0.
-/
import Definitions.hex_20.hex_86.Def_EH_LargeSieve
import Definitions.hex_77.hex_1b.Def_Young_Hybrid_Averaging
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
import Definitions.hex_b0.hex_b8.Def_Young_Hybrid_MainDBil
import Definitions.hex_a3.hex_97.Def_Young_Hybrid_MainKey
import Definitions.hex_31.hex_d4.Def_Young_Hybrid_MainPair
import Definitions.hex_9f.hex_37.Def_Young_Hybrid_MainReduce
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
import Definitions.hex_0f.hex_86.Def_Young_Hybrid_SInftyCount
import Definitions.hex_32.hex_fa.Def_Young_Hybrid_SInftyDetect
import Definitions.hex_64.hex_d3.Def_Young_Hybrid_SInftyDual
import Definitions.hex_70.hex_57.Def_Young_Hybrid_SInftyFam
import Definitions.hex_85.hex_5f.Def_Young_Hybrid_SInftyLine
import Definitions.hex_b2.hex_96.Def_Young_Hybrid_SInftyMainShift
import Definitions.hex_14.hex_90.Def_Young_Hybrid_SInftyNear
import Definitions.hex_45.hex_21.Def_Young_Hybrid_SInftyPieces
import Definitions.hex_04.hex_fe.Def_Young_Hybrid_SInftyPrim
import Definitions.hex_f8.hex_1c.Def_Young_Hybrid_SInftyReduce
import Definitions.hex_7b.hex_d0.Def_Young_Hybrid_SInftySep
import Definitions.hex_c1.hex_e6.Def_Young_Hybrid_SInftyTotal
import Definitions.hex_26.hex_94.Def_Young_Hybrid_Separation
import Definitions.hex_8b.hex_34.Def_Young_Hybrid_ShiftT
import Definitions.hex_c9.hex_de.Def_Young_Hybrid_SmoothCount
import Definitions.hex_f1.hex_dd.Def_Young_Hybrid_SmoothWeight
import Definitions.hex_cb.hex_ee.Def_Young_Hybrid_Statement
import Definitions.hex_2a.hex_85.Def_Young_Hybrid_Trivial
import Definitions.hex_0f.hex_74.Def_Young_Hybrid_WHatDecay
import Definitions.hex_42.hex_25.Def_Young_Hybrid_WeightBil
import Definitions.hex_f6.hex_ea.Def_Young_Hybrid_ZSeries
import Theorems.hex_2b.hex_29.Thm_Young_Hybrid_coprime_level_of
import Theorems.hex_51.hex_19.Thm_Young_Hybrid_hDw_facts
import Theorems.hex_1c.hex_6a.Thm_Young_Hybrid_norm_dyadic_form_le
import Theorems.hex_70.hex_60.Thm_Young_Hybrid_norm_kapD_le
import Mathlib

set_option maxHeartbeats 1600000

/-!
# The error sum `𝒟` as separated bilinear forms (blueprint, Section 5.5)

For fixed `g`, the bilinear form `Σ_{u,v} A_u \bar A_v R_𝒟(g; u₁v₂, v₁u₂)` is expanded into
pieces indexed by `(d, r₀, S, χ)`: Möbius over `d ∣ g`, the `(kg)`-smooth `r₀`, the separation
subsets `S` of `δ_{kg u₁u₂v₁v₂}(1)`, and the primitive characters `χ`.
-/

open Finset Complex ArithmeticFunction
open scoped ComplexConjugate ArithmeticFunction.Moebius

namespace Young.Hybrid

























end Young.Hybrid



set_option maxHeartbeats 1600000
open Finset Complex ArithmeticFunction
open scoped ComplexConjugate ArithmeticFunction.Moebius
open Young
open Young.Hybrid

open scoped Classical in
/-- **One `𝒟` piece.** For `d ∣ g`, `(kg)`-smooth `r₀`, and `Δ'`-type bounds
`X Δ(R, ℓ, U, N) ≤ D₀` under `X R² ℓ U ≤ K_c`, `X ≤ g`, with `K_c ≥ 8Y²kT`:
`φ(dkr₀) |Σ_χ κ_𝒟 formD| ≤ (⌈log₂ ⌊Y/(dr₀)⌋⌉ + 1) B_w (3/2) (2 K Y^{2ε} D₀ r₀ d / Y) (‖A‖² + ‖A'‖²)`. -/
theorem solution {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ Kp : ℝ, 0 ≤ Kp ∧ ∀ (w : YWeight) (T Bw : ℝ), 2 ≤ T → (∀ x, w.w x ≤ Bw) →
    ∀ (Y : ℝ) (k g d r : ℕ), 1 ≤ Y → 1 ≤ k → d ∣ g → 1 ≤ g → 1 ≤ r →
    (∀ p, p.Prime → p ∣ r → p ∣ k * g) →
    ∀ (N : ℝ) (A A' : ℕ × ℕ → ℂ) (B₀ : ℕ) (D₀ Kc : ℝ), ⌊Y⌋₊ ≤ B₀ → 0 ≤ D₀ →
    8 * Y ^ 2 * k * T ≤ Kc →
    (∀ (X R U : ℝ) (ℓ : ℕ), 1 ≤ X → 1 ≤ R → 1 ≤ U → 1 ≤ ℓ → X ≤ g → X * R ^ 2 * ℓ * U ≤ Kc →
      YoungBound allΘ R ℓ U N (D₀ / X)) →
    ((d * k * r).totient : ℝ) * ‖∑ x ∈ allPrim B₀, kapD Y k g d r x.1 *
        formD w T N (d * k * r) A A' x‖ ≤
      (Nat.clog 2 ⌊Y / (d * r)⌋₊ + 1 : ℕ) * (Bw * (3 / 2 * (2 * Kp * Y ^ (2 * ε) * D₀ * r * d / Y) *
        (∑ u ∈ pairs N, ‖A u‖ ^ 2 + ∑ u ∈ pairs N, ‖A' u‖ ^ 2))) := by
  obtain ⟨Kp, hKp, hκ⟩ := norm_kapD_le hε hε1
  refine ⟨Kp, hKp, ?_⟩
  intro w T Bw hT hB Y k g d r hY hk hd hg hr hsm N A A' B₀ D₀ Kc hYB hD₀ hKc hΔ
  have hd0 : d ≠ 0 := by rintro rfl; rw [zero_dvd_iff] at hd; omega
  have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.2 hd0
  have hdg : d ≤ g := Nat.le_of_dvd (by omega) hd
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd1
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hg' : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hdr : (1 : ℝ) ≤ d * r := by nlinarith
  have hY0 : (0 : ℝ) < Y := by linarith
  have hℓ : 1 ≤ d * k * r := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hsupp : ∀ c, kapD Y k g d r c ≠ 0 →
      Nat.Coprime c (k * g) ∧ ((c * (d * r) : ℕ) : ℝ) ≤ Y ∧ Y / g < ((r * c : ℕ) : ℝ) := by
    intro c hc
    unfold kapD at hc
    split_ifs at hc with hcop
    · refine ⟨hcop, (hDw_facts hdg (by omega)).1 fun h ↦ hc ?_⟩
      rw [h, mul_zero]
    · exact absurd rfl hc
  have hcM : ∀ c : ℕ, ((c * (d * r) : ℕ) : ℝ) ≤ Y → c ≤ ⌊Y / (d * r)⌋₊ := by
    intro c h
    refine Nat.le_floor ?_
    rw [le_div_iff₀ (by linarith)]
    push_cast at h
    linarith
  have hMB : ⌊Y / (d * r)⌋₊ ≤ B₀ :=
    (Nat.floor_mono (div_le_self hY0.le hdr)).trans hYB
  refine norm_dyadic_form_le w (by linarith) hB hℓ N _ hMB (fun c hc ↦ by
      have h := hsupp c hc
      exact ⟨hcM c h.2.1, coprime_level_of h.1 hd hsm⟩) A A' (by positivity) ?_
  intro b _ ⟨c₀, hc₀1, hc₀2, hc₀⟩
  obtain ⟨-, hc₀Y, hc₀g⟩ := hsupp c₀ hc₀
  push_cast at hc₀Y hc₀g
  set q : ℝ := 2 ^ b with hq
  have hq1 : 1 ≤ q := one_le_pow₀ (by norm_num)
  set X : ℝ := max 1 (Y / (r * d * q)) with hX
  have hX1 : 1 ≤ X := le_max_left _ _
  have hX0 : 0 < X := by linarith
  have hXlow : Y / (r * d * q) ≤ X := le_max_right _ _
  refine ⟨Kp * Y ^ (2 * ε) * 2 / q, D₀ / X, ?_, ?_, ?_⟩
  · intro c h1 h2
    have hc0 : (0 : ℝ) < c := by linarith [show (0 : ℝ) < q / 2 by positivity]
    refine (hκ Y k g d r c hY0.le hd1 hdg (by omega) hr).trans ?_
    rw [div_le_div_iff₀ hc0 (by positivity)]
    have : 0 ≤ Kp * Y ^ (2 * ε) := by positivity
    nlinarith
  · have hXq : Y / (r * d) ≤ X * q := by
      have := mul_le_mul_of_nonneg_right hXlow (by positivity : (0 : ℝ) ≤ q)
      rwa [show Y / (r * d * q) * q = Y / (r * d) by field_simp] at this
    have h1 : D₀ / X ≤ D₀ * (r * d * q) / Y := by
      rw [div_le_div_iff₀ hX0 hY0]
      have : Y ≤ X * q * (r * d) := by
        rw [div_le_iff₀ (by positivity)] at hXq; linarith
      nlinarith
    calc Kp * Y ^ (2 * ε) * 2 / q * (D₀ / X)
        ≤ Kp * Y ^ (2 * ε) * 2 / q * (D₀ * (r * d * q) / Y) := by gcongr
      _ = 2 * Kp * Y ^ (2 * ε) * D₀ * r * d / Y := by field_simp
  · intro U hU
    have hU1 : 1 ≤ U := by rcases hU with rfl | rfl | rfl <;> linarith
    have hU2 : U ≤ 2 * T := by rcases hU with rfl | rfl | rfl <;> linarith
    refine hΔ X q U (d * k * r) hX1 hq1 hU1 hℓ ?_ ?_
    · refine max_le hg' ?_
      rw [div_le_iff₀ (by positivity)]
      have h1 : Y < g * (r * c₀) := by
        rw [div_lt_iff₀ (by linarith)] at hc₀g; linarith
      have h2 : (c₀ : ℝ) ≤ d * q := by nlinarith
      have h3 : (r : ℝ) * c₀ ≤ r * (d * q) := mul_le_mul_of_nonneg_left h2 (by linarith)
      have h4 : (g : ℝ) * (r * c₀) ≤ g * (r * (d * q)) := mul_le_mul_of_nonneg_left h3 (by linarith)
      nlinarith
    · -- `X q ≤ 2Y/(dr)` and `q ≤ 2Y/(dr)`
      have hqc : q ≤ 2 * c₀ := by linarith
      have hc₀Y' : (c₀ : ℝ) * (d * r) ≤ Y := hc₀Y
      have hQ : q * (d * r) ≤ 2 * Y :=
        calc q * (d * r) ≤ 2 * c₀ * (d * r) := mul_le_mul_of_nonneg_right hqc (by positivity)
          _ ≤ 2 * Y := by linarith
      have hP : X * q * (d * r) ≤ 2 * Y := by
        rcases le_total 1 (Y / (r * d * q)) with h | h
        · rw [hX, max_eq_right h, show Y / (r * d * q) * q * (d * r) = Y by field_simp]; linarith
        · rw [hX, max_eq_left h, one_mul]; exact hQ
      push_cast
      have hP0 : 0 ≤ X * q := by positivity
      have h4 : X * q * q * (d * r) ≤ 4 * Y ^ 2 := by
        have : X * q * (d * r) * (q * (d * r)) ≤ 2 * Y * (2 * Y) :=
          mul_le_mul hP hQ (by positivity) (by positivity)
        have h5 : X * q * q * (d * r) ≤ X * q * q * (d * r) * (d * r) :=
          le_mul_of_one_le_right (by positivity) hdr
        nlinarith
      calc X * q ^ 2 * (d * k * r) * U = (X * q * q * (d * r)) * k * U := by ring
        _ ≤ 4 * Y ^ 2 * k * (2 * T) := by
          have : 0 ≤ X * q * q * (d * r) := by positivity
          gcongr
        _ = 8 * Y ^ 2 * k * T := by ring
        _ ≤ Kc := hKc
