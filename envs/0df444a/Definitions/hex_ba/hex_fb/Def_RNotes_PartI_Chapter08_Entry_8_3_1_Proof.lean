-- Prove2me | Definitions.hex_ba.hex_fb.Def_RNotes_PartI_Chapter08_Entry_8_3_1_Proof
-- name    : RNotes_PartI_Chapter08_Entry_8_3_1_Proof
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T23:36:20.120163+00:00
-- url     : https://prove2.me/theorems/bafb25e8-1c48-5573-932e-9cf66eb080f0
-- title:
--   Lost Notebook formalization support module PartI.Chapter08.Entry_8_3_1_Proof
-- statement:
--   Support module `RNotes.PartI.Chapter08.Entry_8_3_1_Proof` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 19 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter08.Entry_8_3_1_Proof of the rnote repository at 10f18208.

import Definitions.hex_79.hex_8b.Def_RNotes_PartI_Chapter08_Entry_8_3_1
import Definitions.hex_1c.hex_4b.Def_RNotes_PartI_Chapter08_Entry_8_2_2
import Definitions.hex_22.hex_af.Def_RNotes_PartI_Chapter08_Entry_8_3_1_Continuant
import Definitions.hex_37.hex_03.Def_RNotes_Foundation_AnalyticQPochhammer
import Definitions.hex_e4.hex_da.Def_RNotes_PartI_Chapter08_Entry_8_3_1_EventualMain

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 8.3.1 Proof

Specialization of Entry 8.2.2 with a = omega, from Andrews-Berndt Part I,
printed page 211, equation (8.3.4).

When a = omega, Omega = 0 (since 1 - omega * omega^2 = 1 - omega^3 = 0),
and the three residue-class limits collapse to a single limit.

The hard interface is the continuant limits from Entry 8.2.2 (equations 8.2.22/8.2.23).
This file only proves the consumer side: combining the three residue limits into
a single limit when a = omega.
-/

namespace RNotes.PartI.Chapter08.Entry_8_3_1_Proof

open RNotes.PartI.Chapter08.Entry_8_3_1
open scoped BigOperators
open Filter Topology

/-! ## Bridge lemmas: Entry_8_3_1 and Entry_8_2_2 define the same omega and qPochInf -/

/-- Entry_8_3_1.omega and Entry_8_2_2.omega are definitionally equal. -/
theorem omega_eq :
    RNotes.PartI.Chapter08.Entry_8_3_1.omega
      = RNotes.PartI.Chapter08.Entry_8_2_2.omega := rfl

/-- Entry_8_3_1.qPochInf and Entry_8_2_2.qPochInf are definitionally equal. -/
theorem qPochInf_eq :
    RNotes.PartI.Chapter08.Entry_8_3_1.qPochInf
      = RNotes.PartI.Chapter08.Entry_8_2_2.qPochInf := rfl

/-! ## Elementary properties of Entry_8_2_2.omega -/

/-- ω³ = 1 -/
theorem omega_cubed : Entry_8_2_2.omega ^ 3 = 1 := by
  rw [Entry_8_2_2.omega]
  rw [← Complex.exp_nat_mul]
  rw [show (3 : ℕ) * (2 * Real.pi * Complex.I / 3) = 2 * Real.pi * Complex.I by
    ring_nf]
  rw [Complex.exp_eq_one_iff]
  use 1
  norm_num

/-- ω² + ω + 1 = 0 -/
theorem omega_squared_add_omega_add_one : Entry_8_2_2.omega ^ 2 + Entry_8_2_2.omega + 1 = 0 := by
  rw [Entry_8_2_2.omega]
  simp [pow_two, Complex.ext_iff, Complex.exp_re, Complex.exp_im]
  constructor
  · -- Real part: cos²(2π/3) - sin²(2π/3) + cos(2π/3) + 1 = 0
    rw [show (2 : ℝ) * Real.pi / 3 = Real.pi - Real.pi / 3 by ring]
    rw [Real.cos_sub, Real.sin_sub]
    rw [Real.cos_pi_div_three, Real.sin_pi_div_three]
    ring_nf
    norm_num
  · -- Imaginary part: 2 * cos(2π/3) * sin(2π/3) + sin(2π/3) = 0
    rw [show (2 : ℝ) * Real.pi / 3 = Real.pi - Real.pi / 3 by ring]
    rw [Real.sin_sub, Real.cos_sub]
    rw [Real.cos_pi_div_three, Real.sin_pi_div_three]
    ring_nf
    norm_num

/-- ω² = -ω - 1 -/
theorem omega_squared_eq : Entry_8_2_2.omega ^ 2 = -Entry_8_2_2.omega - 1 := by
  have h : Entry_8_2_2.omega ^ 2 + Entry_8_2_2.omega + 1 = 0 := omega_squared_add_omega_add_one
  rw [add_assoc] at h
  rw [add_eq_zero_iff_eq_neg] at h
  rw [h]
  ring

/-- ω ≠ 0 -/
theorem omega_ne_zero : Entry_8_2_2.omega ≠ 0 := by
  rw [Entry_8_2_2.omega]
  exact Complex.exp_ne_zero _

/-- ω² ≠ 1 -/
theorem omega_sq_ne_one : Entry_8_2_2.omega ^ 2 ≠ 1 := by
  intro h
  have h_sum : Entry_8_2_2.omega ^ 2 + Entry_8_2_2.omega + 1 = 0 := omega_squared_add_omega_add_one
  rw [h] at h_sum
  simp [Complex.ext_iff] at h_sum
  have h_re : Entry_8_2_2.omega.re = -1 / 2 := by
    unfold Entry_8_2_2.omega
    simp [Complex.exp_re]
    have : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
      rw [show (2 : ℝ) * Real.pi / 3 = Real.pi - Real.pi / 3 by ring]
      rw [Real.cos_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
      norm_num
    rw [this]
  have h_im : Entry_8_2_2.omega.im = Real.sqrt 3 / 2 := by
    unfold Entry_8_2_2.omega
    simp [Complex.exp_im]
    have : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
      rw [show (2 : ℝ) * Real.pi / 3 = Real.pi - Real.pi / 3 by ring]
      rw [Real.sin_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
      norm_num
    rw [this]
  simp [h_re, h_im] at h_sum

/-- 1 - ω*ω ≠ 0 -/
theorem one_sub_omega_sq_ne_zero : 1 - Entry_8_2_2.omega * Entry_8_2_2.omega ≠ 0 := by
  intro h
  have h_sq : Entry_8_2_2.omega ^ 2 = 1 := by
    calc
      Entry_8_2_2.omega ^ 2 = Entry_8_2_2.omega * Entry_8_2_2.omega := by ring
      _ = 1 := by
        ring_nf at h ⊢
        simp_all [Complex.ext_iff]
        have h_re : Entry_8_2_2.omega.re = -1 / 2 := by
          unfold Entry_8_2_2.omega
          simp [Complex.exp_re]
          have : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
            rw [show (2 : ℝ) * Real.pi / 3 = Real.pi - Real.pi / 3 by ring]
            rw [Real.cos_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
            norm_num
          rw [this]
        have h_im : Entry_8_2_2.omega.im = Real.sqrt 3 / 2 := by
          unfold Entry_8_2_2.omega
          simp [Complex.exp_im]
          have : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
            rw [show (2 : ℝ) * Real.pi / 3 = Real.pi - Real.pi / 3 by ring]
            rw [Real.sin_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
            norm_num
          rw [this]
        simp [h_re, h_im, pow_two, Complex.mul_re, Complex.mul_im] at *
        norm_num at *
        nlinarith [Real.sqrt_nonneg 3, Real.sq_sqrt (show 0 ≤ 3 by norm_num)]
  exact omega_sq_ne_one h_sq

/-! ## Omega = 0 when a = omega -/

/-- When a = omega, Omega = 0. -/
theorem Omega_zero_at_omega (q : ℂ) : Entry_8_2_2.Omega q Entry_8_2_2.omega = 0 := by
  rw [Entry_8_2_2.Omega]
  have h1 : Entry_8_2_2.omega ^ 3 = 1 := omega_cubed
  have h2 : 1 - Entry_8_2_2.omega * Entry_8_2_2.omega ≠ 0 := one_sub_omega_sq_ne_zero
  field_simp [h2]
  rw [h1]
  ring_nf

/-! ## The three residue limits collapse to a single value -/

/-- The common limit value when a = omega (using Entry_8_2_2's definitions). -/
noncomputable def commonLimit (q : ℂ) : ℂ :=
  -Entry_8_2_2.omega * Entry_8_2_2.qPochInf (q ^ 2) (q ^ 3) / Entry_8_2_2.qPochInf q (q ^ 3)

/-- When a = omega, residueLimit q omega (-1) = commonLimit q. -/
theorem residueLimit_neg_one_at_omega (q : ℂ) (hq : ‖q‖ < 1)
    (h : Entry_8_2_2.qPochInf q (q ^ 3) ≠ 0) :
    Entry_8_2_2.residueLimit q Entry_8_2_2.omega (-1) = commonLimit q := by
  rw [Entry_8_2_2.residueLimit]
  rw [Omega_zero_at_omega q]
  -- residueLimit q omega (-1) = -omega^2 * (0 - omega^0) / (0 - omega^(-2)) * qPochInf(q^2, q^3) / qPochInf(q, q^3)
  -- First normalize the integer expressions: (-1 + 1) = 0, (-1 - 1) = -2
  norm_num
  -- Now we have: omega^2 / -(omega^2)^(-1) * qPochInf(q^2, q^3) / qPochInf(q, q^3)
  -- Simplify: omega^2 / (-1/omega^2) = omega^2 * (-omega^2) = -omega^4 = -omega
  have h_inv : (Entry_8_2_2.omega ^ 2)⁻¹ = Entry_8_2_2.omega := by
    calc
      (Entry_8_2_2.omega ^ 2)⁻¹ = (Entry_8_2_2.omega ^ 2)⁻¹ * 1 := by ring
      _ = (Entry_8_2_2.omega ^ 2)⁻¹ * (Entry_8_2_2.omega ^ 3) := by rw [omega_cubed]
      _ = Entry_8_2_2.omega := by
        field_simp [omega_ne_zero]
        <;> rw [← pow_succ, pow_one]
        <;> simp [omega_cubed]
        <;> ring
  calc
    Entry_8_2_2.omega ^ 2 / -(Entry_8_2_2.omega ^ 2)⁻¹ * Entry_8_2_2.qPochInf (q ^ 2) (q ^ 3) / Entry_8_2_2.qPochInf q (q ^ 3)
      = Entry_8_2_2.omega ^ 2 / -Entry_8_2_2.omega * Entry_8_2_2.qPochInf (q ^ 2) (q ^ 3) / Entry_8_2_2.qPochInf q (q ^ 3) := by
        rw [h_inv]
    _ = Entry_8_2_2.omega ^ 2 * (-Entry_8_2_2.omega)⁻¹ * Entry_8_2_2.qPochInf (q ^ 2) (q ^ 3) / Entry_8_2_2.qPochInf q (q ^ 3) := by
        field_simp [omega_ne_zero, h]
    _ = Entry_8_2_2.omega ^ 2 * -(Entry_8_2_2.omega⁻¹) * Entry_8_2_2.qPochInf (q ^ 2) (q ^ 3) / Entry_8_2_2.qPochInf q (q ^ 3) := by
        rw [neg_inv]
    _ = Entry_8_2_2.omega ^ 2 * -Entry_8_2_2.omega ^ 2 * Entry_8_2_2.qPochInf (q ^ 2) (q ^ 3) / Entry_8_2_2.qPochInf q (q ^ 3) := by
        rw [show Entry_8_2_2.omega⁻¹ = Entry_8_2_2.omega ^ 2 by
          calc
            Entry_8_2_2.omega⁻¹ = 1 * Entry_8_2_2.omega⁻¹ := by ring
            _ = Entry_8_2_2.omega ^ 3 * Entry_8_2_2.omega⁻¹ := by rw [omega_cubed]
            _ = Entry_8_2_2.omega ^ 2 := by
              field_simp [omega_ne_zero]
              <;> ring_nf
              <;> simp [pow_add, pow_one]
              <;> ring]
    _ = -Entry_8_2_2.omega ^ 4 * Entry_8_2_2.qPochInf (q ^ 2) (q ^ 3) / Entry_8_2_2.qPochInf q (q ^ 3) := by
        ring_nf
    _ = -Entry_8_2_2.omega * Entry_8_2_2.qPochInf (q ^ 2) (q ^ 3) / Entry_8_2_2.qPochInf q (q ^ 3) := by
        rw [show Entry_8_2_2.omega ^ 4 = Entry_8_2_2.omega by
          calc
            Entry_8_2_2.omega ^ 4 = Entry_8_2_2.omega ^ 3 * Entry_8_2_2.omega := by rw [pow_succ]
            _ = 1 * Entry_8_2_2.omega := by rw [omega_cubed]
            _ = Entry_8_2_2.omega := by ring]
    _ = commonLimit q := by rfl

/-- When a = omega, residueLimit q omega 0 = commonLimit q. -/
theorem residueLimit_zero_at_omega (q : ℂ) (hq : ‖q‖ < 1)
    (h : Entry_8_2_2.qPochInf q (q ^ 3) ≠ 0) :
    Entry_8_2_2.residueLimit q Entry_8_2_2.omega 0 = commonLimit q := by
  rw [Entry_8_2_2.residueLimit]
  rw [Omega_zero_at_omega q]
  -- residueLimit q omega 0 = -omega^2 * (0 - omega^1) / (0 - omega^(-1)) * qPochInf(q^2, q^3) / qPochInf(q, q^3)
  norm_num
  -- Now we have: omega^2 * omega / -omega^(-1) * qPochInf(q^2, q^3) / qPochInf(q, q^3)
  -- Simplify: omega^2 * omega = omega^3 = 1, so 1 / (-omega^(-1)) = -omega
  calc
    Entry_8_2_2.omega ^ 2 * Entry_8_2_2.omega / -Entry_8_2_2.omega⁻¹ * Entry_8_2_2.qPochInf (q ^ 2) (q ^ 3) / Entry_8_2_2.qPochInf q (q ^ 3)
      = Entry_8_2_2.omega ^ 3 / -Entry_8_2_2.omega⁻¹ * Entry_8_2_2.qPochInf (q ^ 2) (q ^ 3) / Entry_8_2_2.qPochInf q (q ^ 3) := by
        rw [show Entry_8_2_2.omega ^ 2 * Entry_8_2_2.omega = Entry_8_2_2.omega ^ 3 by
          rw [← pow_succ]
          <;> norm_num]
    _ = 1 / -Entry_8_2_2.omega⁻¹ * Entry_8_2_2.qPochInf (q ^ 2) (q ^ 3) / Entry_8_2_2.qPochInf q (q ^ 3) := by
        rw [omega_cubed]
    _ = 1 * (-Entry_8_2_2.omega⁻¹)⁻¹ * Entry_8_2_2.qPochInf (q ^ 2) (q ^ 3) / Entry_8_2_2.qPochInf q (q ^ 3) := by
        field_simp [omega_ne_zero, h]
    _ = -Entry_8_2_2.omega * Entry_8_2_2.qPochInf (q ^ 2) (q ^ 3) / Entry_8_2_2.qPochInf q (q ^ 3) := by
      calc
        1 * (-Entry_8_2_2.omega⁻¹)⁻¹ * Entry_8_2_2.qPochInf (q ^ 2) (q ^ 3) / Entry_8_2_2.qPochInf q (q ^ 3)
          = (-Entry_8_2_2.omega⁻¹)⁻¹ * Entry_8_2_2.qPochInf (q ^ 2) (q ^ 3) / Entry_8_2_2.qPochInf q (q ^ 3) := by ring
        _ = -Entry_8_2_2.omega * Entry_8_2_2.qPochInf (q ^ 2) (q ^ 3) / Entry_8_2_2.qPochInf q (q ^ 3) := by
          rw [show (-Entry_8_2_2.omega⁻¹)⁻¹ = -Entry_8_2_2.omega by
            calc
              (-Entry_8_2_2.omega⁻¹)⁻¹ = -Entry_8_2_2.omega := by
                have h1 : -Entry_8_2_2.omega * (-Entry_8_2_2.omega⁻¹) = 1 := by
                  field_simp [omega_ne_zero]
                  <;> ring
                field_simp [omega_ne_zero] at h1 ⊢
                <;> simp_all]
    _ = commonLimit q := by rfl

/-- When a = omega, residueLimit q omega 1 = commonLimit q. -/
theorem residueLimit_one_at_omega (q : ℂ) (hq : ‖q‖ < 1)
    (h : Entry_8_2_2.qPochInf q (q ^ 3) ≠ 0) :
    Entry_8_2_2.residueLimit q Entry_8_2_2.omega 1 = commonLimit q := by
  rw [Entry_8_2_2.residueLimit]
  rw [Omega_zero_at_omega q]
  -- residueLimit q omega 1 = -omega^2 * (0 - omega^2) / (0 - omega^0) * qPochInf(q^2, q^3) / qPochInf(q, q^3)
  -- = -omega^2 * (-omega^2) / (-1) * ...
  -- = omega^2 * omega^2 / (-1) * ...
  -- = omega^4 / (-1) * ...
  -- = -omega^4 * ...
  -- = -omega * ...
  norm_num
  calc
    Entry_8_2_2.omega ^ 2 * Entry_8_2_2.omega ^ 2 / -1 * Entry_8_2_2.qPochInf (q ^ 2) (q ^ 3) / Entry_8_2_2.qPochInf q (q ^ 3)
      = Entry_8_2_2.omega ^ 4 / -1 * Entry_8_2_2.qPochInf (q ^ 2) (q ^ 3) / Entry_8_2_2.qPochInf q (q ^ 3) := by
        rw [show Entry_8_2_2.omega ^ 2 * Entry_8_2_2.omega ^ 2 = Entry_8_2_2.omega ^ 4 by
          rw [← pow_add]
          <;> norm_num]
    _ = -Entry_8_2_2.omega ^ 4 * Entry_8_2_2.qPochInf (q ^ 2) (q ^ 3) / Entry_8_2_2.qPochInf q (q ^ 3) := by
        field_simp [h]
        <;> ring_nf
    _ = -Entry_8_2_2.omega * Entry_8_2_2.qPochInf (q ^ 2) (q ^ 3) / Entry_8_2_2.qPochInf q (q ^ 3) := by
        rw [show Entry_8_2_2.omega ^ 4 = Entry_8_2_2.omega by
          calc
            Entry_8_2_2.omega ^ 4 = Entry_8_2_2.omega ^ 3 * Entry_8_2_2.omega := by rw [pow_succ]
            _ = 1 * Entry_8_2_2.omega := by rw [omega_cubed]
            _ = Entry_8_2_2.omega := by ring]
    _ = commonLimit q := by rfl

/-! ## Recombining the three residue subsequences -/

/-- If a sequence has the same limit along all three residue classes mod 3,
then the whole sequence has that limit. -/
lemma tendsto_of_mod_three {f : ℕ → ℂ} {L : ℂ}
    (h0 : Tendsto (fun v => f (3 * v)) atTop (𝓝 L))
    (h1 : Tendsto (fun v => f (3 * v + 1)) atTop (𝓝 L))
    (h2 : Tendsto (fun v => f (3 * v + 2)) atTop (𝓝 L)) :
    Tendsto f atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop]
  intro ε εpos
  obtain ⟨N0, hN0⟩ := Metric.tendsto_atTop.mp h0 ε εpos
  obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.mp h1 ε εpos
  obtain ⟨N2, hN2⟩ := Metric.tendsto_atTop.mp h2 ε εpos
  use 3 * max N0 (max N1 N2) + 2
  intro n hn
  have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by
    have : n % 3 < 3 := Nat.mod_lt n (by norm_num)
    omega
  rcases hmod with (hmod | hmod | hmod)
  · -- Case n % 3 = 0, so n = 3 * (n / 3)
    have : n = 3 * (n / 3) := by
      have := Nat.mod_add_div n 3
      omega
    rw [this]
    have hN : n / 3 ≥ N0 := by
      have : 3 * max N0 (max N1 N2) + 2 ≤ n := hn
      have : 3 * max N0 (max N1 N2) ≤ n := by linarith
      have : max N0 (max N1 N2) ≤ n / 3 := by
        omega
      have : N0 ≤ max N0 (max N1 N2) := le_max_left N0 (max N1 N2)
      linarith
    exact hN0 (n / 3) hN
  · -- Case n % 3 = 1, so n = 3 * (n / 3) + 1
    have : n = 3 * (n / 3) + 1 := by
      have := Nat.mod_add_div n 3
      omega
    rw [this]
    have hN : n / 3 ≥ N1 := by
      have : 3 * max N0 (max N1 N2) + 2 ≤ n := hn
      have : 3 * max N0 (max N1 N2) ≤ n - 1 := by omega
      have : max N0 (max N1 N2) ≤ (n - 1) / 3 := by omega
      have : max N0 (max N1 N2) ≤ n / 3 := by
        have : (n - 1) / 3 ≤ n / 3 := by
          apply Nat.div_le_div_right
          omega
        linarith
      have : N1 ≤ max N0 (max N1 N2) := by
        have : N1 ≤ max N1 N2 := le_max_left N1 N2
        have : max N1 N2 ≤ max N0 (max N1 N2) := le_max_right N0 (max N1 N2)
        linarith
      linarith
    exact hN1 (n / 3) hN
  · -- Case n % 3 = 2, so n = 3 * (n / 3) + 2
    have : n = 3 * (n / 3) + 2 := by
      have := Nat.mod_add_div n 3
      omega
    rw [this]
    have hN : n / 3 ≥ N2 := by
      have : 3 * max N0 (max N1 N2) + 2 ≤ n := hn
      have : 3 * max N0 (max N1 N2) ≤ n - 2 := by omega
      have : max N0 (max N1 N2) ≤ (n - 2) / 3 := by omega
      have : max N0 (max N1 N2) ≤ n / 3 := by
        have : (n - 2) / 3 ≤ n / 3 := by
          apply Nat.div_le_div_right
          omega
        linarith
      have : N2 ≤ max N0 (max N1 N2) := by
        have : N2 ≤ max N1 N2 := le_max_right N1 N2
        have : max N1 N2 ≤ max N0 (max N1 N2) := le_max_right N0 (max N1 N2)
        linarith
      linarith
    exact hN2 (n / 3) hN

/-! ## Helper lemmas for tendsto composition -/

/-- The function (fun n => c * n) tends to atTop for c > 0. -/
lemma tendsto_mul_const_atTop (c : ℕ) (hc : 0 < c) :
    Tendsto (fun n : ℕ => c * n) atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro N
  use N
  intro n hn
  have : c * n ≥ n := by
    nlinarith
  linarith

/-- The function (fun n => n + c) tends to atTop. -/
lemma tendsto_add_const_atTop (c : ℕ) :
    Tendsto (fun n : ℕ => n + c) atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro N
  use N
  intro n hn
  linarith

/-- The function (fun n => c * n + d) tends to atTop for c > 0. -/
lemma tendsto_mul_add_const_atTop (c d : ℕ) (hc : 0 < c) :
    Tendsto (fun n : ℕ => c * n + d) atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro N
  use N
  intro n hn
  have : c * n + d ≥ n := by
    nlinarith
  linarith

/-! ## Interface: the three residue-class limits from Entry 8.2.2 -/

/--
The hard interface from Entry 8.2.2: the three residue-class limits for
the continuant-based approximants. This is the producer theorem that we
consume in Entry 8.3.1.

When a = omega, all three limits collapse to the same value.

This is now a corollary of the continuant machinery in Entry_8_3_1_Continuant.
-/
theorem entry822_residue_limits_omega (q : ℂ) (hq : ‖q‖ < 1)
    (h : Entry_8_2_2.qPochInf q (q ^ 3) ≠ 0) :
    Tendsto (fun v : ℕ => Entry_8_2_2.approximant q Entry_8_2_2.omega (3 * v)) atTop (nhds (commonLimit q)) ∧
    Tendsto (fun v : ℕ => Entry_8_2_2.approximant q Entry_8_2_2.omega (3 * v + 1)) atTop (nhds (commonLimit q)) ∧
    Tendsto (fun v : ℕ => Entry_8_2_2.approximant q Entry_8_2_2.omega (3 * v + 2)) atTop (nhds (commonLimit q)) := by
  -- Use the continuant machinery from Entry_8_3_1_Continuant
  have h_full := RNotes.PartI.Chapter08.Entry_8_3_1_Main.approximant_omega_tendsto_via_eventual_regular q hq
  -- Extract the three residue subsequences from the full sequence limit
  constructor
  · -- Case n ≡ 0 (mod 3): fun v => f (3 * v)
    exact h_full.comp (tendsto_mul_const_atTop 3 (by norm_num))
  · constructor
    · -- Case n ≡ 1 (mod 3): fun v => f (3 * v + 1)
      exact h_full.comp (tendsto_mul_add_const_atTop 3 1 (by norm_num))
    · -- Case n ≡ 2 (mod 3): fun v => f (3 * v + 2)
      exact h_full.comp (tendsto_mul_add_const_atTop 3 2 (by norm_num))

/-! ## Main theorem -/

/-- Entry 8.3.1: limit of continued fraction with a = omega. -/
theorem entry_8_3_1 (q : ℂ) (hq : ‖q‖ < 1) : literalStatement q := by
  intro hq'
  -- First, show that qPochInf q (q^3) ≠ 0 follows from ‖q‖ < 1
  have h : Entry_8_2_2.qPochInf q (q ^ 3) ≠ 0 := by
    -- For |q| < 1, the infinite product (q; q^3)_inf = ∏' k, (1 - q * (q^3)^k)
    -- = ∏' k, (1 - q^(3k+1)) converges to a non-zero value because each factor
    -- is non-zero (since |q^(3k+1)| < 1) and the product converges absolutely.
    have h_factor_ne_zero : ∀ k : ℕ, (1 : ℂ) - q * (q ^ 3) ^ k ≠ 0 := by
      intro k
      have h_pow_lt_one : ‖q ^ (3 * k + 1)‖ < 1 := by
        calc
          ‖q ^ (3 * k + 1)‖ = ‖q‖ ^ (3 * k + 1) := by simp [norm_pow]
          _ < 1 ^ (3 * k + 1) := by gcongr <;> linarith
          _ = 1 := by simp
      intro h_zero
      have h_eq : q * (q ^ 3) ^ k = 1 := by
        rw [sub_eq_zero] at h_zero
        exact Eq.symm h_zero
      have h_pow_eq : q ^ (3 * k + 1) = 1 := by
        calc
          q ^ (3 * k + 1) = q * (q ^ 3) ^ k := by
            rw [pow_add, pow_mul, pow_one]
            <;> ring_nf
          _ = 1 := by rw [h_eq]
      have h_norm_eq_one : ‖q ^ (3 * k + 1)‖ = 1 := by
        rw [h_pow_eq]
        <;> simp
      linarith
    -- Use the Foundation lemma for non-zero infinite products
    have h_converges : RNotes.QPochhammerConverges q (q ^ 3) :=
      RNotes.qPochhammer_converges q (q ^ 3) (by
        calc
          ‖q ^ 3‖ = ‖q‖ ^ 3 := by simp [norm_pow]
          _ < 1 ^ 3 := by gcongr <;> linarith
          _ = 1 := by simp)
    -- The product is non-zero because no factor vanishes
    have h_ne_zero : RNotes.qPochhammerInfinity q (q ^ 3) ≠ 0 :=
      RNotes.qPochhammerInfinity_ne_zero q (q ^ 3) (by
        calc
          ‖q ^ 3‖ = ‖q‖ ^ 3 := by simp [norm_pow]
          _ < 1 ^ 3 := by gcongr <;> linarith
          _ = 1 := by simp) (by
        intro k
        simpa [RNotes.qPochhammerFactor, pow_add, pow_mul, pow_one] using h_factor_ne_zero k)
    -- Convert to our definition
    simpa [Entry_8_2_2.qPochInf, RNotes.qPochhammerInfinity, RNotes.qPochhammerFactor]
      using h_ne_zero

  -- All three residue limits are the same (commonLimit q)
  -- Use tendsto_of_mod_three to combine them into a single limit
  -- Coordinator 2026-09-28: use the eventual-regularity route (Entry_8_3_1_EventualMain), which needs only ‖q‖ < 1,
  -- instead of the all-N residue-limit interface (whose regularity premise is false for some ‖q‖ < 1).
  have h_main : Tendsto (fun n => Entry_8_2_2.approximant q Entry_8_2_2.omega n) atTop (nhds (commonLimit q)) := by
    have hv := RNotes.PartI.Chapter08.Entry_8_3_1_Main.approximant_omega_tendsto_via_eventual_regular q hq
    simpa [commonLimit, RNotes.PartI.Chapter08.Entry_8_3_1_Continuant.commonLimit] using hv

  -- The statement uses (n + 1) instead of n, but this is just a shift in index.
  -- Since (fun n => n + 1) tends to atTop as n tends to atTop, the limits are the same.
  have h_main_shifted : Tendsto (fun n => Entry_8_2_2.approximant q Entry_8_2_2.omega (n + 1)) atTop (nhds (commonLimit q)) :=
    h_main.comp (tendsto_add_const_atTop 1)

  -- commonLimit q = -Entry_8_2_2.omega * Entry_8_2_2.qPochInf (q^2) (q^3) / Entry_8_2_2.qPochInf q (q^3)
  -- The target in literalStatement uses Entry_8_3_1.omega and Entry_8_3_1.qPochInf,
  -- but these are definitionally equal to Entry_8_2_2 versions (via omega_eq, qPochInf_eq).
  -- So we just need to unfold commonLimit and the result follows by rfl.
  dsimp only [commonLimit, literalStatement] at h_main_shifted ⊢
  -- After dsimp, both sides use Entry_8_2_2.omega and Entry_8_2_2.qPochInf
  -- The target uses Entry_8_3_1.omega and Entry_8_3_1.qPochInf
  -- These are definitionally equal (rfl), so exact works directly
  exact h_main_shifted

end RNotes.PartI.Chapter08.Entry_8_3_1_Proof


