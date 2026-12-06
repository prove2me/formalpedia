-- Prove2me | Definitions.hex_c8.hex_8b.Def_RNotes_PartI_Chapter08_Entry_8_2_2_Continuant
-- name    : RNotes_PartI_Chapter08_Entry_8_2_2_Continuant
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T23:24:35.806652+00:00
-- url     : https://prove2.me/theorems/c88bebd0-5ae2-5f87-9a89-5eff34d127a3
-- title:
--   Lost Notebook formalization support module PartI.Chapter08.Entry_8_2_2_Continuant
-- statement:
--   Support module `RNotes.PartI.Chapter08.Entry_8_2_2_Continuant` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 110 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter08.Entry_8_2_2_Continuant of the rnote repository at 10f18208.

import Definitions.hex_1c.hex_4b.Def_RNotes_PartI_Chapter08_Entry_8_2_2
import Definitions.hex_d1.hex_9b.Def_RNotes_PartI_Chapter08_ConfluentBasis
import Definitions.hex_37.hex_03.Def_RNotes_Foundation_AnalyticQPochhammer
import Definitions.hex_c3.hex_68.Def_RNotes_Foundation_FiniteQPochhammer
import Definitions.hex_28.hex_a7.Def_RNotes_PartI_Chapter08_Entry_8_2_1_Proof
import Definitions.hex_96.hex_ea.Def_RNotes_PartI_Chapter08_Entry_8_2_2_Omega
import Definitions.hex_5e.hex_e5.Def_RNotes_PartII_Chapter04_Entry_4_2_3_Continuity
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Complex.Basic

set_option autoImplicit true
set_option relaxedAutoImplicit true

open ComplexConjugate

open RNotes.PartI.Chapter08.Entry_8_2_1_Proof

/-!
# Part I, Entry 8.2.2: Continuant-based proof

General-a continued fraction with three residue-class limits.

This file implements the continuant-based proof for Entry 8.2.2:
1. Source continuants P, Q (a = 0 case)
2. Terminal modification Pa, Qa (general a)
3. Confluent series recurrence modes U, V
4. Basis representation of P, Q
5. Residue-class limits for P, Q at a = 0
6. Residue-class limits for Pa, Qa (general a)
7. Omega factorization
8. Quotient limits

Key insight: The period-three behavior comes from the limiting transfer matrix
M = [[1, -1], [1, 0]] with M^3 = -I. The explicit Omega constant comes from
q-series evaluations of the two recurrence modes.
-/

namespace RNotes.PartI.Chapter08.Entry_8_2_2_Continuant

open RNotes.PartI.Chapter08.Entry_8_2_2
open RNotes.PartI.Chapter08.ConfluentBasis
open RNotes
open scoped BigOperators
open Filter Topology

/-! ## Common limit definitions -/

/-- The two special values of r for the recurrence modes. -/
noncomputable def rVal : ℂ := -omega
noncomputable def sVal : ℂ := -omega ^ 2

open RNotes.PartI.Chapter08.Entry_8_2_2_Omega

/-- The two roots satisfy r^2 - r + 1 = 0. -/
theorem rVal_poly : rVal ^ 2 - rVal + 1 = 0 := by
  rw [rVal]
  simp [Entry_8_2_2_Omega.omega_squared_eq]
  ring

theorem sVal_poly : sVal ^ 2 - sVal + 1 = 0 := by
  rw [sVal]
  simp [pow_two]
  ring_nf
  rw [show omega ^ 4 = omega ^ 3 * omega by ring]
  rw [Entry_8_2_2_Omega.omega_cubed]
  ring_nf
  rw [← Entry_8_2_2_Omega.omega_squared_add_omega_add_one]
  ring

/-- omega ≠ omega^2. -/
theorem omega_ne_omega_sq : omega ≠ omega ^ 2 := by
  intro h
  have h1 : omega.im = Real.sin (2 * Real.pi / 3) := by
    simp [omega, Complex.exp_im]
  have h2 : (omega ^ 2).im = 2 * (Complex.exp (2 * Real.pi * Complex.I / 3)).re * Real.sin (2 * Real.pi / 3) := by
    rw [pow_two, omega]
    simp [Complex.exp_im, Complex.mul_re, Complex.mul_im]
    ring_nf
  have h3 : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show (2 : ℝ) * Real.pi / 3 = Real.pi - Real.pi / 3 by ring]
    rw [Real.sin_sub, Real.sin_pi, Real.cos_pi]
    rw [Real.sin_pi_div_three]
    ring
  have h4 : (Complex.exp (2 * Real.pi * Complex.I / 3)).re = -1/2 := by
    simp [omega, Complex.exp_re]
    rw [show (2 : ℝ) * Real.pi / 3 = Real.pi - Real.pi / 3 by ring]
    rw [Real.cos_sub, Real.cos_pi, Real.sin_pi]
    rw [Real.cos_pi_div_three]
    ring
  have h5 : omega.im = Real.sqrt 3 / 2 := by
    rw [h1, h3]
  have h6 : (omega ^ 2).im = -Real.sqrt 3 / 2 := by
    rw [h2, h4, h3]
    ring
  have h7 : omega.im ≠ (omega ^ 2).im := by
    rw [h5, h6]
    intro h8
    have : Real.sqrt 3 / 2 ≠ -Real.sqrt 3 / 2 := by
      intro h9
      have : Real.sqrt 3 = 0 := by linarith
      have : Real.sqrt 3 > 0 := Real.sqrt_pos.mpr (by norm_num)
      linarith
    exact this h8
  have h8 : omega.im = (omega ^ 2).im := by
    rw [← h]
  exact h7 h8

/-- rVal and sVal are distinct. -/
theorem rVal_ne_sVal : rVal ≠ sVal := by
  intro h
  rw [rVal, sVal] at h
  have h1 : omega = omega ^ 2 := by
    calc
      omega = -(-omega) := by ring
      _ = -(-omega ^ 2) := by rw [h]
      _ = omega ^ 2 := by ring
  exact omega_ne_omega_sq h1

/-- The norm of rVal is 1. -/
theorem rVal_norm_one : ‖rVal‖ = 1 := by
  rw [rVal]
  simp [norm_neg, Entry_8_2_2_Omega.omega_norm_one]

/-- The norm of sVal is 1. -/
theorem sVal_norm_one : ‖sVal‖ = 1 := by
  rw [sVal]
  simp [norm_pow, Entry_8_2_2_Omega.omega_norm_one]

/-! ## Source continuants (a = 0 case) -/

/-- The source continuant P_N for the continued fraction.
    P_0 = 0, P_1 = 1, and for N >= 2:
    P_N = (1 + q^(N-1)) * P_(N-1) - P_(N-2) -/
def P (q : ℂ) : ℕ → ℂ
  | 0 => 0
  | 1 => 1
  | n + 2 => (1 + q ^ (n + 1)) * P q (n + 1) - P q n

/-- The source continuant Q_N for the continued fraction.
    Q_0 = 1, Q_1 = 1, and for N >= 2:
    Q_N = (1 + q^(N-1)) * Q_(N-1) - Q_(N-2) -/
def Q (q : ℂ) : ℕ → ℂ
  | 0 => 1
  | 1 => 1
  | n + 2 => (1 + q ^ (n + 1)) * Q q (n + 1) - Q q n

/-- The P continuant satisfies the recurrence relation. -/
@[simp] theorem P_recurrence (q : ℂ) (n : ℕ) :
    P q (n + 2) = (1 + q ^ (n + 1)) * P q (n + 1) - P q n := by
  rfl

/-- The Q continuant satisfies the recurrence relation. -/
@[simp] theorem Q_recurrence (q : ℂ) (n : ℕ) :
    Q q (n + 2) = (1 + q ^ (n + 1)) * Q q (n + 1) - Q q n := by
  rfl

/-! ## Terminal modification (general a) -/

/-- The terminal-modified continuant P with parameter a.
    P_N(a) = P_N + a * P_(N-1) -/
noncomputable def Pa (q a : ℂ) (N : ℕ) : ℂ :=
  P q N + a * P q (N - 1)

/-- The terminal-modified continuant Q with parameter a.
    Q_N(a) = Q_N + a * Q_(N-1) -/
noncomputable def Qa (q a : ℂ) (N : ℕ) : ℂ :=
  Q q N + a * Q q (N - 1)

/-! ## Confluent series recurrence modes -/

/-- Alias for ConfluentBasis.confluentF. -/
noncomputable def confluentF (r q t : ℂ) : ℂ :=
  ConfluentBasis.confluentF r q t

/-- The U recurrence mode: U_N = r^N * F_r(q^N). -/
noncomputable def U (r q : ℂ) (N : ℕ) : ℂ :=
  r ^ N * confluentF r q (q ^ N)

/-- The V recurrence mode: V_N = s^N * F_s(q^N). -/
noncomputable def V (s q : ℂ) (N : ℕ) : ℂ :=
  s ^ N * confluentF s q (q ^ N)

/-- Alias for the specialized modes. -/
noncomputable def U_val (q : ℂ) (N : ℕ) : ℂ := U rVal q N
noncomputable def V_val (q : ℂ) (N : ℕ) : ℂ := V sVal q N

/-! ## The modes satisfy the continuant recurrence -/

/-- The U mode satisfies the continuant recurrence. -/
theorem U_recurrence (r q : ℂ) (N : ℕ) (hN : N >= 2) (hr : r ≠ 0)
    (hq : ‖q‖ < 1) (hrnorm : ‖r‖ = 1) (hrpoly : r ^ 2 - r + 1 = 0) :
    U r q N = (1 + q ^ (N - 1)) * U r q (N - 1) - U r q (N - 2) := by
  cases N with
  | zero => contradiction
  | succ N' =>
    cases N' with
    | zero => contradiction
    | succ n =>
      unfold U
      have hqdiff := ConfluentBasis.confluentF_qdifference r q (q ^ n) hq hrnorm hr hrpoly
      have hq2 : q ^ (n + 2) = q ^ 2 * q ^ n := by
        rw [show n + 2 = 2 + n by omega]
        rw [pow_add]
      have hq1 : q * (q ^ n) = q ^ (n + 1) := by
        rw [pow_succ, mul_comm]
      have h2 : r * confluentF r q (q ^ (n + 2)) + r⁻¹ * confluentF r q (q ^ n) =
          (1 + q ^ (n + 1)) * confluentF r q (q ^ (n + 1)) := by
        calc
          r * confluentF r q (q ^ (n + 2)) + r⁻¹ * confluentF r q (q ^ n)
              = r * confluentF r q (q ^ 2 * q ^ n) + r⁻¹ * confluentF r q (q ^ n) := by rw [hq2]
          _ = (1 + q * (q ^ n)) * confluentF r q (q * (q ^ n)) := hqdiff
          _ = (1 + q ^ (n + 1)) * confluentF r q (q ^ (n + 1)) := by rw [hq1]
      have h2' : r * confluentF r q (q ^ (n + 2)) =
          (1 + q ^ (n + 1)) * confluentF r q (q ^ (n + 1)) - r⁻¹ * confluentF r q (q ^ n) := by
        rw [← sub_eq_zero]
        have h3 : r * confluentF r q (q ^ (n + 2)) - ((1 + q ^ (n + 1)) * confluentF r q (q ^ (n + 1)) - r⁻¹ * confluentF r q (q ^ n)) = 0 := by
          calc
            r * confluentF r q (q ^ (n + 2)) - ((1 + q ^ (n + 1)) * confluentF r q (q ^ (n + 1)) - r⁻¹ * confluentF r q (q ^ n))
                = r * confluentF r q (q ^ (n + 2)) + r⁻¹ * confluentF r q (q ^ n) - (1 + q ^ (n + 1)) * confluentF r q (q ^ (n + 1)) := by ring
            _ = 0 := by
              rw [h2]
              ring
        exact h3
      calc
        r ^ (n + 2) * confluentF r q (q ^ (n + 2))
            = r ^ (n + 1) * (r * confluentF r q (q ^ (n + 2))) := by ring
        _ = r ^ (n + 1) * ((1 + q ^ (n + 1)) * confluentF r q (q ^ (n + 1)) -
                            r⁻¹ * confluentF r q (q ^ n)) := by
          rw [h2']
        _ = (1 + q ^ (n + 1)) * (r ^ (n + 1) * confluentF r q (q ^ (n + 1))) -
            r ^ (n + 1) * r⁻¹ * confluentF r q (q ^ n) := by ring
        _ = (1 + q ^ (n + 1)) * (r ^ (n + 1) * confluentF r q (q ^ (n + 1))) -
            r ^ n * confluentF r q (q ^ n) := by
          have h3 : r ^ (n + 1) * r⁻¹ = r ^ n := by
            field_simp [hr]
            <;> ring
          rw [h3]

/-- The V mode satisfies the continuant recurrence. -/
theorem V_recurrence (s q : ℂ) (N : ℕ) (hN : N >= 2) (hs : s ≠ 0)
    (hq : ‖q‖ < 1) (hsnorm : ‖s‖ = 1) (hspoly : s ^ 2 - s + 1 = 0) :
    V s q N = (1 + q ^ (N - 1)) * V s q (N - 1) - V s q (N - 2) := by
  cases N with
  | zero => contradiction
  | succ N' =>
    cases N' with
    | zero => contradiction
    | succ n =>
      unfold V
      have hqdiff := ConfluentBasis.confluentF_qdifference s q (q ^ n) hq hsnorm hs hspoly
      have hq2 : q ^ (n + 2) = q ^ 2 * q ^ n := by
        rw [show n + 2 = 2 + n by omega]
        rw [pow_add]
      have hq1 : q * (q ^ n) = q ^ (n + 1) := by
        rw [pow_succ, mul_comm]
      have h2 : s * confluentF s q (q ^ (n + 2)) + s⁻¹ * confluentF s q (q ^ n) =
          (1 + q ^ (n + 1)) * confluentF s q (q ^ (n + 1)) := by
        calc
          s * confluentF s q (q ^ (n + 2)) + s⁻¹ * confluentF s q (q ^ n)
              = s * confluentF s q (q ^ 2 * q ^ n) + s⁻¹ * confluentF s q (q ^ n) := by rw [hq2]
          _ = (1 + q * (q ^ n)) * confluentF s q (q * (q ^ n)) := hqdiff
          _ = (1 + q ^ (n + 1)) * confluentF s q (q ^ (n + 1)) := by rw [hq1]
      have h2' : s * confluentF s q (q ^ (n + 2)) =
          (1 + q ^ (n + 1)) * confluentF s q (q ^ (n + 1)) - s⁻¹ * confluentF s q (q ^ n) := by
        rw [← sub_eq_zero]
        have h3 : s * confluentF s q (q ^ (n + 2)) - ((1 + q ^ (n + 1)) * confluentF s q (q ^ (n + 1)) - s⁻¹ * confluentF s q (q ^ n)) = 0 := by
          calc
            s * confluentF s q (q ^ (n + 2)) - ((1 + q ^ (n + 1)) * confluentF s q (q ^ (n + 1)) - s⁻¹ * confluentF s q (q ^ n))
                = s * confluentF s q (q ^ (n + 2)) + s⁻¹ * confluentF s q (q ^ n) - (1 + q ^ (n + 1)) * confluentF s q (q ^ (n + 1)) := by ring
            _ = 0 := by
              rw [h2]
              ring
        exact h3
      calc
        s ^ (n + 2) * confluentF s q (q ^ (n + 2))
            = s ^ (n + 1) * (s * confluentF s q (q ^ (n + 2))) := by ring
        _ = s ^ (n + 1) * ((1 + q ^ (n + 1)) * confluentF s q (q ^ (n + 1)) -
                            s⁻¹ * confluentF s q (q ^ n)) := by
          rw [h2']
        _ = (1 + q ^ (n + 1)) * (s ^ (n + 1) * confluentF s q (q ^ (n + 1))) -
            s ^ (n + 1) * s⁻¹ * confluentF s q (q ^ n) := by ring
        _ = (1 + q ^ (n + 1)) * (s ^ (n + 1) * confluentF s q (q ^ (n + 1))) -
            s ^ n * confluentF s q (q ^ n) := by
          have h3 : s ^ (n + 1) * s⁻¹ = s ^ n := by
            field_simp [hs]
            <;> ring
          rw [h3]

/-! ## The confluent series tends to 1 -/

/-! ## The Casoratian -/

/-- The discrete Casoratian of two sequences at N. -/
def casoratian (X Y : ℕ → ℂ) (N : ℕ) : ℂ :=
  X (N - 1) * Y N - X N * Y (N - 1)

/-- The Casoratian is constant for solutions of the continuant recurrence. -/
theorem casoratian_constant {X Y : ℕ → ℂ} (q : ℂ)
    (hX : ∀ n, X (n + 2) = (1 + q ^ (n + 1)) * X (n + 1) - X n)
    (hY : ∀ n, Y (n + 2) = (1 + q ^ (n + 1)) * Y (n + 1) - Y n) :
    ∀ N, casoratian X Y (N + 2) = casoratian X Y (N + 1) := by
  intro N
  unfold casoratian
  have h1 : N + 2 - 1 = N + 1 := by omega
  have h2 : N + 1 - 1 = N := by omega
  simp only [h1, h2]
  have hX' : X (N + 2) = (1 + q ^ (N + 1)) * X (N + 1) - X N := hX N
  have hY' : Y (N + 2) = (1 + q ^ (N + 1)) * Y (N + 1) - Y N := hY N
  rw [hX', hY']
  ring_nf

/-- rVal ≠ 0. -/
lemma rVal_ne_zero : rVal ≠ 0 := by
  intro h
  rw [rVal] at h
  simp at h
  exact omega_ne_zero h

/-- sVal ≠ 0. -/
lemma sVal_ne_zero : sVal ≠ 0 := by
  intro h
  rw [sVal] at h
  simp at h
  exact omega_ne_zero h

/-- rVal * sVal = 1. -/
lemma rVal_mul_sVal : rVal * sVal = 1 := by
  rw [rVal, sVal]
  simp [pow_two]
  ring_nf
  rw [Entry_8_2_2_Omega.omega_cubed]

/-- The U mode satisfies the recurrence for all n. -/
lemma U_recurrence_all (r q : ℂ) (hr : r ≠ 0) (hq : ‖q‖ < 1) (hrnorm : ‖r‖ = 1)
    (hrpoly : r ^ 2 - r + 1 = 0) :
    ∀ n, U r q (n + 2) = (1 + q ^ (n + 1)) * U r q (n + 1) - U r q n := by
  intro n
  exact U_recurrence r q (n + 2) (by omega) hr hq hrnorm hrpoly

/-- The V mode satisfies the recurrence for all n. -/
lemma V_recurrence_all (s q : ℂ) (hs : s ≠ 0) (hq : ‖q‖ < 1) (hsnorm : ‖s‖ = 1)
    (hspoly : s ^ 2 - s + 1 = 0) :
    ∀ n, V s q (n + 2) = (1 + q ^ (n + 1)) * V s q (n + 1) - V s q n := by
  intro n
  exact V_recurrence s q (n + 2) (by omega) hs hq hsnorm hspoly

/-- The Casoratian of U and V is constant. -/
lemma UV_casoratian_constant (q : ℂ) (hq : ‖q‖ < 1) :
    ∀ N, casoratian (U rVal q) (V sVal q) (N + 2) = casoratian (U rVal q) (V sVal q) (N + 1) := by
  have hU : ∀ n, U rVal q (n + 2) = (1 + q ^ (n + 1)) * U rVal q (n + 1) - U rVal q n :=
    U_recurrence_all rVal q rVal_ne_zero hq rVal_norm_one rVal_poly
  have hV : ∀ n, V sVal q (n + 2) = (1 + q ^ (n + 1)) * V sVal q (n + 1) - V sVal q n :=
    V_recurrence_all sVal q sVal_ne_zero hq sVal_norm_one sVal_poly
  exact casoratian_constant q hU hV

/-- The Casoratian of U and V at N = 1. -/
noncomputable def UV_casoratian (q : ℂ) : ℂ :=
  casoratian (U rVal q) (V sVal q) 1

/-- U_N / r^N tends to 1. -/
lemma U_asymptotic (q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (fun N : ℕ => U rVal q N / rVal ^ N) atTop (nhds 1) := by
  have h_eq : (fun N : ℕ => U rVal q N / rVal ^ N) = (fun N : ℕ => confluentF rVal q (q ^ N)) := by
    funext N
    rw [U]
    field_simp [rVal_ne_zero, pow_ne_zero]
  rw [h_eq]
  exact confluentF_tendsto_one rVal q hq rVal_norm_one

/-- V_N / s^N tends to 1. -/
lemma V_asymptotic (q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (fun N : ℕ => V sVal q N / sVal ^ N) atTop (nhds 1) := by
  have h_eq : (fun N : ℕ => V sVal q N / sVal ^ N) = (fun N : ℕ => confluentF sVal q (q ^ N)) := by
    funext N
    rw [V]
    field_simp [sVal_ne_zero, pow_ne_zero]
  rw [h_eq]
  exact confluentF_tendsto_one sVal q hq sVal_norm_one

/-- The Casoratian of U and V equals sVal - rVal. -/
theorem UV_casoratian_eq (q : ℂ) (hq : ‖q‖ < 1) :
    UV_casoratian q = sVal - rVal := by
  -- The Casoratian is constant
  have h_const : ∀ N, casoratian (U rVal q) (V sVal q) (N + 1) = casoratian (U rVal q) (V sVal q) 1 := by
    intro N
    induction N with
    | zero => rfl
    | succ N ih =>
      have h := UV_casoratian_constant q hq N
      rw [h, ih]
  -- Along the subsequence N = 3*v + 1, compute the limit
  -- U_(3v) / rVal^(3v) → 1 and V_(3v+1) / sVal^(3v+1) → 1
  -- U_(3v+1) / rVal^(3v+1) → 1 and V_(3v) / sVal^(3v) → 1
  -- Casoratian at N = 3v+1: U_(3v) * V_(3v+1) - U_(3v+1) * V_(3v)
  -- = rVal^(3v) * F_r(q^(3v)) * sVal^(3v+1) * F_s(q^(3v+1)) - rVal^(3v+1) * F_r(q^(3v+1)) * sVal^(3v) * F_s(q^(3v))
  -- = rVal^(3v) * sVal^(3v) * (sVal * F_r(q^(3v)) * F_s(q^(3v+1)) - rVal * F_r(q^(3v+1)) * F_s(q^(3v)))
  -- Since rVal * sVal = 1, we have rVal^(3v) * sVal^(3v) = 1
  -- And F_r(q^(3v)) → 1, F_s(q^(3v)) → 1, F_r(q^(3v+1)) → 1, F_s(q^(3v+1)) → 1
  -- So the Casoratian tends to sVal - rVal
  have h_asymptotic : Tendsto (fun v : ℕ => casoratian (U rVal q) (V sVal q) (3 * v + 1)) atTop (nhds (sVal - rVal)) := by
    -- Get the asymptotic behavior of U and V along the subsequences
    have h1 : Tendsto (fun v : ℕ => U rVal q (3 * v) / rVal ^ (3 * v)) atTop (nhds 1) := by
      have h_U : Tendsto (fun N : ℕ => U rVal q N / rVal ^ N) atTop (nhds 1) := U_asymptotic q hq
      have h_sub : Tendsto (fun v : ℕ => 3 * v) atTop atTop := by
        rw [tendsto_atTop_atTop]
        intro M
        use M
        intro v hv
        try simp only [Filter.mem_atTop] at *
        omega
      exact h_U.comp h_sub
    have h2 : Tendsto (fun v : ℕ => U rVal q (3 * v + 1) / rVal ^ (3 * v + 1)) atTop (nhds 1) := by
      have h_U : Tendsto (fun N : ℕ => U rVal q N / rVal ^ N) atTop (nhds 1) := U_asymptotic q hq
      have h_sub : Tendsto (fun v : ℕ => 3 * v + 1) atTop atTop := by
        rw [tendsto_atTop_atTop]
        intro M
        use M
        intro v hv
        try simp only [Filter.mem_atTop] at *
        omega
      exact h_U.comp h_sub
    have h3 : Tendsto (fun v : ℕ => V sVal q (3 * v) / sVal ^ (3 * v)) atTop (nhds 1) := by
      have h_V : Tendsto (fun N : ℕ => V sVal q N / sVal ^ N) atTop (nhds 1) := V_asymptotic q hq
      have h_sub : Tendsto (fun v : ℕ => 3 * v) atTop atTop := by
        rw [tendsto_atTop_atTop]
        intro M
        use M
        intro v hv
        try simp only [Filter.mem_atTop] at *
        omega
      exact h_V.comp h_sub
    have h4 : Tendsto (fun v : ℕ => V sVal q (3 * v + 1) / sVal ^ (3 * v + 1)) atTop (nhds 1) := by
      have h_V : Tendsto (fun N : ℕ => V sVal q N / sVal ^ N) atTop (nhds 1) := V_asymptotic q hq
      have h_sub : Tendsto (fun v : ℕ => 3 * v + 1) atTop atTop := by
        rw [tendsto_atTop_atTop]
        intro M
        use M
        intro v hv
        try simp only [Filter.mem_atTop] at *
        omega
      exact h_V.comp h_sub
    -- Compute the Casoratian
    have h5 : (fun v : ℕ => casoratian (U rVal q) (V sVal q) (3 * v + 1)) =
        (fun v : ℕ => U rVal q (3 * v) * V sVal q (3 * v + 1) - U rVal q (3 * v + 1) * V sVal q (3 * v)) := by
      funext v
      simp [casoratian]
      <;> omega
    rw [h5]
    -- Rewrite in terms of normalized sequences
    have h6 : (fun v : ℕ => U rVal q (3 * v) * V sVal q (3 * v + 1) - U rVal q (3 * v + 1) * V sVal q (3 * v)) =
        (fun v : ℕ => rVal ^ (3 * v) * sVal ^ (3 * v) *
          (sVal * (U rVal q (3 * v) / rVal ^ (3 * v)) *
           (V sVal q (3 * v + 1) / sVal ^ (3 * v + 1)) -
           rVal * (U rVal q (3 * v + 1) / rVal ^ (3 * v + 1)) *
           (V sVal q (3 * v) / sVal ^ (3 * v)))) := by
      funext v
      field_simp [rVal_ne_zero, sVal_ne_zero, pow_ne_zero]
      <;> ring_nf
      <;> simp [pow_add, pow_one, mul_assoc, mul_comm, mul_left_comm]
      <;> ring
    rw [h6]
    -- Since rVal * sVal = 1, we have rVal^(3v) * sVal^(3v) = 1
    -- Now compute the limit directly
    have h7 : Tendsto (fun v : ℕ => sVal * (U rVal q (3 * v) / rVal ^ (3 * v)) *
        (V sVal q (3 * v + 1) / sVal ^ (3 * v + 1)) -
        rVal * (U rVal q (3 * v + 1) / rVal ^ (3 * v + 1)) *
        (V sVal q (3 * v) / sVal ^ (3 * v))) atTop (nhds (sVal - rVal)) := by
      -- Each factor tends to 1
      have h8 : Tendsto (fun v : ℕ => (U rVal q (3 * v) / rVal ^ (3 * v)) *
          (V sVal q (3 * v + 1) / sVal ^ (3 * v + 1))) atTop (nhds 1) := by
        convert Tendsto.mul h1 h4 using 1 <;> (try rfl)
        <;> ring_nf
        <;> simp [one_mul]
      have h9 : Tendsto (fun v : ℕ => (U rVal q (3 * v + 1) / rVal ^ (3 * v + 1)) *
          (V sVal q (3 * v) / sVal ^ (3 * v))) atTop (nhds 1) := by
        convert Tendsto.mul h2 h3 using 1 <;> (try rfl)
        <;> ring_nf
        <;> simp [one_mul]
      -- Now compute the limit
      have h10 : Tendsto (fun v : ℕ => sVal * ((U rVal q (3 * v) / rVal ^ (3 * v)) *
          (V sVal q (3 * v + 1) / sVal ^ (3 * v + 1)))) atTop (nhds (sVal * 1)) := by
        apply Tendsto.mul tendsto_const_nhds h8
      have h11 : Tendsto (fun v : ℕ => rVal * ((U rVal q (3 * v + 1) / rVal ^ (3 * v + 1)) *
          (V sVal q (3 * v) / sVal ^ (3 * v)))) atTop (nhds (rVal * 1)) := by
        apply Tendsto.mul tendsto_const_nhds h9
      have h12 : Tendsto (fun v : ℕ => sVal * ((U rVal q (3 * v) / rVal ^ (3 * v)) *
          (V sVal q (3 * v + 1) / sVal ^ (3 * v + 1))) -
          rVal * ((U rVal q (3 * v + 1) / rVal ^ (3 * v + 1)) *
          (V sVal q (3 * v) / sVal ^ (3 * v)))) atTop (nhds (sVal * 1 - rVal * 1)) := by
        apply Tendsto.sub h10 h11
      -- Use filter_tendsto_congr to match the exact expression
      have h13 : (fun v : ℕ => sVal * ((U rVal q (3 * v) / rVal ^ (3 * v)) *
          (V sVal q (3 * v + 1) / sVal ^ (3 * v + 1))) -
          rVal * ((U rVal q (3 * v + 1) / rVal ^ (3 * v + 1)) *
          (V sVal q (3 * v) / sVal ^ (3 * v)))) =
          (fun v : ℕ => sVal * (U rVal q (3 * v) / rVal ^ (3 * v)) *
            (V sVal q (3 * v + 1) / sVal ^ (3 * v + 1)) -
            rVal * (U rVal q (3 * v + 1) / rVal ^ (3 * v + 1)) *
            (V sVal q (3 * v) / sVal ^ (3 * v))) := by
        funext v
        ring
      rw [h13] at h12
      convert h12 using 1 <;> (try rfl)
      <;> simp
      <;> ring
    -- Use filter_tendsto_congr to replace rVal^(3v) * sVal^(3v) with 1
    have h8 : (fun v : ℕ => rVal ^ (3 * v) * sVal ^ (3 * v) *
        (sVal * (U rVal q (3 * v) / rVal ^ (3 * v)) *
         (V sVal q (3 * v + 1) / sVal ^ (3 * v + 1)) -
         rVal * (U rVal q (3 * v + 1) / rVal ^ (3 * v + 1)) *
         (V sVal q (3 * v) / sVal ^ (3 * v)))) =
        (fun v : ℕ => sVal * (U rVal q (3 * v) / rVal ^ (3 * v)) *
          (V sVal q (3 * v + 1) / sVal ^ (3 * v + 1)) -
          rVal * (U rVal q (3 * v + 1) / rVal ^ (3 * v + 1)) *
          (V sVal q (3 * v) / sVal ^ (3 * v))) := by
      funext v
      have h9 : rVal ^ (3 * v) * sVal ^ (3 * v) = 1 := by
        have h10 : rVal ^ (3 * v) * sVal ^ (3 * v) = (rVal * sVal) ^ (3 * v) := by rw [← mul_pow]
        rw [h10, rVal_mul_sVal]
        simp
      rw [h9]
      ring
    rw [h8]
    exact h7
  -- Since the Casoratian is constant and tends to sVal - rVal, it equals sVal - rVal
  have h_final : casoratian (U rVal q) (V sVal q) 1 = sVal - rVal := by
    -- The function is constant (equals casoratian (U rVal q) (V sVal q) 1 for all N)
    have h1 : (fun v : ℕ => casoratian (U rVal q) (V sVal q) (3 * v + 1)) = (fun _ : ℕ => casoratian (U rVal q) (V sVal q) 1) := by
      funext v
      have h2 := h_const (3 * v)
      simpa using h2
    -- Constant function tends to its value
    have h2 : Tendsto (fun _ : ℕ => casoratian (U rVal q) (V sVal q) 1) atTop (nhds (casoratian (U rVal q) (V sVal q) 1)) :=
      tendsto_const_nhds
    have h3 : Tendsto (fun v : ℕ => casoratian (U rVal q) (V sVal q) (3 * v + 1)) atTop (nhds (sVal - rVal)) := h_asymptotic
    -- Use function equality to get tendsto for the constant function
    have h4 : Tendsto (fun _ : ℕ => casoratian (U rVal q) (V sVal q) 1) atTop (nhds (sVal - rVal)) := by
      rw [h1] at h3
      exact h3
    -- Uniqueness of limits
    apply tendsto_nhds_unique h2 h4
  rw [UV_casoratian]
  exact h_final

/-- The Casoratian of U and V is nonzero. -/
theorem UV_casoratian_ne_zero (q : ℂ) (hq : ‖q‖ < 1) :
    UV_casoratian q ≠ 0 := by
  rw [UV_casoratian_eq q hq]
  intro h
  have h1 : rVal ≠ sVal := rVal_ne_sVal
  apply h1
  -- sVal - rVal = 0 implies sVal = rVal, so rVal = sVal
  rw [sub_eq_zero] at h
  exact Eq.symm h

/-! ## Basis representation of P and Q -/

/-- The P continuant expressed in terms of the U and V modes.
    P_N = (U_0 * V_N - V_0 * U_N) / (sVal - rVal) -/
theorem P_basis (q : ℂ) (hq : ‖q‖ < 1) (N : ℕ) :
    P q N = (U rVal q 0 * V sVal q N - V sVal q 0 * U rVal q N) / (sVal - rVal) := by
  -- Both sides satisfy the same recurrence relation
  -- and have the same initial values at N = 0, 1
  have h_rec : ∀ n, (U rVal q 0 * V sVal q (n + 2) - V sVal q 0 * U rVal q (n + 2)) / (sVal - rVal) =
      (1 + q ^ (n + 1)) * (U rVal q 0 * V sVal q (n + 1) - V sVal q 0 * U rVal q (n + 1)) / (sVal - rVal) -
      (U rVal q 0 * V sVal q n - V sVal q 0 * U rVal q n) / (sVal - rVal) := by
    intro n
    have hU := U_recurrence_all rVal q rVal_ne_zero hq rVal_norm_one rVal_poly
    have hV := V_recurrence_all sVal q sVal_ne_zero hq sVal_norm_one sVal_poly
    have hU_n2 : U rVal q (n + 2) = (1 + q ^ (n + 1)) * U rVal q (n + 1) - U rVal q n := hU n
    have hV_n2 : V sVal q (n + 2) = (1 + q ^ (n + 1)) * V sVal q (n + 1) - V sVal q n := hV n
    rw [hU_n2, hV_n2]
    field_simp [sub_ne_zero.mpr (rVal_ne_sVal)]
    ring
  -- Check initial values
  have h0 : P q 0 = (U rVal q 0 * V sVal q 0 - V sVal q 0 * U rVal q 0) / (sVal - rVal) := by
    simp [P]
    field_simp [sub_ne_zero.mpr (rVal_ne_sVal)]
    ring
  have h1 : P q 1 = (U rVal q 0 * V sVal q 1 - V sVal q 0 * U rVal q 1) / (sVal - rVal) := by
    simp [P]
    -- Need to show: sVal - rVal = U_0 * V_1 - V_0 * U_1
    -- This is exactly the Casoratian at N = 1 (up to commutativity)
    have hW : U rVal q 0 * V sVal q 1 - U rVal q 1 * V sVal q 0 = sVal - rVal := by
      rw [← UV_casoratian_eq q hq]
      simp [UV_casoratian, casoratian]
    -- Use commutativity to match the form in the goal
    have h_comm : U rVal q 1 * V sVal q 0 = V sVal q 0 * U rVal q 1 := by ring
    rw [h_comm] at hW
    have h_div : (U rVal q 0 * V sVal q 1 - V sVal q 0 * U rVal q 1) / (sVal - rVal) = 1 := by
      rw [hW]
      apply div_self
      intro h
      rw [sub_eq_zero] at h
      exact rVal_ne_sVal (Eq.symm h)
    rw [h_div]
  -- By induction, P_N equals the basis representation
  cases N with
  | zero => exact h0
  | succ N =>
    cases N with
    | zero => exact h1
    | succ n =>
      have hP := P_recurrence q n
      have h_basis := h_rec n
      have h_n := P_basis q hq n
      have h_n1 := P_basis q hq (n + 1)
      rw [hP, h_n, h_n1]
      rw [h_basis]
      ring

/-- The Q continuant expressed in terms of the U and V modes.
    Q_N = ((V_1 - V_0) * U_N + (U_0 - U_1) * V_N) / (sVal - rVal) -/
theorem Q_basis (q : ℂ) (hq : ‖q‖ < 1) (N : ℕ) :
    Q q N = ((V sVal q 1 - V sVal q 0) * U rVal q N + (U rVal q 0 - U rVal q 1) * V sVal q N) / (sVal - rVal) := by
  -- Both sides satisfy the same recurrence relation
  have h_rec : ∀ n,
      ((V sVal q 1 - V sVal q 0) * U rVal q (n + 2) + (U rVal q 0 - U rVal q 1) * V sVal q (n + 2)) / (sVal - rVal) =
      (1 + q ^ (n + 1)) * ((V sVal q 1 - V sVal q 0) * U rVal q (n + 1) + (U rVal q 0 - U rVal q 1) * V sVal q (n + 1)) / (sVal - rVal) -
      ((V sVal q 1 - V sVal q 0) * U rVal q n + (U rVal q 0 - U rVal q 1) * V sVal q n) / (sVal - rVal) := by
    intro n
    have hU := U_recurrence_all rVal q rVal_ne_zero hq rVal_norm_one rVal_poly
    have hV := V_recurrence_all sVal q sVal_ne_zero hq sVal_norm_one sVal_poly
    have hU_n2 : U rVal q (n + 2) = (1 + q ^ (n + 1)) * U rVal q (n + 1) - U rVal q n := hU n
    have hV_n2 : V sVal q (n + 2) = (1 + q ^ (n + 1)) * V sVal q (n + 1) - V sVal q n := hV n
    rw [hU_n2, hV_n2]
    field_simp [sub_ne_zero.mpr (rVal_ne_sVal)]
    ring
  -- Check initial values
  have h0 : Q q 0 = ((V sVal q 1 - V sVal q 0) * U rVal q 0 + (U rVal q 0 - U rVal q 1) * V sVal q 0) / (sVal - rVal) := by
    simp [Q]
    -- Simplify the numerator
    have h_num : (V sVal q 1 - V sVal q 0) * U rVal q 0 + (U rVal q 0 - U rVal q 1) * V sVal q 0 =
        U rVal q 0 * V sVal q 1 - U rVal q 1 * V sVal q 0 := by
      ring
    rw [h_num]
    -- This equals the Casoratian at N = 1
    have hW : U rVal q 0 * V sVal q 1 - U rVal q 1 * V sVal q 0 = sVal - rVal := by
      rw [← UV_casoratian_eq q hq]
      simp [UV_casoratian, casoratian]
    rw [hW]
    have h_div : (sVal - rVal) / (sVal - rVal) = 1 := by
      apply div_self
      intro h
      rw [sub_eq_zero] at h
      exact rVal_ne_sVal (Eq.symm h)
    rw [h_div]
  have h1 : Q q 1 = ((V sVal q 1 - V sVal q 0) * U rVal q 1 + (U rVal q 0 - U rVal q 1) * V sVal q 1) / (sVal - rVal) := by
    simp [Q]
    -- Simplify the numerator
    have h_num : (V sVal q 1 - V sVal q 0) * U rVal q 1 + (U rVal q 0 - U rVal q 1) * V sVal q 1 =
        U rVal q 0 * V sVal q 1 - U rVal q 1 * V sVal q 0 := by
      ring
    rw [h_num]
    -- This equals the Casoratian at N = 1
    have hW : U rVal q 0 * V sVal q 1 - U rVal q 1 * V sVal q 0 = sVal - rVal := by
      rw [← UV_casoratian_eq q hq]
      simp [UV_casoratian, casoratian]
    rw [hW]
    have h_div : (sVal - rVal) / (sVal - rVal) = 1 := by
      apply div_self
      intro h
      rw [sub_eq_zero] at h
      exact rVal_ne_sVal (Eq.symm h)
    rw [h_div]
  -- By induction, Q_N equals the basis representation
  cases N with
  | zero => exact h0
  | succ N =>
    cases N with
    | zero => exact h1
    | succ n =>
      have hQ := Q_recurrence q n
      have h_basis := h_rec n
      have h_n := Q_basis q hq n
      have h_n1 := Q_basis q hq (n + 1)
      rw [hQ, h_n, h_n1]
      rw [h_basis]
      ring

/-! ## Boundary q-series identities -/

/-- The confluent series F_r(1) equals qPochInf(omega*q, q) * qPochInf(q^2, q^3).
    This is Entry 8.2.1, derived from entry_8_2_1.

    Key observation: (q^3;q^3)_n = (q;q)_n * (omega*q;q)_n * (omega^2*q;q)_n
    by the cubic residue product formula. -/
theorem confluentF_rVal_one (q : ℂ) (hq : ‖q‖ < 1) :
    confluentF rVal q 1 = qPochInf (omega * q) q * qPochInf (q ^ 2) (q ^ 3) := by
  -- First, check the Regular condition for Entry 8.2.1
  have h_regular : RNotes.PartI.Chapter08.Entry_8_2_1.Regular q := by
    intro n
    rw [RNotes.PartI.Chapter08.Entry_8_2_1_Proof.qPoch_eq_finiteQPoch]
    have h : ‖q ^ 3‖ < 1 := by
      rw [norm_pow]
      have h' : ‖q‖ ^ 3 < 1 := by
        have h'' : ‖q‖ < 1 := hq
        have h''' : ‖q‖ ≥ 0 := norm_nonneg _
        nlinarith [pow_two_nonneg (‖q‖ : ℝ), pow_two_nonneg (‖q‖ ^ 2 : ℝ)]
      exact h'
    exact RNotes.finiteQPoch_ne_zero_of_norm_lt_one (q ^ 3) (q ^ 3) h h n
  -- Apply entry_8_2_1 to get the series identity
  have h_entry821 : RNotes.PartI.Chapter08.Entry_8_2_1.literalStatement q :=
    RNotes.PartI.Chapter08.Entry_8_2_1_Proof.entry_8_2_1 q hq h_regular
  -- The literalStatement is: ‖q‖ < 1 → Regular q → (series = product)
  have h_series := h_entry821 hq h_regular
  -- Show that the Entry 8.2.1 series equals the confluent series F_r(1)
  -- by using the cubic factorization
  have h_confluent_eq_entry821 : confluentF rVal q 1 =
      ∑' n : ℕ, (-omega) ^ n * q ^ (n * (n + 1) / 2) *
        RNotes.PartI.Chapter08.Entry_8_2_1.qPoch (omega * q) q n /
        RNotes.PartI.Chapter08.Entry_8_2_1.qPoch (q ^ 3) (q ^ 3) n := by
    -- Use tsum_congr to show termwise equality
    have h_term : ∀ n, confluentTerm rVal q 1 n =
        (-omega) ^ n * q ^ (n * (n + 1) / 2) *
        RNotes.PartI.Chapter08.Entry_8_2_1.qPoch (omega * q) q n /
        RNotes.PartI.Chapter08.Entry_8_2_1.qPoch (q ^ 3) (q ^ 3) n := by
      intro n
      -- Entry_8_2_1.omega and omega are definitionally equal
      have h_omega : Entry_8_2_1.omega = omega := by rfl
      -- Use the cubic factorization
      have h_cubic : RNotes.PartI.Chapter08.Entry_8_2_1.qPoch (q ^ 3) (q ^ 3) n =
          RNotes.PartI.Chapter08.Entry_8_2_1.qPoch q q n *
          RNotes.PartI.Chapter08.Entry_8_2_1.qPoch (Entry_8_2_1.omega * q) q n *
          RNotes.PartI.Chapter08.Entry_8_2_1.qPoch (Entry_8_2_1.omega ^ 2 * q) q n := by
        rw [RNotes.PartI.Chapter08.Entry_8_2_1_Proof.finite_cubic_qPoch_factorization]
      -- Apply h_omega to h_cubic
      have h_cubic' : RNotes.PartI.Chapter08.Entry_8_2_1.qPoch (q ^ 3) (q ^ 3) n =
          RNotes.PartI.Chapter08.Entry_8_2_1.qPoch q q n *
          RNotes.PartI.Chapter08.Entry_8_2_1.qPoch (omega * q) q n *
          RNotes.PartI.Chapter08.Entry_8_2_1.qPoch (omega ^ 2 * q) q n := by
        rw [h_cubic]
        simp [h_omega]
      -- Show that (-omega)^2 = omega^2
      have h_rsq : (-omega) ^ 2 = omega ^ 2 := by
        rw [pow_two]
        ring_nf
      -- Simplify using the cubic factorization
      rw [confluentTerm, confluentCoeff, rVal, h_cubic']
      -- Use the bridge lemma to convert Entry_8_2_1.qPoch to finiteQPoch
      rw [RNotes.PartI.Chapter08.Entry_8_2_1_Proof.qPoch_eq_finiteQPoch,
          RNotes.PartI.Chapter08.Entry_8_2_1_Proof.qPoch_eq_finiteQPoch,
          RNotes.PartI.Chapter08.Entry_8_2_1_Proof.qPoch_eq_finiteQPoch]
      simp [h_rsq, RNotesQseries.triangular]
      -- Now cancel the (omega*q;q)_n factor
      have h_nonzero : Upstream.finiteQPoch (omega * q) q n ≠ 0 := by
        have h : ‖omega * q‖ < 1 := by
          calc
            ‖omega * q‖ = ‖omega‖ * ‖q‖ := by rw [norm_mul]
            _ = 1 * ‖q‖ := by rw [Entry_8_2_2_Omega.omega_norm_one]
            _ = ‖q‖ := by ring
            _ < 1 := hq
        exact RNotes.finiteQPoch_ne_zero_of_norm_lt_one (omega * q) q h hq n
      field_simp [h_nonzero]
      <;> ring_nf
    calc
      confluentF rVal q 1 = ∑' n, confluentTerm rVal q 1 n := rfl
      _ = ∑' n, (-omega) ^ n * q ^ (n * (n + 1) / 2) *
          RNotes.PartI.Chapter08.Entry_8_2_1.qPoch (omega * q) q n /
          RNotes.PartI.Chapter08.Entry_8_2_1.qPoch (q ^ 3) (q ^ 3) n := by
        apply tsum_congr
        intro n
        exact h_term n
  -- Combine the equalities
  rw [h_confluent_eq_entry821]
  -- Now use the Entry 8.2.1 result
  have h_eq : (∑' n : ℕ, (-omega) ^ n * q ^ (n * (n + 1) / 2) *
      RNotes.PartI.Chapter08.Entry_8_2_1.qPoch (omega * q) q n /
      RNotes.PartI.Chapter08.Entry_8_2_1.qPoch (q ^ 3) (q ^ 3) n) =
      RNotes.PartI.Chapter08.Entry_8_2_1.qPochInf (omega * q) q *
      RNotes.PartI.Chapter08.Entry_8_2_1.qPochInf (q ^ 2) (q ^ 3) := by
    first | exact h_series
          | (have hsimpa_aux := h_series; simp [RNotes.PartI.Chapter08.Entry_8_2_1.literalStatement] at hsimpa_aux; exact hsimpa_aux)
          | (have hsimpa_aux := h_series; simp [RNotes.PartI.Chapter08.Entry_8_2_1.literalStatement] at hsimpa_aux ⊢; exact hsimpa_aux)
          | (delta RNotes.PartI.Chapter08.Entry_8_2_1.literalStatement; simpa [RNotes.PartI.Chapter08.Entry_8_2_1.literalStatement] using h_series)
          | simpa [RNotes.PartI.Chapter08.Entry_8_2_1.literalStatement] using h_series
  rw [h_eq]
  -- Convert Entry_8_2_1.qPochInf to RNotes.qPochhammerInfinity
  simp [RNotes.PartI.Chapter08.Entry_8_2_1_Proof.qPochInf_eq_qPochhammerInfinity]
  -- RNotes.qPochhammerInfinity and Entry_8_2_2.qPochInf are definitionally equal
  rfl

/-! ## Lemma 8.2.6 from Part II Entry 4.2.3

MASTER 2026-09-25. Entry 4.2.3 (Part II, `statement_of_admissible`, proved) at
A = 0, b = -a, c = -a/b is (8.2.12) term by term. At (A, b, c) = (0, -omega, -omega^2)
it gives F_r(1) = (omega q;q)_inf (q^2;q^3)_inf (`S1_eq`); at (0, -omega, -omega^2/q)
(the book's b -> b q) it gives F_r(1) - omega^2 F_r(q) = (omega q;q)_inf (E1 - omega^2 E2)
(`S12_eq`), where E1, E2 are Euler's q^3 series. With E1 = (q;q^3)_inf this is (8.2.17).
-/

section Lemma826
open RNotes.PartII.Chapter04

lemma hom0' (x q : ℂ) (n : ℕ) : Entry_4_2_3.homogeneousPoch 0 x q n = x ^ n := by
  unfold Entry_4_2_3.homogeneousPoch RNotes.PartII.Chapter01.Entry_1_3_2.scaledFinitePoch
  simp

lemma fq0' (q : ℂ) (n : ℕ) : RNotes.Upstream.finiteQPoch (0:ℂ) q n = 1 := by
  induction n with
  | zero => exact RNotes.Upstream.finiteQPoch_zero _ _
  | succ n ih => rw [RNotes.Upstream.finiteQPoch_succ, ih]; simp

lemma qinf0' (q : ℂ) : RNotes.qPochhammerInfinity 0 q = 1 := by
  simp [RNotes.qPochhammerInfinity, RNotes.qPochhammerFactor]

lemma cubic' (q : ℂ) (n : ℕ) :
    RNotes.Upstream.finiteQPoch (q ^ 3) (q ^ 3) n =
      RNotes.Upstream.finiteQPoch q q n * RNotes.Upstream.finiteQPoch (omega * q) q n *
        RNotes.Upstream.finiteQPoch (omega ^ 2 * q) q n := by
  have h := Entry_8_2_1_Proof.finite_cubic_qPoch_factorization q n
  simp only [Entry_8_2_1_Proof.qPoch_eq_finiteQPoch] at h
  exact h

lemma omega_norm' : ‖omega‖ = 1 := Entry_8_2_2_Omega.omega_norm_one

lemma adm_of_norm (x q : ℂ) (hq : ‖q‖ < 1) (hx : ‖x‖ = 1) :
    Entry_4_2_3.DenominatorAdmissible (-x) q := by
  intro n
  rw [show - -x * q = x * q by ring]
  exact RNotes.finiteQPoch_ne_zero_of_norm_lt_one _ q (by rw [norm_mul, hx, one_mul]; exact hq) hq n

lemma src_exp (n : ℕ) :
    Entry_4_2_3.sourceExponent n = 2 * n + 3 * RNotes.PartII.Chapter01.Entry_1_6_1.backwardTriangular n := by
  unfold Entry_4_2_3.sourceExponent RNotes.PartII.Chapter01.Entry_1_6_1.backwardTriangular
    RNotesQseries.triangular
  rw [RNotes.forward_triangular_eq_choose_add, Nat.choose_two_right]
  ring

theorem S1_eq (q : ℂ) (hq : ‖q‖ < 1) :
    confluentF rVal q 1 =
      qPochInf (omega * q) q *
        RNotes.PartII.Chapter01.Entry_1_7_3.eulerProductSeries (q ^ 3) (q ^ 2) := by
  have hb := adm_of_norm omega q hq omega_norm'
  have hc := adm_of_norm (omega ^ 2) q hq (by rw [norm_pow, omega_norm', one_pow])
  have h := Entry_4_2_3.statement_of_admissible 0 (-omega) (-omega ^ 2) q hq hb hc
  unfold Entry_4_2_3.statement Entry_4_2_3.prefactor Entry_4_2_3.leftSeries
    Entry_4_2_3.rightSeries at h
  rw [qinf0', show - -omega * q = omega * q by ring] at h
  have hL : (∑' n : ℕ, Entry_4_2_3.leftTerm 0 (-omega) (-omega ^ 2) q n) = confluentF rVal q 1 := by
    unfold confluentF ConfluentBasis.confluentF
    refine tsum_congr fun n => ?_
    unfold Entry_4_2_3.leftTerm ConfluentBasis.confluentTerm ConfluentBasis.confluentCoeff
    rw [hom0', rVal, one_pow, mul_one, show (-omega) ^ 2 * q = - -omega ^ 2 * q by ring]
  have hR : (∑' n : ℕ, Entry_4_2_3.rightTerm 0 (-omega) (-omega ^ 2) q n) =
      RNotes.PartII.Chapter01.Entry_1_7_3.eulerProductSeries (q ^ 3) (q ^ 2) := by
    unfold RNotes.PartII.Chapter01.Entry_1_7_3.eulerProductSeries
    refine tsum_congr fun n => ?_
    unfold Entry_4_2_3.rightTerm RNotes.PartII.Chapter01.Entry_1_7_3.eulerProductTerm
    rw [fq0', hom0', hom0', cubic', src_exp, pow_add, pow_mul, pow_mul,
      show - -omega * q = omega * q by ring, show - -omega ^ 2 * q = omega ^ 2 * q by ring]
    have h3 : omega ^ 3 = 1 := Entry_8_2_2_Omega.omega_cubed
    have hw : (-omega) ^ n * (-omega ^ 2) ^ n = 1 := by
      rw [← mul_pow, show -omega * -omega ^ 2 = omega ^ 3 by ring, h3, one_pow]
    rw [show (-1 : ℂ) ^ n * 1 * (-omega) ^ n * (-omega ^ 2) ^ n = (-1) ^ n * ((-omega) ^ n * (-omega ^ 2) ^ n) by ring, hw]
    ring
  rw [hL, hR] at h
  have hA : qPochInf (omega * q) q ≠ 0 :=
    RNotes.qPochhammerInfinity_ne_zero_of_finiteQPoch (omega * q) q hq
      (fun n => RNotes.finiteQPoch_ne_zero_of_norm_lt_one _ q
        (by rw [norm_mul, omega_norm', one_mul]; exact hq) hq n)
  have hA' : RNotes.qPochhammerInfinity (omega * q) q = qPochInf (omega * q) q := rfl
  rw [hA'] at h
  field_simp at h
  linear_combination h
lemma fq_shift (x q : ℂ) (n : ℕ) :
    RNotes.Upstream.finiteQPoch x q n * (1 - x * q ^ n) =
      (1 - x) * RNotes.Upstream.finiteQPoch (x * q) q n := by
  induction n with
  | zero => simp [RNotes.Upstream.finiteQPoch_zero]
  | succ n ih =>
    rw [RNotes.Upstream.finiteQPoch_succ, RNotes.Upstream.finiteQPoch_succ, ← mul_assoc, ← ih]
    ring

lemma omega_sq_ne_one : omega ^ 2 ≠ 1 := by
  intro h
  apply rVal_ne_sVal
  have h3 : omega ^ 3 = 1 := Entry_8_2_2_Omega.omega_cubed
  have h1 : omega = 1 := by linear_combination h3 - omega * h
  rw [rVal, sVal, h1]; norm_num

lemma fq_omega_sq_ne (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    RNotes.Upstream.finiteQPoch (omega ^ 2) q n ≠ 0 := by
  have hne : 1 - omega ^ 2 ≠ 0 := sub_ne_zero.mpr (Ne.symm omega_sq_ne_one)
  have h := fq_shift (omega ^ 2) q n
  have h2 : RNotes.Upstream.finiteQPoch (omega ^ 2 * q) q n ≠ 0 :=
    RNotes.finiteQPoch_ne_zero_of_norm_lt_one _ q
      (by rw [norm_mul, norm_pow, omega_norm', one_pow, one_mul]; exact hq) hq n
  intro h0
  rw [h0, zero_mul] at h
  exact mul_ne_zero hne h2 h.symm

theorem S12_eq (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    confluentF rVal q 1 - omega ^ 2 * confluentF rVal q q =
      qPochInf (omega * q) q *
        (RNotes.PartII.Chapter01.Entry_1_7_3.eulerProductSeries (q ^ 3) q -
          omega ^ 2 * RNotes.PartII.Chapter01.Entry_1_7_3.eulerProductSeries (q ^ 3) (q ^ 2)) := by
  have hb := adm_of_norm omega q hq omega_norm'
  have hc : Entry_4_2_3.DenominatorAdmissible (-(omega ^ 2 / q)) q := by
    intro n
    rw [show - -(omega ^ 2 / q) * q = omega ^ 2 by field_simp]
    exact fq_omega_sq_ne q hq n
  have h := Entry_4_2_3.statement_of_admissible 0 (-omega) (-(omega ^ 2 / q)) q hq hb hc
  unfold Entry_4_2_3.statement Entry_4_2_3.prefactor Entry_4_2_3.leftSeries
    Entry_4_2_3.rightSeries at h
  rw [qinf0', show - -omega * q = omega * q by ring] at h
  have hne : 1 - omega ^ 2 ≠ 0 := sub_ne_zero.mpr (Ne.symm omega_sq_ne_one)
  have h3 : omega ^ 3 = 1 := Entry_8_2_2_Omega.omega_cubed
  have hsum1 := ConfluentBasis.confluentTerm_summable rVal q 1 hq rVal_norm_one
  have hsumq := ConfluentBasis.confluentTerm_summable rVal q q hq rVal_norm_one
  have hq3 : ‖q ^ 3‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (by norm_num)
  have he1 := RNotes.PartII.Chapter01.Entry_1_7_3.eulerProductTerm_summable (q ^ 3) q hq3
  have he2 := RNotes.PartII.Chapter01.Entry_1_7_3.eulerProductTerm_summable (q ^ 3) (q ^ 2) hq3
  have hL : (1 - omega ^ 2) * (∑' n : ℕ, Entry_4_2_3.leftTerm 0 (-omega) (-(omega ^ 2 / q)) q n) =
      confluentF rVal q 1 - omega ^ 2 * confluentF rVal q q := by
    unfold confluentF ConfluentBasis.confluentF
    rw [← tsum_mul_left, ← tsum_mul_left, ← hsum1.tsum_sub (hsumq.mul_left _)]
    refine tsum_congr fun n => ?_
    unfold Entry_4_2_3.leftTerm ConfluentBasis.confluentTerm ConfluentBasis.confluentCoeff
    rw [hom0', rVal, one_pow, mul_one, show - -(omega ^ 2 / q) * q = omega ^ 2 by field_simp,
      show (-omega) ^ 2 * q = omega ^ 2 * q by ring]
    have hf := fq_shift (omega ^ 2) q n
    have hA := fq_omega_sq_ne q hq n
    have hB : RNotes.Upstream.finiteQPoch (omega ^ 2 * q) q n ≠ 0 :=
      RNotes.finiteQPoch_ne_zero_of_norm_lt_one _ q
        (by rw [norm_mul, norm_pow, omega_norm', one_pow, one_mul]; exact hq) hq n
    have hC : RNotes.Upstream.finiteQPoch q q n ≠ 0 :=
      RNotes.finiteQPoch_ne_zero_of_norm_lt_one _ q hq hq n
    have key : (1 - omega ^ 2) / RNotes.Upstream.finiteQPoch (omega ^ 2) q n =
        (1 - omega ^ 2 * q ^ n) / RNotes.Upstream.finiteQPoch (omega ^ 2 * q) q n := by
      rw [div_eq_div_iff hA hB]; linear_combination -hf
    calc (1 - omega ^ 2) * ((-omega) ^ n * q ^ RNotesQseries.triangular n /
          (RNotes.Upstream.finiteQPoch q q n * RNotes.Upstream.finiteQPoch (omega ^ 2) q n))
        = (-omega) ^ n * q ^ RNotesQseries.triangular n / RNotes.Upstream.finiteQPoch q q n *
            ((1 - omega ^ 2) / RNotes.Upstream.finiteQPoch (omega ^ 2) q n) := by ring
      _ = (-omega) ^ n * q ^ RNotesQseries.triangular n / RNotes.Upstream.finiteQPoch q q n *
            ((1 - omega ^ 2 * q ^ n) / RNotes.Upstream.finiteQPoch (omega ^ 2 * q) q n) := by rw [key]
      _ = _ := by ring
  have hR : (1 - omega ^ 2) * (∑' n : ℕ, Entry_4_2_3.rightTerm 0 (-omega) (-(omega ^ 2 / q)) q n) =
      RNotes.PartII.Chapter01.Entry_1_7_3.eulerProductSeries (q ^ 3) q -
        omega ^ 2 * RNotes.PartII.Chapter01.Entry_1_7_3.eulerProductSeries (q ^ 3) (q ^ 2) := by
    unfold RNotes.PartII.Chapter01.Entry_1_7_3.eulerProductSeries
    rw [← tsum_mul_left, ← tsum_mul_left, ← he1.tsum_sub (he2.mul_left _)]
    refine tsum_congr fun n => ?_
    unfold Entry_4_2_3.rightTerm RNotes.PartII.Chapter01.Entry_1_7_3.eulerProductTerm
    rw [fq0', hom0', hom0', cubic', src_exp, pow_add, pow_mul, pow_mul,
      show - -omega * q = omega * q by ring, show - -(omega ^ 2 / q) * q = omega ^ 2 by field_simp]
    have hf := fq_shift (omega ^ 2) q n
    have hA := fq_omega_sq_ne q hq n
    have hB : RNotes.Upstream.finiteQPoch (omega ^ 2 * q) q n ≠ 0 :=
      RNotes.finiteQPoch_ne_zero_of_norm_lt_one _ q
        (by rw [norm_mul, norm_pow, omega_norm', one_pow, one_mul]; exact hq) hq n
    have hC : RNotes.Upstream.finiteQPoch q q n ≠ 0 :=
      RNotes.finiteQPoch_ne_zero_of_norm_lt_one _ q hq hq n
    have hD : RNotes.Upstream.finiteQPoch (omega * q) q n ≠ 0 :=
      RNotes.finiteQPoch_ne_zero_of_norm_lt_one _ q
        (by rw [norm_mul, omega_norm', one_mul]; exact hq) hq n
    have key : (1 - omega ^ 2) / RNotes.Upstream.finiteQPoch (omega ^ 2) q n =
        (1 - omega ^ 2 * q ^ n) / RNotes.Upstream.finiteQPoch (omega ^ 2 * q) q n := by
      rw [div_eq_div_iff hA hB]; linear_combination -hf
    have hpow : (-omega) ^ n * (-(omega ^ 2 / q)) ^ n = (q ^ n)⁻¹ := by
      rw [← mul_pow, show -omega * -(omega ^ 2 / q) = omega ^ 3 / q by ring, h3, one_div, inv_pow]
    have hqn : q ^ n ≠ 0 := pow_ne_zero _ hq0
    calc _
        = (-1 : ℂ) ^ n * ((-omega) ^ n * (-(omega ^ 2 / q)) ^ n) * (q ^ 2) ^ n *
            (q ^ 3) ^ RNotes.PartII.Chapter01.Entry_1_6_1.backwardTriangular n /
            (RNotes.Upstream.finiteQPoch q q n * RNotes.Upstream.finiteQPoch (omega * q) q n) *
            ((1 - omega ^ 2) / RNotes.Upstream.finiteQPoch (omega ^ 2) q n) := by ring
      _ = (-1 : ℂ) ^ n * (q ^ n)⁻¹ * (q ^ 2) ^ n *
            (q ^ 3) ^ RNotes.PartII.Chapter01.Entry_1_6_1.backwardTriangular n /
            (RNotes.Upstream.finiteQPoch q q n * RNotes.Upstream.finiteQPoch (omega * q) q n) *
            ((1 - omega ^ 2 * q ^ n) / RNotes.Upstream.finiteQPoch (omega ^ 2 * q) q n) := by
        rw [hpow, key]
      _ = _ := by
        field_simp
        ring
  have hA0 : qPochInf (omega * q) q ≠ 0 :=
    RNotes.qPochhammerInfinity_ne_zero_of_finiteQPoch (omega * q) q hq
      (fun n => RNotes.finiteQPoch_ne_zero_of_norm_lt_one _ q
        (by rw [norm_mul, omega_norm', one_mul]; exact hq) hq n)
  have h' := congrArg (fun x => (1 - omega ^ 2) * x) h
  try simp only at h'
  rw [show ∀ X L : ℂ, (1 - omega ^ 2) * (1 / X * L) = 1 / X * ((1 - omega ^ 2) * L) from
      fun X L => by ring, hL, hR,
    show RNotes.qPochhammerInfinity (omega * q) q = qPochInf (omega * q) q from rfl] at h'
  field_simp at h'
  linear_combination h'

end Lemma826

/-- Lemma 8.2.6, equation (8.2.17): F_r(1) + omega * F_r(q) identity.
    Numerically verified by the user at q = 0.3, 0.5, 0.2+0.3i, -0.4. -/
theorem confluentF_rVal_one_plus_omega_q (q : ℂ) (hq : ‖q‖ < 1) :
    confluentF rVal q 1 + omega * confluentF rVal q q =
        -omega ^ 2 * qPochInf (omega * q) q * qPochInf q (q ^ 3) := by
  have h3 : omega ^ 3 = 1 := Entry_8_2_2_Omega.omega_cubed
  have hs : omega ^ 2 + omega + 1 = 0 := Entry_8_2_2_Omega.omega_squared_add_omega_add_one
  by_cases hq0 : q = 0
  · subst hq0
    have hc : ∀ t : ℂ, confluentF rVal 0 t = 1 := by
      intro t
      unfold confluentF ConfluentBasis.confluentF
      rw [tsum_eq_single 0]
      · simp [ConfluentBasis.confluentTerm, ConfluentBasis.confluentCoeff,
          RNotes.Upstream.finiteQPoch_zero, RNotesQseries.triangular]
      · intro n hn
        have htri : RNotesQseries.triangular n ≠ 0 := by
          unfold RNotesQseries.triangular
          have h2 : 2 ≤ n * (n + 1) := by
            obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
            nlinarith
          omega
        simp [ConfluentBasis.confluentTerm, ConfluentBasis.confluentCoeff, zero_pow htri]
    rw [hc, hc]
    simp [qPochInf]
    linear_combination hs
  have hq3 : ‖q ^ 3‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (by norm_num)
  have h1 := S1_eq q hq
  have h2 := S12_eq q hq hq0
  have hE1 : RNotes.PartII.Chapter01.Entry_1_7_3.eulerProductSeries (q ^ 3) q = qPochInf q (q ^ 3) :=
    RNotes.PartII.Chapter01.Entry_1_7_3.eulerProductSeries_eq_product (q ^ 3) q hq3
  linear_combination (1 + omega ^ 2) * h1 + (-omega ^ 2) * h2 + (-omega ^ 2 * qPochInf (omega * q) q) * hE1 +
    (-omega * confluentF rVal q q + qPochInf (omega * q) q *
      RNotes.PartII.Chapter01.Entry_1_7_3.eulerProductSeries (q ^ 3) (q ^ 2) * omega) * h3 +
    (qPochInf (omega * q) q * RNotes.PartII.Chapter01.Entry_1_7_3.eulerProductSeries (q ^ 3) (q ^ 2)) * hs

/-- The confluent series F_s(1) equals qPochInf(omega^2*q, q) * qPochInf(q^2, q^3).
    This is Entry 8.2.1 with omega replaced by omega^2.
    The book states on p.203 this follows by conjugation.
    Numerically verified by the user. -/
theorem confluentF_sVal_one (q : ℂ) (hq : ‖q‖ < 1) :
    confluentF sVal q 1 = qPochInf (omega ^ 2 * q) q * qPochInf (q ^ 2) (q ^ 3) := by
  -- First, check the Regular condition for Entry 8.2.1
  have h_regular : RNotes.PartI.Chapter08.Entry_8_2_1.Regular q := by
    intro n
    rw [RNotes.PartI.Chapter08.Entry_8_2_1_Proof.qPoch_eq_finiteQPoch]
    have h : ‖q ^ 3‖ < 1 := by
      rw [norm_pow]
      have h' : ‖q‖ ^ 3 < 1 := by
        have h'' : ‖q‖ < 1 := hq
        have h''' : ‖q‖ ≥ 0 := norm_nonneg _
        nlinarith [pow_two_nonneg (‖q‖ : ℝ), pow_two_nonneg (‖q‖ ^ 2 : ℝ)]
      exact h'
    exact RNotes.finiteQPoch_ne_zero_of_norm_lt_one (q ^ 3) (q ^ 3) h h n
  -- Apply entry_8_2_1_omega_sq to get the series identity
  have h_entry821_omega_sq : RNotes.PartI.Chapter08.Entry_8_2_1_Proof.entry821_lhs_omega_sq q =
      RNotes.PartI.Chapter08.Entry_8_2_1.qPochInf (omega ^ 2 * q) q *
      RNotes.PartI.Chapter08.Entry_8_2_1.qPochInf (q ^ 2) (q ^ 3) := by
    apply RNotes.PartI.Chapter08.Entry_8_2_1_Proof.entry_8_2_1_omega_sq q hq h_regular
  -- Show that the confluent series F_s(1) equals the Entry 8.2.1 series with omega^2
  have h_confluent_eq_entry821 : confluentF sVal q 1 =
      RNotes.PartI.Chapter08.Entry_8_2_1_Proof.entry821_lhs_omega_sq q := by
    -- Use tsum_congr to show termwise equality
    have h_term : ∀ n, confluentTerm sVal q 1 n =
        (-omega ^ 2) ^ n * q ^ (n * (n + 1) / 2) *
        RNotes.PartI.Chapter08.Entry_8_2_1.qPoch (omega ^ 2 * q) q n /
        RNotes.PartI.Chapter08.Entry_8_2_1.qPoch (q ^ 3) (q ^ 3) n := by
      intro n
      -- Entry_8_2_1.omega and omega are definitionally equal
      have h_omega : Entry_8_2_1.omega = omega := by rfl
      -- Use the cubic factorization
      have h_cubic : RNotes.PartI.Chapter08.Entry_8_2_1.qPoch (q ^ 3) (q ^ 3) n =
          RNotes.PartI.Chapter08.Entry_8_2_1.qPoch q q n *
          RNotes.PartI.Chapter08.Entry_8_2_1.qPoch (Entry_8_2_1.omega * q) q n *
          RNotes.PartI.Chapter08.Entry_8_2_1.qPoch (Entry_8_2_1.omega ^ 2 * q) q n := by
        rw [RNotes.PartI.Chapter08.Entry_8_2_1_Proof.finite_cubic_qPoch_factorization]
      -- Apply h_omega to h_cubic
      have h_cubic' : RNotes.PartI.Chapter08.Entry_8_2_1.qPoch (q ^ 3) (q ^ 3) n =
          RNotes.PartI.Chapter08.Entry_8_2_1.qPoch q q n *
          RNotes.PartI.Chapter08.Entry_8_2_1.qPoch (omega * q) q n *
          RNotes.PartI.Chapter08.Entry_8_2_1.qPoch (omega ^ 2 * q) q n := by
        rw [h_cubic]
        simp [h_omega]
      -- Simplify using the cubic factorization
      rw [confluentTerm, confluentCoeff, sVal, h_cubic']
      -- Use the bridge lemma to convert Entry_8_2_1.qPoch to finiteQPoch
      rw [RNotes.PartI.Chapter08.Entry_8_2_1_Proof.qPoch_eq_finiteQPoch,
          RNotes.PartI.Chapter08.Entry_8_2_1_Proof.qPoch_eq_finiteQPoch,
          RNotes.PartI.Chapter08.Entry_8_2_1_Proof.qPoch_eq_finiteQPoch]
      simp [RNotesQseries.triangular]
      -- Simplify (omega^2)^2 to omega using pow_mul
      have h_omega_sq_sq : (omega ^ 2) ^ 2 = omega := by
        rw [← pow_mul, show 2 * 2 = 4 by norm_num]
        calc
          omega ^ 4 = omega ^ 3 * omega := by ring
          _ = 1 * omega := by rw [Entry_8_2_2_Omega.omega_cubed]
          _ = omega := by ring
      -- Use simp to normalize the power
      simp only [h_omega_sq_sq, ← pow_mul]
      -- Now cancel the (omega^2*q;q)_n factor
      have h_nonzero : Upstream.finiteQPoch (omega ^ 2 * q) q n ≠ 0 := by
        have h : ‖omega ^ 2 * q‖ < 1 := by
          calc
            ‖omega ^ 2 * q‖ = ‖omega ^ 2‖ * ‖q‖ := by rw [norm_mul]
            _ = ‖omega‖ ^ 2 * ‖q‖ := by rw [norm_pow]
            _ = 1 ^ 2 * ‖q‖ := by rw [Entry_8_2_2_Omega.omega_norm_one]
            _ = 1 * ‖q‖ := by norm_num
            _ = ‖q‖ := by ring
            _ < 1 := hq
        exact RNotes.finiteQPoch_ne_zero_of_norm_lt_one (omega ^ 2 * q) q h hq n
      field_simp [h_nonzero]
      <;> ring_nf
    calc
      confluentF sVal q 1 = ∑' n, confluentTerm sVal q 1 n := rfl
      _ = ∑' n, (-omega ^ 2) ^ n * q ^ (n * (n + 1) / 2) *
          RNotes.PartI.Chapter08.Entry_8_2_1.qPoch (omega ^ 2 * q) q n /
          RNotes.PartI.Chapter08.Entry_8_2_1.qPoch (q ^ 3) (q ^ 3) n := by
        apply tsum_congr
        intro n
        exact h_term n
      _ = RNotes.PartI.Chapter08.Entry_8_2_1_Proof.entry821_lhs_omega_sq q := by rfl
  -- Combine the equalities
  rw [h_confluent_eq_entry821, h_entry821_omega_sq]
  -- Convert Entry_8_2_1.qPochInf to RNotes.qPochhammerInfinity
  simp [RNotes.PartI.Chapter08.Entry_8_2_1_Proof.qPochInf_eq_qPochhammerInfinity]
  -- RNotes.qPochhammerInfinity and Entry_8_2_2.qPochInf are definitionally equal
  rfl

/-! ## Conjugation lemmas for the omega-squared case -/

/-- Complex conjugate of omega is omega^2. -/
lemma conj_omega_822 : conj omega = omega ^ 2 := by
  have hn : ‖omega‖ = 1 := Entry_8_2_2_Omega.omega_norm_one
  have h1 : omega * conj omega = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]; simp
  have h0 : omega ≠ 0 := by unfold omega; exact Complex.exp_ne_zero _
  have h2 : omega * omega ^ 2 = 1 := by rw [← pow_succ']; exact Entry_8_2_2_Omega.omega_cubed
  exact mul_left_cancel₀ h0 (h1.trans h2.symm)

/-- Complex conjugate of rVal is sVal. -/
lemma conj_rVal_eq_sVal : conj rVal = sVal := by
  rw [rVal, sVal, map_neg, conj_omega_822]

/-- Complex conjugate of qPochInf. -/
lemma conj_qPochInf (a x : ℂ) :
    conj (qPochInf a x) = qPochInf (conj a) (conj x) := by
  unfold qPochInf
  rw [Function.LeftInverse.map_tprod (g := starRingEnd ℂ) _ Complex.continuous_conj
    Complex.continuous_conj Complex.conj_conj]
  simp only [map_sub, map_one, map_mul, map_pow]

/-- Complex conjugate of a finite q-Pochhammer symbol. -/
lemma conj_finiteQPoch (a x : ℂ) (n : ℕ) :
    conj (RNotes.Upstream.finiteQPoch a x n) =
      RNotes.Upstream.finiteQPoch (conj a) (conj x) n := by
  induction n with
  | zero => rw [RNotes.Upstream.finiteQPoch_zero, RNotes.Upstream.finiteQPoch_zero, map_one]
  | succ n ih =>
    rw [RNotes.Upstream.finiteQPoch_succ, RNotes.Upstream.finiteQPoch_succ, map_mul, ih,
      map_sub, map_one, map_mul, map_pow]

/-- Complex conjugate of confluentCoeff. -/
lemma conj_confluentCoeff (r q : ℂ) (n : ℕ) :
    conj (ConfluentBasis.confluentCoeff r q n) =
      ConfluentBasis.confluentCoeff (conj r) (conj q) n := by
  unfold ConfluentBasis.confluentCoeff
  rw [map_div₀, map_mul, map_mul, map_pow, map_pow, conj_finiteQPoch, conj_finiteQPoch,
    map_mul, map_pow]

/-- Complex conjugate of confluentF. -/
lemma conj_confluentF (r q t : ℂ) :
    conj (confluentF r q t) = confluentF (conj r) (conj q) (conj t) := by
  unfold confluentF ConfluentBasis.confluentF
  rw [Complex.conj_tsum]
  refine tsum_congr fun n => ?_
  unfold ConfluentBasis.confluentTerm
  rw [map_mul, conj_confluentCoeff, map_pow]

/-- Lemma 8.2.6 conjugated: F_s(1) + omega^2 * F_s(q) identity.
    Stated on p.207 of the printed proof.
    Numerically verified by the user.

    MASTER 2026-09-24: this reduces to `confluentF_rVal_one_plus_omega_q`
    (Lemma 8.2.6, still sorry) by complex conjugation. -/
theorem confluentF_sVal_one_plus_omega_sq_q (q : ℂ) (hq : ‖q‖ < 1) :
    confluentF sVal q 1 + omega ^ 2 * confluentF sVal q q =
        -omega * qPochInf (omega ^ 2 * q) q * qPochInf q (q ^ 3) := by
  have hq' : ‖conj q‖ < 1 := by rwa [Complex.norm_conj]
  have h := congrArg conj (confluentF_rVal_one_plus_omega_q (conj q) hq')
  simp only [map_add, map_mul, map_neg, map_pow, map_one, conj_confluentF, conj_rVal_eq_sVal,
    conj_qPochInf, conj_omega_822, Complex.conj_conj] at h
  have h4 : (omega ^ 2) ^ 2 = omega := by
    rw [← pow_mul, show 2 * 2 = 3 + 1 by rfl, pow_succ, Entry_8_2_2_Omega.omega_cubed, one_mul]
  rw [h4] at h
  exact h

/-! ## Omega and residueLimit simplifications -/

/-- Omega q 0 simplifies to the ratio of qPochInf products. -/
theorem Omega_q_zero (q : ℂ) : Omega q 0 = qPochInf (omega ^ 2 * q) q / qPochInf (omega * q) q := by
  rw [Omega]
  simp
  <;> field_simp
  <;> ring

/-- (omega^2)⁻¹ = omega since omega^3 = 1. -/
lemma omega_sq_inv : (omega ^ 2)⁻¹ = omega := by
  have h2 : omega ≠ 0 := omega_ne_zero
  have h : omega ^ 3 = 1 := Entry_8_2_2_Omega.omega_cubed
  calc
    (omega ^ 2)⁻¹ = (omega ^ 2)⁻¹ * 1 := by ring
    _ = (omega ^ 2)⁻¹ * (omega ^ 3) := by rw [h]
    _ = omega := by
      field_simp [h2, pow_ne_zero 2 h2, pow_ne_zero 3 h2]
      <;> ring_nf
      <;> simp [pow_succ, h2]
      <;> field_simp [h2]
      <;> ring

/-- residueLimit q 0 (-1) expanded. -/
theorem residueLimit_eps_minus_one_expanded (q : ℂ) :
    residueLimit q 0 (-1) =
      -omega ^ 2 * (Omega q 0 - 1) / (Omega q 0 - omega) * qPochInf (q ^ 2) (q ^ 3) / qPochInf q (q ^ 3) := by
  rw [residueLimit]
  norm_num
  -- Now we need to show (omega^2)⁻¹ = omega in the denominator
  calc
    _ = -(omega ^ 2 * (Omega q 0 - 1)) / (Omega q 0 - (omega ^ 2)⁻¹) * qPochInf (q ^ 2) (q ^ 3) / qPochInf q (q ^ 3) := by rfl
    _ = -(omega ^ 2 * (Omega q 0 - 1)) / (Omega q 0 - omega) * qPochInf (q ^ 2) (q ^ 3) / qPochInf q (q ^ 3) := by
      rw [show Omega q 0 - (omega ^ 2)⁻¹ = Omega q 0 - omega by rw [omega_sq_inv]]

/-- residueLimit q 0 0 expanded. -/
theorem residueLimit_eps_zero_expanded (q : ℂ) :
    residueLimit q 0 0 =
      -omega ^ 2 * (Omega q 0 - omega) / (Omega q 0 - omega ^ 2) * qPochInf (q ^ 2) (q ^ 3) / qPochInf q (q ^ 3) := by
  rw [residueLimit]
  -- omega^(-1) = omega^2 since omega^3 = 1
  have h_omega_inv : omega⁻¹ = omega ^ 2 := by
    have : omega * omega ^ 2 = 1 := by
      calc
        omega * omega ^ 2 = omega ^ 3 := by ring_nf
        _ = 1 := by rw [Entry_8_2_2_Omega.omega_cubed]
    rw [inv_eq_of_mul_eq_one_right this]
  -- Simplify omega^((0:ℤ)+1) = omega and omega^((0:ℤ)-1) = omega^(-1) = omega^2
  have h_num : omega ^ ((0 : ℤ) + 1) = omega := by
    rw [show ((0 : ℤ) + 1) = 1 by norm_num, zpow_ofNat]
    simp
  have h_denom : omega ^ ((0 : ℤ) - 1) = omega ^ 2 := by
    rw [show ((0 : ℤ) - 1) = -1 by norm_num, zpow_neg, zpow_ofNat]
    -- Goal: (omega^1)⁻¹ = omega^2, i.e., omega⁻¹ = omega^2
    simp [inv_one] at *
    rw [h_omega_inv]
  rw [h_num, h_denom]

/-- residueLimit q 0 1 expanded. -/
theorem residueLimit_eps_one_expanded (q : ℂ) :
    residueLimit q 0 1 =
      -omega ^ 2 * (Omega q 0 - omega ^ 2) / (Omega q 0 - 1) * qPochInf (q ^ 2) (q ^ 3) / qPochInf q (q ^ 3) := by
  rw [residueLimit]
  -- omega^((1:ℤ)+1) = omega^2 and omega^((1:ℤ)-1) = omega^0 = 1
  have h_num : omega ^ ((1 : ℤ) + 1) = omega ^ 2 := by
    rw [show ((1 : ℤ) + 1) = 2 by norm_num, zpow_ofNat]
  have h_denom : omega ^ ((1 : ℤ) - 1) = 1 := by
    rw [show ((1 : ℤ) - 1) = 0 by norm_num, zpow_zero]
  rw [h_num, h_denom]

/-! ## Solving for F_r(q) and F_s(q) -/

/-- Solve for F_r(q) from the boundary identities (A) and (B).
    From (B): F_r(1) + omega * F_r(q) = -omega^2 * qPochInf(omega*q, q) * qPochInf(q, q^3)
    From (A): F_r(1) = qPochInf(omega*q, q) * qPochInf(q^2, q^3)
    So: F_r(q) = -omega * qPochInf(omega*q, q) * qPochInf(q, q^3) - omega^2 * qPochInf(omega*q, q) * qPochInf(q^2, q^3)
    VERIFIED BY THE MASTER: linear_combination omega^2 * hB - omega^2 * hA - (confluentF rVal q q + omega * A * C) * h3 -/
theorem confluentF_rVal_q (q : ℂ) (hq : ‖q‖ < 1) :
    confluentF rVal q q =
        -omega * qPochInf (omega * q) q * qPochInf q (q ^ 3) -
        omega ^ 2 * qPochInf (omega * q) q * qPochInf (q ^ 2) (q ^ 3) := by
  set A := qPochInf (omega * q) q
  set B := qPochInf (q ^ 2) (q ^ 3)
  set C := qPochInf q (q ^ 3)
  have h3 : omega ^ 3 = 1 := Entry_8_2_2_Omega.omega_cubed
  have hA : confluentF rVal q 1 = A * B := confluentF_rVal_one q hq
  have hB : confluentF rVal q 1 + omega * confluentF rVal q q = -omega ^ 2 * A * C :=
    confluentF_rVal_one_plus_omega_q q hq
  linear_combination omega ^ 2 * hB - omega ^ 2 * hA - (confluentF rVal q q + omega * A * C) * h3

/-- Solve for F_s(q) from the boundary identities (C) and (D).
    From (D): F_s(1) + omega^2 * F_s(q) = -omega * qPochInf(omega^2*q, q) * qPochInf(q, q^3)
    From (C): F_s(1) = qPochInf(omega^2*q, q) * qPochInf(q^2, q^3)
    So: F_s(q) = -omega^2 * qPochInf(omega^2*q, q) * qPochInf(q, q^3) - omega * qPochInf(omega^2*q, q) * qPochInf(q^2, q^3)
    VERIFIED BY THE MASTER: linear_combination omega * hB - omega * hA - confluentF sVal q q * h3 -/
theorem confluentF_sVal_q (q : ℂ) (hq : ‖q‖ < 1) :
    confluentF sVal q q =
        -omega ^ 2 * qPochInf (omega ^ 2 * q) q * qPochInf q (q ^ 3) -
        omega * qPochInf (omega ^ 2 * q) q * qPochInf (q ^ 2) (q ^ 3) := by
  set A := qPochInf (omega ^ 2 * q) q
  set B := qPochInf (q ^ 2) (q ^ 3)
  set C := qPochInf q (q ^ 3)
  have h3 : omega ^ 3 = 1 := Entry_8_2_2_Omega.omega_cubed
  have hA : confluentF sVal q 1 = A * B := confluentF_sVal_one q hq
  have hB : confluentF sVal q 1 + omega ^ 2 * confluentF sVal q q = -omega * A * C :=
    confluentF_sVal_one_plus_omega_sq_q q hq
  linear_combination omega * hB - omega * hA - confluentF sVal q q * h3

/-! ## Residue-class limits for P and Q -/

/-- The ratio rVal^N / sVal^N along N = 3v tends to 1. -/
lemma rVal_sVal_ratio_3v (q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (fun v : ℕ => rVal ^ (3 * v) / sVal ^ (3 * v)) atTop (nhds 1) := by
  -- rVal^3 = -1, sVal^3 = -1, so rVal^(3v) / sVal^(3v) = (-1)^v / (-1)^v = 1
  have h : ∀ v, rVal ^ (3 * v) / sVal ^ (3 * v) = 1 := by
    intro v
    have h1 : rVal ^ (3 * v) = (rVal ^ 3) ^ v := by
      rw [← pow_mul]
    have h2 : sVal ^ (3 * v) = (sVal ^ 3) ^ v := by
      rw [← pow_mul]
    rw [h1, h2]
    have h3 : rVal ^ 3 = -1 := by
      rw [rVal, show (-omega) ^ 3 = -(omega ^ 3) by ring, Entry_8_2_2_Omega.omega_cubed]
    have h4 : sVal ^ 3 = -1 := by
      rw [sVal, show (-omega ^ 2) ^ 3 = -((omega ^ 3) ^ 2) by ring, Entry_8_2_2_Omega.omega_cubed, one_pow]
    rw [h3, h4]
    -- (-1)^v / (-1)^v = 1
    have h5 : (-1 : ℂ) ^ v ≠ 0 := by
      simp
    field_simp [h5]
  -- The sequence is constantly 1, so it tends to 1
  have h_tendsto : Tendsto (fun v : ℕ => (1 : ℂ)) atTop (nhds 1) := by
    apply tendsto_const_nhds
  -- Show the functions are equal
  have h_eq : (fun v : ℕ => rVal ^ (3 * v) / sVal ^ (3 * v)) = fun v => 1 := by
    funext v
    exact h v
  rw [h_eq]
  exact h_tendsto

/-- The ratio U_N / V_N along N = 3v tends to 1. -/
lemma UV_ratio_3v (q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (fun v : ℕ => U rVal q (3 * v) / V sVal q (3 * v)) atTop (nhds 1) := by
  -- U_N / V_N = (r^N * F_r(q^N)) / (s^N * F_s(q^N)) = (r/s)^N * F_r(q^N) / F_s(q^N)
  -- As N → ∞, F_r(q^N) → 1 and F_s(q^N) → 1
  -- So U_N / V_N ~ (r/s)^N
  -- For N = 3v, (r/s)^(3v) = (r^3/s^3)^v = (-1/-1)^v = 1
  have h1 : Tendsto (fun v : ℕ => rVal ^ (3 * v) / sVal ^ (3 * v)) atTop (nhds 1) :=
    rVal_sVal_ratio_3v q hq
  have h2 : Tendsto (fun v : ℕ => confluentF rVal q (q ^ (3 * v))) atTop (nhds 1) := by
    have h : Tendsto (fun N : ℕ => confluentF rVal q (q ^ N)) atTop (nhds 1) :=
      ConfluentBasis.confluentF_tendsto_one rVal q hq rVal_norm_one
    -- Restrict to N = 3v: prove (fun v => 3*v) tends to atTop
    have h' : Tendsto (fun v : ℕ => (3 * v : ℕ)) atTop atTop := by
      apply tendsto_atTop_atTop_of_monotone'
      · intro a b hab
        nlinarith
      · rw [not_bddAbove_iff]
        intro b
        refine' ⟨3 * (b + 1), ⟨b + 1, rfl⟩, _⟩
        omega
    exact h.comp h'
  have h3 : Tendsto (fun v : ℕ => confluentF sVal q (q ^ (3 * v))) atTop (nhds 1) := by
    have h : Tendsto (fun N : ℕ => confluentF sVal q (q ^ N)) atTop (nhds 1) :=
      ConfluentBasis.confluentF_tendsto_one sVal q hq sVal_norm_one
    -- Restrict to N = 3v
    have h' : Tendsto (fun v : ℕ => (3 * v : ℕ)) atTop atTop := by
      apply tendsto_atTop_atTop_of_monotone'
      · intro a b hab
        nlinarith
      · rw [not_bddAbove_iff]
        intro b
        refine' ⟨3 * (b + 1), ⟨b + 1, rfl⟩, _⟩
        omega
    exact h.comp h'
  -- F_s(q^(3v)) → 1, so (F_s(q^(3v)))⁻¹ → 1 by continuity of inv at 1
  have h5 : Tendsto (fun v : ℕ => (confluentF sVal q (q ^ (3 * v)))⁻¹) atTop (nhds 1) := by
    have h_inv : ContinuousAt (fun x : ℂ => x⁻¹) 1 := continuousAt_inv₀ (by norm_num)
    have h5' := h_inv.tendsto.comp h3
    convert h5' using 1 <;> (try rfl)
    <;> simp [inv_one]
    <;> funext v
    <;> simp
  -- F_r(q^(3v)) / F_s(q^(3v)) = F_r(q^(3v)) * (F_s(q^(3v)))⁻¹ → 1 * 1 = 1
  have h6 : Tendsto (fun v : ℕ => confluentF rVal q (q ^ (3 * v)) * (confluentF sVal q (q ^ (3 * v)))⁻¹) atTop (nhds 1) := by
    convert Tendsto.mul h2 h5 using 1 <;> (try rfl)
    <;> simp
  -- r^(3v) / s^(3v) → 1, so the product → 1
  have h7 : Tendsto (fun v : ℕ => rVal ^ (3 * v) / sVal ^ (3 * v) *
      (confluentF rVal q (q ^ (3 * v)) * (confluentF sVal q (q ^ (3 * v)))⁻¹)) atTop (nhds 1) := by
    convert Tendsto.mul h1 h6 using 1 <;> (try rfl)
    <;> simp
  -- Show the functions are equal pointwise
  have h_eq : (fun v : ℕ => (rVal ^ (3 * v) / sVal ^ (3 * v)) *
      (confluentF rVal q (q ^ (3 * v)) / confluentF sVal q (q ^ (3 * v)))) =
      fun v => rVal ^ (3 * v) / sVal ^ (3 * v) *
      (confluentF rVal q (q ^ (3 * v)) * (confluentF sVal q (q ^ (3 * v)))⁻¹) := by
    funext v
    simp [div_eq_mul_inv]
  -- Now show the functions are equal pointwise
  have h_eq2 : (fun v : ℕ => U rVal q (3 * v) / V sVal q (3 * v)) =
      fun v => (rVal ^ (3 * v) / sVal ^ (3 * v)) *
        (confluentF rVal q (q ^ (3 * v)) / confluentF sVal q (q ^ (3 * v))) := by
    funext v
    rw [U, V]
    field_simp [rVal_ne_zero, sVal_ne_zero]
    <;> ring_nf
  rw [h_eq2, h_eq]
  exact h7

/-- The ratio rVal^N / sVal^N along N = 3v+1 tends to omega^2. -/
lemma rVal_sVal_ratio_3v_plus_1 (q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (fun v : ℕ => rVal ^ (3 * v + 1) / sVal ^ (3 * v + 1)) atTop (nhds (omega ^ 2)) := by
  -- rVal^3 = -1, sVal^3 = -1
  -- rVal^(3v+1) / sVal^(3v+1) = rVal * (-1)^v / (sVal * (-1)^v) = rVal / sVal
  -- rVal / sVal = (-omega) / (-omega^2) = omega / omega^2 = omega^(-1) = omega^2 (since omega^3 = 1)
  have h : ∀ v, rVal ^ (3 * v + 1) / sVal ^ (3 * v + 1) = omega ^ 2 := by
    intro v
    have h1 : rVal ^ (3 * v + 1) = rVal * (rVal ^ 3) ^ v := by
      calc
        rVal ^ (3 * v + 1) = rVal ^ (1 + 3 * v) := by
          rw [show 3 * v + 1 = 1 + 3 * v by ring]
        _ = rVal ^ 1 * rVal ^ (3 * v) := by rw [pow_add]
        _ = rVal * rVal ^ (3 * v) := by simp
        _ = rVal * (rVal ^ 3) ^ v := by rw [← pow_mul]
    have h2 : sVal ^ (3 * v + 1) = sVal * (sVal ^ 3) ^ v := by
      calc
        sVal ^ (3 * v + 1) = sVal ^ (1 + 3 * v) := by
          rw [show 3 * v + 1 = 1 + 3 * v by ring]
        _ = sVal ^ 1 * sVal ^ (3 * v) := by rw [pow_add]
        _ = sVal * sVal ^ (3 * v) := by simp
        _ = sVal * (sVal ^ 3) ^ v := by rw [← pow_mul]
    rw [h1, h2]
    have h3 : rVal ^ 3 = -1 := by
      rw [rVal, show (-omega) ^ 3 = -(omega ^ 3) by ring, Entry_8_2_2_Omega.omega_cubed]
    have h4 : sVal ^ 3 = -1 := by
      rw [sVal, show (-omega ^ 2) ^ 3 = -((omega ^ 3) ^ 2) by ring, Entry_8_2_2_Omega.omega_cubed, one_pow]
    rw [h3, h4]
    -- rVal / sVal = (-omega) / (-omega^2) = omega / omega^2 = omega^2
    have h5 : (-1 : ℂ) ^ v ≠ 0 := by simp
    field_simp [h5]
    rw [rVal, sVal]
    -- (-omega) / (-omega^2) = omega / omega^2
    have h_div : (-omega) / (-omega ^ 2) = omega ^ 2 := by
      calc
        (-omega) / (-omega ^ 2) = omega / omega ^ 2 := by
          field_simp [omega_ne_zero, pow_ne_zero 2 omega_ne_zero]
          <;> ring_nf
        _ = omega * omega := by
          -- omega / omega^2 = omega * omega^(-2) = omega * omega (since omega^(-2) = omega)
          have h_inv : (omega ^ 2)⁻¹ = omega := by
            calc
              (omega ^ 2)⁻¹ = omega⁻¹ * omega⁻¹ := by field_simp [omega_ne_zero]
              _ = omega ^ 2 * omega ^ 2 := by
                -- omega^(-1) = omega^2 since omega * omega^2 = 1
                have h : omega⁻¹ = omega ^ 2 := by
                  have : omega * omega ^ 2 = 1 := by
                    calc
                      omega * omega ^ 2 = omega ^ 3 := by ring_nf
                      _ = 1 := by rw [Entry_8_2_2_Omega.omega_cubed]
                  rw [inv_eq_of_mul_eq_one_right this]
                -- omega^(-1) * omega^(-1) = omega^2 * omega^2
                have : omega⁻¹ * omega⁻¹ = omega ^ 2 * omega ^ 2 := by
                  calc
                    omega⁻¹ * omega⁻¹ = omega ^ 2 * omega⁻¹ := by rw [h]
                    _ = omega ^ 2 * omega ^ 2 := by rw [h]
                rw [this]
              _ = omega ^ 4 := by ring_nf
              _ = omega := by
                rw [show omega ^ 4 = omega ^ 3 * omega by ring]
                rw [Entry_8_2_2_Omega.omega_cubed]
                <;> ring_nf
          calc
            omega / omega ^ 2 = omega * (omega ^ 2)⁻¹ := by field_simp [pow_ne_zero 2 omega_ne_zero]
            _ = omega * omega := by rw [h_inv]
        _ = omega ^ 2 := by ring_nf
    rw [h_div]
  -- The sequence is constantly omega^2, so it tends to omega^2
  have h_tendsto : Tendsto (fun v : ℕ => omega ^ 2) atTop (nhds (omega ^ 2)) := tendsto_const_nhds
  -- Show the functions are equal
  have h_eq : (fun v : ℕ => rVal ^ (3 * v + 1) / sVal ^ (3 * v + 1)) = fun v => omega ^ 2 := by
    funext v
    exact h v
  rw [h_eq]
  exact h_tendsto

/-- The ratio rVal^N / sVal^N along N = 3v+2 tends to omega. -/
lemma rVal_sVal_ratio_3v_plus_2 (q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (fun v : ℕ => rVal ^ (3 * v + 2) / sVal ^ (3 * v + 2)) atTop (nhds omega) := by
  -- rVal^3 = -1, sVal^3 = -1
  -- rVal^(3v+2) / sVal^(3v+2) = rVal^2 * (-1)^v / (sVal^2 * (-1)^v) = rVal^2 / sVal^2
  -- rVal^2 / sVal^2 = omega^2 / omega^4 = omega^2 / omega = omega (since omega^4 = omega)
  have h : ∀ v, rVal ^ (3 * v + 2) / sVal ^ (3 * v + 2) = omega := by
    intro v
    have h1 : rVal ^ (3 * v + 2) = rVal ^ 2 * (rVal ^ 3) ^ v := by
      calc
        rVal ^ (3 * v + 2) = rVal ^ (2 + 3 * v) := by
          rw [show 3 * v + 2 = 2 + 3 * v by ring]
        _ = rVal ^ 2 * rVal ^ (3 * v) := by rw [pow_add]
        _ = rVal ^ 2 * (rVal ^ 3) ^ v := by rw [← pow_mul]
    have h2 : sVal ^ (3 * v + 2) = sVal ^ 2 * (sVal ^ 3) ^ v := by
      calc
        sVal ^ (3 * v + 2) = sVal ^ (2 + 3 * v) := by
          rw [show 3 * v + 2 = 2 + 3 * v by ring]
        _ = sVal ^ 2 * sVal ^ (3 * v) := by rw [pow_add]
        _ = sVal ^ 2 * (sVal ^ 3) ^ v := by rw [← pow_mul]
    rw [h1, h2]
    have h3 : rVal ^ 3 = -1 := by
      rw [rVal, show (-omega) ^ 3 = -(omega ^ 3) by ring, Entry_8_2_2_Omega.omega_cubed]
    have h4 : sVal ^ 3 = -1 := by
      rw [sVal, show (-omega ^ 2) ^ 3 = -((omega ^ 3) ^ 2) by ring, Entry_8_2_2_Omega.omega_cubed, one_pow]
    rw [h3, h4]
    -- rVal^2 / sVal^2 = omega^2 / omega^4 = omega^2 / omega = omega
    have h5 : (-1 : ℂ) ^ v ≠ 0 := by simp
    field_simp [h5]
    rw [rVal, sVal]
    -- Goal: (-omega)^2 / (-omega^2)^2 = omega
    -- (-omega)^2 = omega^2, (-omega^2)^2 = omega^4
    have h_omega4 : omega ^ 4 = omega := by
      calc
        omega ^ 4 = omega ^ 3 * omega := by ring
        _ = 1 * omega := by rw [Entry_8_2_2_Omega.omega_cubed]
        _ = omega := by ring
    have h_div : omega ^ 2 / omega ^ 4 = omega := by
      calc
        omega ^ 2 / omega ^ 4 = omega ^ 2 / omega := by rw [h_omega4]
        _ = omega := by
          field_simp [omega_ne_zero]
          <;> ring_nf
          <;> simp [Entry_8_2_2_Omega.omega_cubed]
    -- Simplify (-omega)^2 / (-omega^2)^2
    have h_main : (-omega) ^ 2 / (-omega ^ 2) ^ 2 = omega := by
      calc
        (-omega) ^ 2 / (-omega ^ 2) ^ 2 = omega ^ 2 / (omega ^ 2) ^ 2 := by
          simp [pow_two, neg_mul, neg_neg]
          <;> ring_nf
        _ = omega ^ 2 / omega ^ 4 := by
          have : (omega ^ 2) ^ 2 = omega ^ 4 := by ring_nf
          rw [this]
        _ = omega := by rw [h_div]
    rw [h_main]
  -- The sequence is constantly omega, so it tends to omega
  have h_tendsto : Tendsto (fun v : ℕ => omega) atTop (nhds omega) := tendsto_const_nhds
  -- Show the functions are equal
  have h_eq : (fun v : ℕ => rVal ^ (3 * v + 2) / sVal ^ (3 * v + 2)) = fun v => omega := by
    funext v
    exact h v
  rw [h_eq]
  exact h_tendsto

/-- The ratio U_N / V_N along N = 3v+1 tends to omega^2. -/
lemma UV_ratio_3v_plus_1 (q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (fun v : ℕ => U rVal q (3 * v + 1) / V sVal q (3 * v + 1)) atTop (nhds (omega ^ 2)) := by
  have h1 : Tendsto (fun v : ℕ => rVal ^ (3 * v + 1) / sVal ^ (3 * v + 1)) atTop (nhds (omega ^ 2)) :=
    rVal_sVal_ratio_3v_plus_1 q hq
  have h2 : Tendsto (fun v : ℕ => confluentF rVal q (q ^ (3 * v + 1))) atTop (nhds 1) := by
    have h : Tendsto (fun N : ℕ => confluentF rVal q (q ^ N)) atTop (nhds 1) :=
      ConfluentBasis.confluentF_tendsto_one rVal q hq rVal_norm_one
    have h' : Tendsto (fun v : ℕ => (3 * v + 1 : ℕ)) atTop atTop := by
      apply tendsto_atTop_atTop_of_monotone'
      · intro a b hab
        nlinarith
      · rw [not_bddAbove_iff]
        intro b
        refine' ⟨3 * (b + 1) + 1, ⟨b + 1, rfl⟩, _⟩
        omega
    exact h.comp h'
  have h3 : Tendsto (fun v : ℕ => confluentF sVal q (q ^ (3 * v + 1))) atTop (nhds 1) := by
    have h : Tendsto (fun N : ℕ => confluentF sVal q (q ^ N)) atTop (nhds 1) :=
      ConfluentBasis.confluentF_tendsto_one sVal q hq sVal_norm_one
    have h' : Tendsto (fun v : ℕ => (3 * v + 1 : ℕ)) atTop atTop := by
      apply tendsto_atTop_atTop_of_monotone'
      · intro a b hab
        nlinarith
      · rw [not_bddAbove_iff]
        intro b
        refine' ⟨3 * (b + 1) + 1, ⟨b + 1, rfl⟩, _⟩
        omega
    exact h.comp h'
  have h5 : Tendsto (fun v : ℕ => (confluentF sVal q (q ^ (3 * v + 1)))⁻¹) atTop (nhds 1) := by
    have h_inv : ContinuousAt (fun x : ℂ => x⁻¹) 1 := continuousAt_inv₀ (by norm_num)
    have h5' := h_inv.tendsto.comp h3
    convert h5' using 1 <;> (try rfl)
    <;> simp [inv_one]
    <;> funext v
    <;> simp
  have h6 : Tendsto (fun v : ℕ => confluentF rVal q (q ^ (3 * v + 1)) * (confluentF sVal q (q ^ (3 * v + 1)))⁻¹) atTop (nhds 1) := by
    convert Tendsto.mul h2 h5 using 1 <;> (try rfl)
    <;> simp
  have h7 : Tendsto (fun v : ℕ => rVal ^ (3 * v + 1) / sVal ^ (3 * v + 1) *
      (confluentF rVal q (q ^ (3 * v + 1)) * (confluentF sVal q (q ^ (3 * v + 1)))⁻¹)) atTop (nhds (omega ^ 2)) := by
    convert Tendsto.mul h1 h6 using 1 <;> (try rfl)
    <;> simp
  have h_eq : (fun v : ℕ => (rVal ^ (3 * v + 1) / sVal ^ (3 * v + 1)) *
      (confluentF rVal q (q ^ (3 * v + 1)) / confluentF sVal q (q ^ (3 * v + 1)))) =
      fun v => rVal ^ (3 * v + 1) / sVal ^ (3 * v + 1) *
      (confluentF rVal q (q ^ (3 * v + 1)) * (confluentF sVal q (q ^ (3 * v + 1)))⁻¹) := by
    funext v
    simp [div_eq_mul_inv]
  have h_eq2 : (fun v : ℕ => U rVal q (3 * v + 1) / V sVal q (3 * v + 1)) =
      fun v => (rVal ^ (3 * v + 1) / sVal ^ (3 * v + 1)) *
        (confluentF rVal q (q ^ (3 * v + 1)) / confluentF sVal q (q ^ (3 * v + 1))) := by
    funext v
    rw [U, V]
    field_simp [rVal_ne_zero, sVal_ne_zero]
    <;> ring_nf
  rw [h_eq2, h_eq]
  exact h7

/-- The ratio U_N / V_N along N = 3v+2 tends to omega. -/
lemma UV_ratio_3v_plus_2 (q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (fun v : ℕ => U rVal q (3 * v + 2) / V sVal q (3 * v + 2)) atTop (nhds omega) := by
  have h1 : Tendsto (fun v : ℕ => rVal ^ (3 * v + 2) / sVal ^ (3 * v + 2)) atTop (nhds omega) :=
    rVal_sVal_ratio_3v_plus_2 q hq
  have h2 : Tendsto (fun v : ℕ => confluentF rVal q (q ^ (3 * v + 2))) atTop (nhds 1) := by
    have h : Tendsto (fun N : ℕ => confluentF rVal q (q ^ N)) atTop (nhds 1) :=
      ConfluentBasis.confluentF_tendsto_one rVal q hq rVal_norm_one
    have h' : Tendsto (fun v : ℕ => (3 * v + 2 : ℕ)) atTop atTop := by
      apply tendsto_atTop_atTop_of_monotone'
      · intro a b hab
        nlinarith
      · rw [not_bddAbove_iff]
        intro b
        refine' ⟨3 * (b + 1) + 2, ⟨b + 1, rfl⟩, _⟩
        omega
    exact h.comp h'
  have h3 : Tendsto (fun v : ℕ => confluentF sVal q (q ^ (3 * v + 2))) atTop (nhds 1) := by
    have h : Tendsto (fun N : ℕ => confluentF sVal q (q ^ N)) atTop (nhds 1) :=
      ConfluentBasis.confluentF_tendsto_one sVal q hq sVal_norm_one
    have h' : Tendsto (fun v : ℕ => (3 * v + 2 : ℕ)) atTop atTop := by
      apply tendsto_atTop_atTop_of_monotone'
      · intro a b hab
        nlinarith
      · rw [not_bddAbove_iff]
        intro b
        refine' ⟨3 * (b + 1) + 2, ⟨b + 1, rfl⟩, _⟩
        omega
    exact h.comp h'
  have h5 : Tendsto (fun v : ℕ => (confluentF sVal q (q ^ (3 * v + 2)))⁻¹) atTop (nhds 1) := by
    have h_inv : ContinuousAt (fun x : ℂ => x⁻¹) 1 := continuousAt_inv₀ (by norm_num)
    have h5' := h_inv.tendsto.comp h3
    convert h5' using 1 <;> (try rfl)
    <;> simp [inv_one]
    <;> funext v
    <;> simp
  have h6 : Tendsto (fun v : ℕ => confluentF rVal q (q ^ (3 * v + 2)) * (confluentF sVal q (q ^ (3 * v + 2)))⁻¹) atTop (nhds 1) := by
    convert Tendsto.mul h2 h5 using 1 <;> (try rfl)
    <;> simp
  have h7 : Tendsto (fun v : ℕ => rVal ^ (3 * v + 2) / sVal ^ (3 * v + 2) *
      (confluentF rVal q (q ^ (3 * v + 2)) * (confluentF sVal q (q ^ (3 * v + 2)))⁻¹)) atTop (nhds omega) := by
    convert Tendsto.mul h1 h6 using 1 <;> (try rfl)
    <;> simp
  have h_eq : (fun v : ℕ => (rVal ^ (3 * v + 2) / sVal ^ (3 * v + 2)) *
      (confluentF rVal q (q ^ (3 * v + 2)) / confluentF sVal q (q ^ (3 * v + 2)))) =
      fun v => rVal ^ (3 * v + 2) / sVal ^ (3 * v + 2) *
      (confluentF rVal q (q ^ (3 * v + 2)) * (confluentF sVal q (q ^ (3 * v + 2)))⁻¹) := by
    funext v
    simp [div_eq_mul_inv]
  have h_eq2 : (fun v : ℕ => U rVal q (3 * v + 2) / V sVal q (3 * v + 2)) =
      fun v => (rVal ^ (3 * v + 2) / sVal ^ (3 * v + 2)) *
        (confluentF rVal q (q ^ (3 * v + 2)) / confluentF sVal q (q ^ (3 * v + 2))) := by
    funext v
    rw [U, V]
    field_simp [rVal_ne_zero, sVal_ne_zero]
    <;> ring_nf
  rw [h_eq2, h_eq]
  exact h7

/-! ## Generic continuant quotient limit lemma -/

/-- If `U v / V v → 1`, the continuant quotient converges.
    VERIFIED BY THE MASTER: #print axioms = [propext, Classical.choice, Quot.sound] -/
theorem continuant_quotient_limit {U V : ℕ → ℂ} {u0 u1 v0 v1 : ℂ}
    (hr : Tendsto (fun v => U v / V v) atTop (nhds 1))
    (hden : v1 - v0 + (u0 - u1) ≠ 0) :
    Tendsto (fun v => (u0 * V v - v0 * U v) / ((v1 - v0) * U v + (u0 - u1) * V v)) atTop
      (nhds ((u0 - v0) / (v1 - v0 + (u0 - u1)))) := by
  -- eventually V v ≠ 0, because U/V is eventually near 1, hence ≠ 0
  have hV : ∀ᶠ v in atTop, V v ≠ 0 := by
    filter_upwards [hr.eventually_ne one_ne_zero] with v hv hV0
    exact hv (by simp [hV0])
  -- the limit of the rewritten expression
  have hlim : Tendsto (fun v => (u0 - v0 * (U v / V v)) / ((v1 - v0) * (U v / V v) + (u0 - u1)))
      atTop (nhds ((u0 - v0 * 1) / ((v1 - v0) * 1 + (u0 - u1)))) := by
    apply Tendsto.div
    · exact tendsto_const_nhds.sub (hr.const_mul v0)
    · exact (hr.const_mul (v1 - v0)).add tendsto_const_nhds
    · simpa using hden
  simp only [mul_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [hV] with v hv
  rw [← mul_div_mul_right _ _ hv]
  congr 1 <;> field_simp

/-- If `U v / V v → λ`, the continuant quotient converges.
    VERIFIED BY THE MASTER: #print axioms = [propext, Classical.choice, Quot.sound] -/
theorem continuant_quotient_limit_gen {U V : ℕ → ℂ} {u0 u1 v0 v1 lam : ℂ}
    (hr : Tendsto (fun v => U v / V v) atTop (nhds lam)) (hlam : lam ≠ 0)
    (hden : (v1 - v0) * lam + (u0 - u1) ≠ 0) :
    Tendsto (fun v => (u0 * V v - v0 * U v) / ((v1 - v0) * U v + (u0 - u1) * V v)) atTop
      (nhds ((u0 - v0 * lam) / ((v1 - v0) * lam + (u0 - u1)))) := by
  have hV : ∀ᶠ v in atTop, V v ≠ 0 := by
    filter_upwards [hr.eventually_ne hlam] with v hv hV0
    exact hv (by simp [hV0])
  have hlim : Tendsto (fun v => (u0 - v0 * (U v / V v)) / ((v1 - v0) * (U v / V v) + (u0 - u1)))
      atTop (nhds ((u0 - v0 * lam) / ((v1 - v0) * lam + (u0 - u1)))) := by
    apply Tendsto.div
    · exact tendsto_const_nhds.sub (hr.const_mul v0)
    · exact (hr.const_mul (v1 - v0)).add tendsto_const_nhds
    · exact hden
  refine hlim.congr' ?_
  filter_upwards [hV] with v hv
  rw [← mul_div_mul_right _ _ hv]
  congr 1 <;> field_simp

/-! ## Algebraic identity for limitVal -/

/-- The algebraic identity relating limitVal to residueLimit.
    VERIFIED BY THE MASTER: #print axioms = [propext, Classical.choice, Quot.sound] -/
theorem limitVal_eq_alg (ω A A' B C U0 U1 V0 V1 : ℂ) (h3 : ω ^ 3 = 1)
    (hA : A ≠ 0) (hC : C ≠ 0) (hD : A' / A - ω ^ ((-1 : ℤ) - 1) ≠ 0)
    (hU0 : U0 = A * B) (hU1 : U1 = -ω * (-ω * A * C - ω ^ 2 * A * B))
    (hV0 : V0 = A' * B) (hV1 : V1 = -ω ^ 2 * (-ω ^ 2 * A' * C - ω * A' * B)) :
    (U0 - V0) / (V1 - V0 + (U0 - U1)) =
      -ω ^ 2 * (A' / A - ω ^ ((-1 : ℤ) + 1)) / (A' / A - ω ^ ((-1 : ℤ) - 1)) * B / C := by
  have hω : ω ≠ 0 := by rintro rfl; norm_num at h3
  have hz0 : ω ^ ((-1 : ℤ) + 1) = 1 := by norm_num
  have hz2 : ω ^ ((-1 : ℤ) - 1) = ω := by
    rw [show ((-1 : ℤ) - 1) = -2 by norm_num, zpow_neg, zpow_ofNat]
    exact inv_eq_of_mul_eq_one_right (by rw [← pow_succ]; exact h3)
  rw [hz0, hz2]
  rw [hz2] at hD
  have hD' : A' - ω * A ≠ 0 := by
    intro h; apply hD
    rw [div_sub' hA, show A' - A * ω = A' - ω * A by ring, h, zero_div]
  have hden : V1 - V0 + (U0 - U1) = ω * C * (A' - ω * A) := by
    rw [hU0, hU1, hV0, hV1]; linear_combination (A' * C * ω - A * B + A' * B) * h3
  -- common closed form T
  have hL : (U0 - V0) / (V1 - V0 + (U0 - U1)) = ω ^ 2 * (A - A') * B / ((A' - ω * A) * C) := by
    rw [hden, hU0, hV0, div_eq_div_iff (mul_ne_zero (mul_ne_zero hω hC) hD') (mul_ne_zero hD' hC)]
    linear_combination (-(A - A') * B * C * (A' - ω * A)) * h3
  have hR : -ω ^ 2 * (A' / A - 1) / (A' / A - ω) * B / C
      = ω ^ 2 * (A - A') * B / ((A' - ω * A) * C) := by
    have hD'' : A' - A * ω ≠ 0 := by rw [mul_comm]; exact hD'
    rw [div_sub_one hA, div_sub' hA]
    field_simp
    ring
  rw [hL, hR]

/-- The denominator identity: V1 - V0 + (U0 - U1) = omega * C * (A' - omega*A).
    Used to prove the denominator is nonzero. -/
theorem denom_identity (ω A A' B C U0 U1 V0 V1 : ℂ) (h3 : ω ^ 3 = 1)
    (hU0 : U0 = A * B) (hU1 : U1 = -ω * (-ω * A * C - ω ^ 2 * A * B))
    (hV0 : V0 = A' * B) (hV1 : V1 = -ω ^ 2 * (-ω ^ 2 * A' * C - ω * A' * B)) :
    V1 - V0 + (U0 - U1) = ω * C * (A' - ω * A) := by
  rw [hU0, hU1, hV0, hV1]
  linear_combination (A' * C * ω - A * B + A' * B) * h3

/-- Algebraic identity for eps=0 case: limitVal with lam=omega^2.
    (U0 - V0*omega^2) / ((V1-V0)*omega^2 + (U0-U1)) = -omega^2 * (A'/A - omega)/(A'/A - omega^2) * B/C -/
theorem limitVal_eq_alg_eps_zero (ω A A' B C U0 U1 V0 V1 : ℂ) (h3 : ω ^ 3 = 1)
    (hA : A ≠ 0) (hC : C ≠ 0) (hD : A' / A - ω ^ 2 ≠ 0)
    (hU0 : U0 = A * B) (hU1 : U1 = -ω * (-ω * A * C - ω ^ 2 * A * B))
    (hV0 : V0 = A' * B) (hV1 : V1 = -ω ^ 2 * (-ω ^ 2 * A' * C - ω * A' * B)) :
    (U0 - V0 * ω ^ 2) / ((V1 - V0) * ω ^ 2 + (U0 - U1)) =
      -ω ^ 2 * (A' / A - ω) / (A' / A - ω ^ 2) * B / C := by
  have hω : ω ≠ 0 := by rintro rfl; norm_num at h3
  -- Simplify the denominator: (V1 - V0) * omega^2 + (U0 - U1)
  have hden : (V1 - V0) * ω ^ 2 + (U0 - U1) = C * (A' - ω ^ 2 * A) := by
    -- First simplify V1 and U1
    have hV1_simp : V1 = ω * A' * C + A' * B := by
      have h_omega4 : ω ^ 4 = ω := by
        calc
          ω ^ 4 = ω ^ 3 * ω := by ring
          _ = 1 * ω := by rw [h3]
          _ = ω := by ring
      calc
        V1 = -ω ^ 2 * (-ω ^ 2 * A' * C - ω * A' * B) := by rw [hV1]
        _ = ω ^ 4 * A' * C + ω ^ 3 * A' * B := by ring_nf
        _ = ω * A' * C + 1 * A' * B := by rw [h_omega4, h3]
        _ = ω * A' * C + A' * B := by ring
    have hU1_simp : U1 = ω ^ 2 * A * C + A * B := by
      calc
        U1 = -ω * (-ω * A * C - ω ^ 2 * A * B) := by rw [hU1]
        _ = ω ^ 2 * A * C + ω ^ 3 * A * B := by ring_nf
        _ = ω ^ 2 * A * C + 1 * A * B := by rw [h3]
        _ = ω ^ 2 * A * C + A * B := by ring
    -- Now simplify the denominator
    calc
      (V1 - V0) * ω ^ 2 + (U0 - U1)
          = ((ω * A' * C + A' * B) - A' * B) * ω ^ 2 + (A * B - (ω ^ 2 * A * C + A * B)) := by
        rw [hV1_simp, hV0, hU0, hU1_simp]
      _ = (ω * A' * C) * ω ^ 2 + (A * B - ω ^ 2 * A * C - A * B) := by ring_nf
      _ = ω ^ 3 * A' * C - ω ^ 2 * A * C := by ring_nf
      _ = 1 * A' * C - ω ^ 2 * A * C := by rw [h3]
      _ = A' * C - ω ^ 2 * A * C := by ring
      _ = C * (A' - ω ^ 2 * A) := by ring
  -- Simplify the numerator: U0 - V0 * omega^2
  have hnum : U0 - V0 * ω ^ 2 = B * (A - A' * ω ^ 2) := by
    rw [hU0, hV0]
    ring_nf
  -- Now we have: B * (A - A' * omega^2) / (C * (A' - omega^2 * A))
  -- We need to show this equals: -omega^2 * (A'/A - omega) / (A'/A - omega^2) * B / C
  have hD' : A' - ω ^ 2 * A ≠ 0 := by
    intro h
    apply hD
    field_simp [hA] at h ⊢
    <;> ring_nf at h ⊢
    <;> simp_all
  have hL : (U0 - V0 * ω ^ 2) / ((V1 - V0) * ω ^ 2 + (U0 - U1))
      = B * (A - A' * ω ^ 2) / (C * (A' - ω ^ 2 * A)) := by
    rw [hnum, hden]
  have hR : -ω ^ 2 * (A' / A - ω) / (A' / A - ω ^ 2) * B / C
      = B * (A - A' * ω ^ 2) / (C * (A' - ω ^ 2 * A)) := by
    have hD'' : A' - A * ω ^ 2 ≠ 0 := by
      intro h
      apply hD'
      rw [show A' - ω ^ 2 * A = A' - A * ω ^ 2 by ring]
      exact h
    field_simp [hA, hC, hD'']
    <;> ring_nf
    <;> simp [h3]
    <;> field_simp [hA]
    <;> ring_nf
  rw [hL, hR]

/-- Algebraic identity for eps=1 case: limitVal with lam=omega.
    (U0 - V0*omega) / ((V1-V0)*omega + (U0-U1)) = -omega^2 * (A'/A - omega^2)/(A'/A - 1) * B/C -/
theorem limitVal_eq_alg_eps_one (ω A A' B C U0 U1 V0 V1 : ℂ) (h3 : ω ^ 3 = 1)
    (hA : A ≠ 0) (hC : C ≠ 0) (hD : A' / A - 1 ≠ 0)
    (hU0 : U0 = A * B) (hU1 : U1 = -ω * (-ω * A * C - ω ^ 2 * A * B))
    (hV0 : V0 = A' * B) (hV1 : V1 = -ω ^ 2 * (-ω ^ 2 * A' * C - ω * A' * B)) :
    (U0 - V0 * ω) / ((V1 - V0) * ω + (U0 - U1)) =
      -ω ^ 2 * (A' / A - ω ^ 2) / (A' / A - 1) * B / C := by
  have hω : ω ≠ 0 := by rintro rfl; norm_num at h3
  -- Simplify the denominator: (V1 - V0) * omega + (U0 - U1)
  have hden : (V1 - V0) * ω + (U0 - U1) = ω ^ 2 * C * (A' - A) := by
    -- First simplify V1 and U1
    have hV1_simp : V1 = ω * A' * C + A' * B := by
      have h_omega4 : ω ^ 4 = ω := by
        calc
          ω ^ 4 = ω ^ 3 * ω := by ring
          _ = 1 * ω := by rw [h3]
          _ = ω := by ring
      calc
        V1 = -ω ^ 2 * (-ω ^ 2 * A' * C - ω * A' * B) := by rw [hV1]
        _ = ω ^ 4 * A' * C + ω ^ 3 * A' * B := by ring_nf
        _ = ω * A' * C + 1 * A' * B := by rw [h_omega4, h3]
        _ = ω * A' * C + A' * B := by ring
    have hU1_simp : U1 = ω ^ 2 * A * C + A * B := by
      calc
        U1 = -ω * (-ω * A * C - ω ^ 2 * A * B) := by rw [hU1]
        _ = ω ^ 2 * A * C + ω ^ 3 * A * B := by ring_nf
        _ = ω ^ 2 * A * C + 1 * A * B := by rw [h3]
        _ = ω ^ 2 * A * C + A * B := by ring
    -- Now simplify the denominator
    calc
      (V1 - V0) * ω + (U0 - U1)
          = ((ω * A' * C + A' * B) - A' * B) * ω + (A * B - (ω ^ 2 * A * C + A * B)) := by
        rw [hV1_simp, hV0, hU0, hU1_simp]
      _ = (ω * A' * C) * ω + (A * B - ω ^ 2 * A * C - A * B) := by ring_nf
      _ = ω ^ 2 * A' * C - ω ^ 2 * A * C := by ring_nf
      _ = ω ^ 2 * (A' * C - A * C) := by ring
      _ = ω ^ 2 * C * (A' - A) := by ring
  -- Simplify the numerator: U0 - V0 * omega
  have hnum : U0 - V0 * ω = B * (A - A' * ω) := by
    rw [hU0, hV0]
    ring_nf
  -- Now we have: B * (A - A' * omega) / (omega^2 * C * (A' - A))
  -- We need to show this equals: -omega^2 * (A'/A - omega^2) / (A'/A - 1) * B / C
  have hD' : A' - A ≠ 0 := by
    intro h
    apply hD
    rw [div_sub_one hA]
    rw [h]
    simp
  have hL : (U0 - V0 * ω) / ((V1 - V0) * ω + (U0 - U1))
      = B * (A - A' * ω) / (ω ^ 2 * C * (A' - A)) := by
    rw [hnum, hden]
  have hR : -ω ^ 2 * (A' / A - ω ^ 2) / (A' / A - 1) * B / C
      = B * (A - A' * ω) / (ω ^ 2 * C * (A' - A)) := by
    have hD'' : A' - A ≠ 0 := hD'
    calc
      -ω ^ 2 * (A' / A - ω ^ 2) / (A' / A - 1) * B / C
          = -ω ^ 2 * ((A' - A * ω ^ 2) / A) / ((A' - A) / A) * B / C := by
        field_simp [hA, hD'']
        <;> ring_nf
      _ = -ω ^ 2 * (A' - A * ω ^ 2) / (A' - A) * B / C := by
        field_simp [hA, hD'']
        <;> ring_nf
      _ = -ω ^ 2 * (A' - ω ^ 2 * A) / (A' - A) * B / C := by ring_nf
      _ = B * (-ω ^ 2 * (A' - ω ^ 2 * A)) / (C * (A' - A)) := by
        field_simp [hC, hD'']
        <;> ring_nf
      _ = B * (-ω ^ 2 * A' + ω ^ 4 * A) / (C * (A' - A)) := by ring_nf
      _ = B * (-ω ^ 2 * A' + ω * A) / (C * (A' - A)) := by
        have : ω ^ 4 = ω := by
          calc
            ω ^ 4 = ω ^ 3 * ω := by ring
            _ = 1 * ω := by rw [h3]
            _ = ω := by ring
        rw [this]
        <;> ring_nf
      _ = B * (A * ω - ω ^ 2 * A') / (C * (A' - A)) := by ring_nf
      _ = B * ω * (A - ω * A') / (C * (A' - A)) := by ring_nf
      _ = B * (A - ω * A') / (ω ^ (-1 : ℤ) * C * (A' - A)) := by
        field_simp [hω]
        <;> ring_nf
      _ = B * (A - A' * ω) / (ω ^ 2 * C * (A' - A)) := by
        -- ω^(-1) = ω^2 since ω^3 = 1
        have : ω⁻¹ = ω ^ 2 := by
          have : ω * ω ^ 2 = 1 := by
            calc
              ω * ω ^ 2 = ω ^ 3 := by ring_nf
              _ = 1 := by rw [h3]
          rw [inv_eq_of_mul_eq_one_right this]
        rw [show ω ^ (-1 : ℤ) = ω⁻¹ by simp, this]
        <;> ring_nf
  rw [hL, hR]

/-- The limit of P_N / Q_N along N = 3v (epsilon = -1 mod 3).
    Hypotheses: qPochInf(omega*q, q) ≠ 0, qPochInf(q, q^3) ≠ 0,
    and Omega q 0 - omega^(-2) ≠ 0 (denominator in residueLimit is nonzero). -/
theorem P_Q_limit_eps_minus_one (q : ℂ) (hq : ‖q‖ < 1)
    (h1 : qPochInf (omega * q) q ≠ 0)
    (h2 : qPochInf q (q ^ 3) ≠ 0)
    (h3 : Omega q 0 - omega ^ ((-1 : ℤ) - 1) ≠ 0) :
    Tendsto (fun v : ℕ => P q (3 * v) / Q q (3 * v)) atTop
        (nhds (residueLimit q 0 (-1))) := by
  -- Use P_basis and Q_basis to express P_N/Q_N in terms of U and V
  have h_PQ : ∀ v, P q (3 * v) / Q q (3 * v) =
      (U rVal q 0 * V sVal q (3 * v) - V sVal q 0 * U rVal q (3 * v)) /
      ((V sVal q 1 - V sVal q 0) * U rVal q (3 * v) + (U rVal q 0 - U rVal q 1) * V sVal q (3 * v)) := by
    intro v
    rw [P_basis q hq (3 * v), Q_basis q hq (3 * v)]
    rw [div_div]
    have h : sVal - rVal ≠ 0 := sub_ne_zero.mpr (Ne.symm rVal_ne_sVal)
    field_simp [h]

  -- U_N / V_N → 1 along N = 3v
  have h_ratio : Tendsto (fun v : ℕ => U rVal q (3 * v) / V sVal q (3 * v)) atTop (nhds 1) :=
    UV_ratio_3v q hq

  -- Express U_0, U_1, V_0, V_1 in terms of confluentF
  have h_U0 : U rVal q 0 = confluentF rVal q 1 := by
    rw [U]
    simp [pow_zero, mul_one]
  have h_U1 : U rVal q 1 = rVal * confluentF rVal q q := by
    rw [U]
    simp [pow_one]
  have h_V0 : V sVal q 0 = confluentF sVal q 1 := by
    rw [V]
    simp [pow_zero, mul_one]
  have h_V1 : V sVal q 1 = sVal * confluentF sVal q q := by
    rw [V]
    simp [pow_one]

  -- The denominator limit is nonzero (required by continuant_quotient_limit)
  have h_den_ne_zero : (V sVal q 1 - V sVal q 0) + (U rVal q 0 - U rVal q 1) ≠ 0 := by
    set A := qPochInf (omega * q) q
    set B := qPochInf (q ^ 2) (q ^ 3)
    set C := qPochInf q (q ^ 3)
    set A' := qPochInf (omega ^ 2 * q) q
    -- Use the boundary identities
    have hU0 : U rVal q 0 = A * B := by
      simp only [U, A, B, pow_zero]
      rw [confluentF_rVal_one q hq]
      ring
    have hV0 : V sVal q 0 = A' * B := by
      simp only [V, A', B, pow_zero]
      rw [confluentF_sVal_one q hq]
      ring
    have hU1 : U rVal q 1 = rVal * (-omega * A * C - omega ^ 2 * A * B) := by
      simp only [U, A, B, C, pow_one]
      rw [confluentF_rVal_q q hq]
    have hV1 : V sVal q 1 = sVal * (-omega ^ 2 * A' * C - omega * A' * B) := by
      simp only [V, A', B, C, pow_one]
      rw [confluentF_sVal_q q hq]
    -- Apply the denominator identity
    have h_den_id : V sVal q 1 - V sVal q 0 + (U rVal q 0 - U rVal q 1) = omega * C * (A' - omega * A) := by
      apply denom_identity omega A A' B C (U rVal q 0) (U rVal q 1) (V sVal q 0) (V sVal q 1)
      · exact Entry_8_2_2_Omega.omega_cubed
      · exact hU0
      · simp only [rVal] at hU1 ⊢
        exact hU1
      · exact hV0
      · simp only [sVal] at hV1 ⊢
        exact hV1
    rw [h_den_id]
    -- omega * C * (A' - omega * A) ≠ 0 since omega ≠ 0, C ≠ 0, and A' - omega * A ≠ 0
    have h_omega_ne_zero : omega ≠ 0 := omega_ne_zero
    have h_C_ne_zero : C ≠ 0 := h2
    have h_A'_omegaA_ne_zero : A' - omega * A ≠ 0 := by
      -- This comes from h3: Omega q 0 - omega ^ ((-1:Int) - 1) ≠ 0
      -- Omega q 0 = A'/A, and omega^((-1:Int)-1) = omega
      -- So A'/A - omega ≠ 0, which means A' - omega * A ≠ 0
      have h_Omega : Omega q 0 = A' / A := by
        rw [Omega_q_zero]
        <;> simp [A, A']
      have h_omega_pow : omega ^ ((-1 : ℤ) - 1) = omega := by
        rw [show ((-1 : ℤ) - 1) = -2 by norm_num, zpow_neg, zpow_ofNat]
        exact inv_eq_of_mul_eq_one_right (by rw [← pow_succ]; exact Entry_8_2_2_Omega.omega_cubed)
      intro h
      apply h3
      rw [h_Omega, h_omega_pow]
      field_simp [h1] at h ⊢
      <;> simp_all
      <;> ring_nf
    exact mul_ne_zero (mul_ne_zero h_omega_ne_zero h_C_ne_zero) h_A'_omegaA_ne_zero

  -- Apply the generic continuant_quotient_limit lemma
  set limitVal : ℂ := (U rVal q 0 - V sVal q 0) / (V sVal q 1 - V sVal q 0 + (U rVal q 0 - U rVal q 1))
  have h_limit : Tendsto (fun v : ℕ => P q (3 * v) / Q q (3 * v)) atTop (𝓝 limitVal) :=
    (continuant_quotient_limit h_ratio h_den_ne_zero).congr'
      (Filter.Eventually.of_forall fun v => (h_PQ v).symm)

  -- Now show that the limit equals residueLimit q 0 (-1)
  -- This requires the boundary identities which express U_0, U_1, V_0, V_1 in terms of qPochInf
  have h_limit_eq_residueLimit : limitVal = residueLimit q 0 (-1) := by
    -- Expand U0, U1, V0, V1 using the boundary identities
    -- U0 = F_r(1) = qPochInf(omega*q, q) * qPochInf(q^2, q^3)
    -- U1 = rVal * F_r(q) = -omega * F_r(q)
    -- V0 = F_s(1) = qPochInf(omega^2*q, q) * qPochInf(q^2, q^3)
    -- V1 = sVal * F_s(q) = -omega^2 * F_s(q)
    set A := qPochInf (omega * q) q
    set B := qPochInf (q ^ 2) (q ^ 3)
    set C := qPochInf q (q ^ 3)
    set A' := qPochInf (omega ^ 2 * q) q
    -- Use the boundary identities
    have hU0 : U rVal q 0 = A * B := by
      simp only [U, A, B, pow_zero]
      rw [confluentF_rVal_one q hq]
      ring
    have hV0 : V sVal q 0 = A' * B := by
      simp only [V, A', B, pow_zero]
      rw [confluentF_sVal_one q hq]
      ring
    have hU1 : U rVal q 1 = rVal * (-omega * A * C - omega ^ 2 * A * B) := by
      simp only [U, A, B, C, pow_one]
      rw [confluentF_rVal_q q hq]
    have hV1 : V sVal q 1 = sVal * (-omega ^ 2 * A' * C - omega * A' * B) := by
      simp only [V, A', B, C, pow_one]
      rw [confluentF_sVal_q q hq]
    -- Show Omega q 0 = A'/A
    have h_Omega : Omega q 0 = A' / A := by
      rw [Omega_q_zero]
      <;> simp [A, A']
    -- Apply the master-verified algebraic lemma
    have h_alg : limitVal = -omega ^ 2 * (A' / A - omega ^ ((-1 : ℤ) + 1)) / (A' / A - omega ^ ((-1 : ℤ) - 1)) * B / C := by
      apply limitVal_eq_alg omega A A' B C (U rVal q 0) (U rVal q 1) (V sVal q 0) (V sVal q 1)
      · exact Entry_8_2_2_Omega.omega_cubed
      · exact h1
      · exact h2
      · rw [h_Omega] at h3
        exact h3
      · exact hU0
      · simp only [rVal] at hU1 ⊢
        exact hU1
      · exact hV0
      · simp only [sVal] at hV1 ⊢
        exact hV1
    -- Show that the right-hand side equals residueLimit q 0 (-1)
    have h_rhs : -omega ^ 2 * (A' / A - omega ^ ((-1 : ℤ) + 1)) / (A' / A - omega ^ ((-1 : ℤ) - 1)) * B / C = residueLimit q 0 (-1) := by
      rw [residueLimit_eps_minus_one_expanded q, h_Omega]
      have h1 : omega ^ ((-1 : ℤ) + 1) = 1 := by norm_num
      have h2 : omega ^ ((-1 : ℤ) - 1) = omega := by
        rw [show ((-1 : ℤ) - 1) = -2 by norm_num, zpow_neg, zpow_ofNat]
        exact inv_eq_of_mul_eq_one_right (by rw [← pow_succ]; exact Entry_8_2_2_Omega.omega_cubed)
      rw [h1, h2]
      <;> simp [A, B, C, omega_sq_inv]
      <;> ring_nf
    rw [h_alg, h_rhs]
  rw [h_limit_eq_residueLimit] at h_limit
  exact h_limit

/-- The limit of P_N / Q_N along N = 3v + 1 (epsilon = 0 mod 3).
    Hypotheses: qPochInf(omega*q, q) ≠ 0, qPochInf(q, q^3) ≠ 0,
    and Omega q 0 - omega^(-1) ≠ 0 (denominator in residueLimit is nonzero). -/
theorem P_Q_limit_eps_zero (q : ℂ) (hq : ‖q‖ < 1)
    (h1 : qPochInf (omega * q) q ≠ 0)
    (h2 : qPochInf q (q ^ 3) ≠ 0)
    (h3 : Omega q 0 - omega ^ ((0 : ℤ) - 1) ≠ 0) :
    Tendsto (fun v : ℕ => P q (3 * v + 1) / Q q (3 * v + 1)) atTop
        (nhds (residueLimit q 0 0)) := by
  -- Use P_basis and Q_basis to express P_N/Q_N in terms of U and V
  have h_PQ : ∀ v, P q (3 * v + 1) / Q q (3 * v + 1) =
      (U rVal q 0 * V sVal q (3 * v + 1) - V sVal q 0 * U rVal q (3 * v + 1)) /
      ((V sVal q 1 - V sVal q 0) * U rVal q (3 * v + 1) + (U rVal q 0 - U rVal q 1) * V sVal q (3 * v + 1)) := by
    intro v
    rw [P_basis q hq (3 * v + 1), Q_basis q hq (3 * v + 1)]
    rw [div_div]
    have h : sVal - rVal ≠ 0 := sub_ne_zero.mpr (Ne.symm rVal_ne_sVal)
    field_simp [h]
  -- Define the q-Pochhammer symbols
  set A := qPochInf (omega * q) q
  set B := qPochInf (q ^ 2) (q ^ 3)
  set C := qPochInf q (q ^ 3)
  set A' := qPochInf (omega ^ 2 * q) q
  -- U0 = F_r(1) = A * B
  have hU0 : U rVal q 0 = A * B := by
    simp only [U, A, B, pow_zero]
    rw [confluentF_rVal_one q hq]
    ring
  -- V0 = F_s(1) = A' * B
  have hV0 : V sVal q 0 = A' * B := by
    simp only [V, A', B, pow_zero]
    rw [confluentF_sVal_one q hq]
    ring
  -- U1 = rVal * F_r(q) = -omega * F_r(q)
  have hU1 : U rVal q 1 = rVal * (-omega * A * C - omega ^ 2 * A * B) := by
    simp only [U, A, B, C, pow_one]
    rw [confluentF_rVal_q q hq]
  -- V1 = sVal * F_s(q) = -omega^2 * F_s(q)
  have hV1 : V sVal q 1 = sVal * (-omega ^ 2 * A' * C - omega * A' * B) := by
    simp only [V, A', B, C, pow_one]
    rw [confluentF_sVal_q q hq]
  -- Show Omega q 0 = A'/A
  have h_Omega : Omega q 0 = A' / A := by
    rw [Omega_q_zero]
    <;> simp [A, A']
  -- The ratio U/V along 3v+1 tends to omega^2
  have h_ratio : Tendsto (fun v => U rVal q (3 * v + 1) / V sVal q (3 * v + 1)) atTop (nhds (omega ^ 2)) :=
    UV_ratio_3v_plus_1 q hq
  -- The denominator is nonzero: (V1 - V0) * lam + (U0 - U1) ≠ 0 where lam = omega^2
  have h_den_ne_zero : (V sVal q 1 - V sVal q 0) * (omega ^ 2) + (U rVal q 0 - U rVal q 1) ≠ 0 := by
    -- First, simplify h3: Omega q 0 - omega^((0:ℤ)-1) ≠ 0 becomes Omega q 0 - omega^2 ≠ 0
    have h3' : Omega q 0 - omega ^ 2 ≠ 0 := by
      have h_omega_inv : omega ^ ((0 : ℤ) - 1) = omega ^ 2 := by
        rw [show ((0 : ℤ) - 1) = -1 by norm_num, zpow_neg, zpow_ofNat]
        -- omega^(-1) = omega^2 since omega^3 = 1
        have h_inv : omega⁻¹ = omega ^ 2 := by
          have : omega * omega ^ 2 = 1 := by
            calc
              omega * omega ^ 2 = omega ^ 3 := by ring_nf
              _ = 1 := by rw [Entry_8_2_2_Omega.omega_cubed]
          rw [inv_eq_of_mul_eq_one_right this]
        -- Goal: (omega^1)⁻¹ = omega^2, i.e., omega⁻¹ = omega^2
        simp [inv_one]
        rw [h_inv]
      rw [h_omega_inv] at h3
      exact h3
    -- Simplify the expression using the boundary identities
    -- V1 = sVal * (-omega^2 * A' * C - omega * A' * B) = -omega^2 * (-omega^2 * A' * C - omega * A' * B)
    --     = omega^4 * A' * C + omega^3 * A' * B = omega * A' * C + A' * B
    -- V0 = A' * B
    -- U0 = A * B
    -- U1 = rVal * (-omega * A * C - omega^2 * A * B) = -omega * (-omega * A * C - omega^2 * A * B)
    --     = omega^2 * A * C + omega^3 * A * B = omega^2 * A * C + A * B
    -- So: (V1 - V0) * omega^2 + (U0 - U1)
    --   = (omega * A' * C + A' * B - A' * B) * omega^2 + (A * B - (omega^2 * A * C + A * B))
    --   = omega * A' * C * omega^2 + A * B - omega^2 * A * C - A * B
    --   = omega^3 * A' * C - omega^2 * A * C
    --   = A' * C - omega^2 * A * C
    --   = C * (A' - omega^2 * A)
    have h_denom_simplified : (V sVal q 1 - V sVal q 0) * (omega ^ 2) + (U rVal q 0 - U rVal q 1)
        = C * (A' - omega ^ 2 * A) := by
      -- First, simplify V1 and U1
      -- V1 = sVal * (-omega^2 * A' * C - omega * A' * B)
      --    = -omega^2 * (-omega^2 * A' * C - omega * A' * B)
      --    = omega^4 * A' * C + omega^3 * A' * B
      have hV1_simp : V sVal q 1 = omega * A' * C + A' * B := by
        have h_omega3 : omega ^ 3 = 1 := Entry_8_2_2_Omega.omega_cubed
        have h_omega4 : omega ^ 4 = omega := by
          calc
            omega ^ 4 = omega ^ 3 * omega := by ring
            _ = 1 * omega := by rw [h_omega3]
            _ = omega := by ring
        calc
          V sVal q 1 = sVal * (-omega ^ 2 * A' * C - omega * A' * B) := by rw [hV1]
          _ = -omega ^ 2 * (-omega ^ 2 * A' * C - omega * A' * B) := by rw [sVal]
          _ = omega ^ 4 * A' * C + omega ^ 3 * A' * B := by ring_nf
          _ = omega * A' * C + 1 * A' * B := by rw [h_omega4, h_omega3]
          _ = omega * A' * C + A' * B := by ring
      -- U1 = rVal * (-omega * A * C - omega^2 * A * B)
      --    = -omega * (-omega * A * C - omega^2 * A * B)
      --    = omega^2 * A * C + omega^3 * A * B
      have hU1_simp : U rVal q 1 = omega ^ 2 * A * C + A * B := by
        have h_omega3 : omega ^ 3 = 1 := Entry_8_2_2_Omega.omega_cubed
        calc
          U rVal q 1 = rVal * (-omega * A * C - omega ^ 2 * A * B) := by rw [hU1]
          _ = -omega * (-omega * A * C - omega ^ 2 * A * B) := by rw [rVal]
          _ = omega ^ 2 * A * C + omega ^ 3 * A * B := by ring_nf
          _ = omega ^ 2 * A * C + 1 * A * B := by rw [h_omega3]
          _ = omega ^ 2 * A * C + A * B := by ring
      -- Now simplify the denominator
      calc
        (V sVal q 1 - V sVal q 0) * (omega ^ 2) + (U rVal q 0 - U rVal q 1)
            = ((omega * A' * C + A' * B) - A' * B) * (omega ^ 2) + (A * B - (omega ^ 2 * A * C + A * B)) := by
          rw [hV1_simp, hV0, hU0, hU1_simp]
        _ = (omega * A' * C) * (omega ^ 2) + (A * B - omega ^ 2 * A * C - A * B) := by ring_nf
        _ = omega ^ 3 * A' * C - omega ^ 2 * A * C := by ring_nf
        _ = 1 * A' * C - omega ^ 2 * A * C := by
          rw [show omega ^ 3 = 1 by exact Entry_8_2_2_Omega.omega_cubed]
        _ = A' * C - omega ^ 2 * A * C := by ring
        _ = C * (A' - omega ^ 2 * A) := by ring
    rw [h_denom_simplified]
    -- Now we need to show C * (A' - omega^2 * A) ≠ 0
    -- This is true since C ≠ 0 and A' - omega^2 * A ≠ 0
    intro h
    -- If C * (A' - omega^2 * A) = 0, then A' - omega^2 * A = 0 (since C ≠ 0)
    have h' : A' - omega ^ 2 * A = 0 := by
      apply mul_left_cancel₀ h2
      rw [h]
      <;> simp
    -- But h3' says A'/A - omega^2 ≠ 0, which means A' - omega^2 * A ≠ 0
    have h_Omega'' : A' / A - omega ^ 2 ≠ 0 := by
      intro h_eq
      apply h3'
      rw [h_Omega]
      rw [h_eq]
    have h'' : A' - omega ^ 2 * A ≠ 0 := by
      intro h_eq
      apply h_Omega''
      field_simp [h1] at h_eq ⊢
      <;> ring_nf at h_eq ⊢
      <;> simp_all
    exact h'' h'
  -- Apply the generalized continuant_quotient_limit lemma
  -- The limit is (U0 - V0 * lam) / ((V1 - V0) * lam + (U0 - U1)) where lam = omega^2
  set limitVal : ℂ := (U rVal q 0 - V sVal q 0 * (omega ^ 2)) /
    ((V sVal q 1 - V sVal q 0) * (omega ^ 2) + (U rVal q 0 - U rVal q 1))
  -- Define U and V as functions of v (for the 3v+1 case)
  set U_seq : ℕ → ℂ := fun v => U rVal q (3 * v + 1)
  set V_seq : ℕ → ℂ := fun v => V sVal q (3 * v + 1)
  have h_ratio_seq : Tendsto (fun v => U_seq v / V_seq v) atTop (nhds (omega ^ 2)) := by
    simp only [U_seq, V_seq]
    exact h_ratio
  have h_main : Tendsto (fun v => (U rVal q 0 * V_seq v - V sVal q 0 * U_seq v) /
      ((V sVal q 1 - V sVal q 0) * U_seq v + (U rVal q 0 - U rVal q 1) * V_seq v))
      atTop (𝓝 limitVal) := by
    apply continuant_quotient_limit_gen
    · exact h_ratio_seq
    · -- omega^2 ≠ 0
      have : omega ≠ 0 := omega_ne_zero
      exact pow_ne_zero 2 this
    · exact h_den_ne_zero
  have h_limit : Tendsto (fun v : ℕ => P q (3 * v + 1) / Q q (3 * v + 1)) atTop (𝓝 limitVal) := by
    have h_main' : Tendsto (fun v => (U rVal q 0 * V sVal q (3 * v + 1) - V sVal q 0 * U rVal q (3 * v + 1)) /
        ((V sVal q 1 - V sVal q 0) * U rVal q (3 * v + 1) + (U rVal q 0 - U rVal q 1) * V sVal q (3 * v + 1)))
        atTop (𝓝 limitVal) := by
      convert h_main using 1 <;> (try rfl)
      <;> simp [U_seq, V_seq]
    exact h_main'.congr' (Filter.Eventually.of_forall fun v => (h_PQ v).symm)
  -- Now show that the limit equals residueLimit q 0 0
  -- This requires an algebraic identity similar to limitVal_eq_alg
  -- For eps = 0, the formula is:
  -- limitVal = (U0 - V0 * omega^2) / ((V1 - V0) * omega^2 + (U0 - U1))
  -- We need to show this equals residueLimit q 0 0
  have h_limit_eq_residueLimit : limitVal = residueLimit q 0 0 := by
    -- Apply the algebraic lemma for eps=0
    have h_alg : limitVal = -omega ^ 2 * (A' / A - omega) / (A' / A - omega ^ 2) * B / C := by
      apply limitVal_eq_alg_eps_zero omega A A' B C (U rVal q 0) (U rVal q 1) (V sVal q 0) (V sVal q 1)
      · exact Entry_8_2_2_Omega.omega_cubed
      · exact h1
      · exact h2
      · -- Show A'/A - omega^2 ≠ 0 using h3
        have h3' : Omega q 0 - omega ^ 2 ≠ 0 := by
          have : omega ^ ((0 : ℤ) - 1) = omega ^ 2 := by
            rw [show ((0 : ℤ) - 1) = -1 by norm_num, zpow_neg, zpow_ofNat]
            have h_inv : omega⁻¹ = omega ^ 2 := by
              have : omega * omega ^ 2 = 1 := by
                calc
                  omega * omega ^ 2 = omega ^ 3 := by ring_nf
                  _ = 1 := by rw [Entry_8_2_2_Omega.omega_cubed]
              rw [inv_eq_of_mul_eq_one_right this]
            simp [inv_one]
            rw [h_inv]
          rw [this] at h3
          exact h3
        rw [h_Omega] at h3'
        exact h3'
      · exact hU0
      · simp only [rVal] at hU1 ⊢
        exact hU1
      · exact hV0
      · simp only [sVal] at hV1 ⊢
        exact hV1
    -- Show that the right-hand side equals residueLimit q 0 0
    have h_rhs : -omega ^ 2 * (A' / A - omega) / (A' / A - omega ^ 2) * B / C = residueLimit q 0 0 := by
      rw [residueLimit_eps_zero_expanded q, h_Omega]
    rw [h_alg, h_rhs]
  rw [h_limit_eq_residueLimit] at h_limit
  exact h_limit

/-- The limit of P_N / Q_N along N = 3v + 2 (epsilon = 1 mod 3).
    Hypotheses: qPochInf(omega*q, q) ≠ 0, qPochInf(q, q^3) ≠ 0,
    and Omega q 0 - omega^0 ≠ 0 (denominator in residueLimit is nonzero).
    Note: at q = 0, Omega = 1 and omega^0 = 1, so this hypothesis fails. -/
theorem P_Q_limit_eps_one (q : ℂ) (hq : ‖q‖ < 1)
    (h1 : qPochInf (omega * q) q ≠ 0)
    (h2 : qPochInf q (q ^ 3) ≠ 0)
    (h3 : Omega q 0 - omega ^ ((1 : ℤ) - 1) ≠ 0) :
    Tendsto (fun v : ℕ => P q (3 * v + 2) / Q q (3 * v + 2)) atTop
        (nhds (residueLimit q 0 1)) := by
  -- Use P_basis and Q_basis to express P_N/Q_N in terms of U and V
  have h_PQ : ∀ v, P q (3 * v + 2) / Q q (3 * v + 2) =
      (U rVal q 0 * V sVal q (3 * v + 2) - V sVal q 0 * U rVal q (3 * v + 2)) /
      ((V sVal q 1 - V sVal q 0) * U rVal q (3 * v + 2) + (U rVal q 0 - U rVal q 1) * V sVal q (3 * v + 2)) := by
    intro v
    rw [P_basis q hq (3 * v + 2), Q_basis q hq (3 * v + 2)]
    rw [div_div]
    have h : sVal - rVal ≠ 0 := sub_ne_zero.mpr (Ne.symm rVal_ne_sVal)
    field_simp [h]
  -- Define the q-Pochhammer symbols
  set A := qPochInf (omega * q) q
  set B := qPochInf (q ^ 2) (q ^ 3)
  set C := qPochInf q (q ^ 3)
  set A' := qPochInf (omega ^ 2 * q) q
  -- U0 = F_r(1) = A * B
  have hU0 : U rVal q 0 = A * B := by
    simp only [U, A, B, pow_zero]
    rw [confluentF_rVal_one q hq]
    ring
  -- V0 = F_s(1) = A' * B
  have hV0 : V sVal q 0 = A' * B := by
    simp only [V, A', B, pow_zero]
    rw [confluentF_sVal_one q hq]
    ring
  -- U1 = rVal * F_r(q) = -omega * F_r(q)
  have hU1 : U rVal q 1 = rVal * (-omega * A * C - omega ^ 2 * A * B) := by
    simp only [U, A, B, C, pow_one]
    rw [confluentF_rVal_q q hq]
  -- V1 = sVal * F_s(q) = -omega^2 * F_s(q)
  have hV1 : V sVal q 1 = sVal * (-omega ^ 2 * A' * C - omega * A' * B) := by
    simp only [V, A', B, C, pow_one]
    rw [confluentF_sVal_q q hq]
  -- Show Omega q 0 = A'/A
  have h_Omega : Omega q 0 = A' / A := by
    rw [Omega_q_zero]
    <;> simp [A, A']
  -- The ratio U/V along 3v+2 tends to omega
  have h_ratio : Tendsto (fun v => U rVal q (3 * v + 2) / V sVal q (3 * v + 2)) atTop (nhds omega) :=
    UV_ratio_3v_plus_2 q hq
  -- The denominator is nonzero: (V1 - V0) * lam + (U0 - U1) ≠ 0 where lam = omega
  have h_den_ne_zero : (V sVal q 1 - V sVal q 0) * omega + (U rVal q 0 - U rVal q 1) ≠ 0 := by
    -- Simplify the expression using the boundary identities
    -- V1 = omega * A' * C + A' * B
    -- V0 = A' * B
    -- U0 = A * B
    -- U1 = omega^2 * A * C + A * B
    -- So: (V1 - V0) * omega + (U0 - U1)
    --   = (omega * A' * C) * omega + (A * B - omega^2 * A * C - A * B)
    --   = omega^2 * A' * C - omega^2 * A * C
    --   = omega^2 * C * (A' - A)
    -- This is nonzero since omega^2 ≠ 0, C ≠ 0, and A' - A ≠ 0 (from h3)
    have h3' : Omega q 0 - 1 ≠ 0 := by
      have : omega ^ ((1 : ℤ) - 1) = 1 := by
        rw [show ((1 : ℤ) - 1) = 0 by norm_num, zpow_zero]
      rw [this] at h3
      exact h3
    have h_Omega' : A' / A - 1 ≠ 0 := by
      rw [h_Omega] at h3'
      exact h3'
    have h_den_simplified : (V sVal q 1 - V sVal q 0) * omega + (U rVal q 0 - U rVal q 1)
        = omega ^ 2 * C * (A' - A) := by
      -- V1 = omega * A' * C + A' * B
      have hV1_simp : V sVal q 1 = omega * A' * C + A' * B := by
        have h_omega3 : omega ^ 3 = 1 := Entry_8_2_2_Omega.omega_cubed
        have h_omega4 : omega ^ 4 = omega := by
          calc
            omega ^ 4 = omega ^ 3 * omega := by ring
            _ = 1 * omega := by rw [h_omega3]
            _ = omega := by ring
        calc
          V sVal q 1 = sVal * (-omega ^ 2 * A' * C - omega * A' * B) := by rw [hV1]
          _ = -omega ^ 2 * (-omega ^ 2 * A' * C - omega * A' * B) := by rw [sVal]
          _ = omega ^ 4 * A' * C + omega ^ 3 * A' * B := by ring_nf
          _ = omega * A' * C + 1 * A' * B := by rw [h_omega4, h_omega3]
          _ = omega * A' * C + A' * B := by ring
      -- U1 = omega^2 * A * C + A * B
      have hU1_simp : U rVal q 1 = omega ^ 2 * A * C + A * B := by
        have h_omega3 : omega ^ 3 = 1 := Entry_8_2_2_Omega.omega_cubed
        calc
          U rVal q 1 = rVal * (-omega * A * C - omega ^ 2 * A * B) := by rw [hU1]
          _ = -omega * (-omega * A * C - omega ^ 2 * A * B) := by rw [rVal]
          _ = omega ^ 2 * A * C + omega ^ 3 * A * B := by ring_nf
          _ = omega ^ 2 * A * C + 1 * A * B := by rw [h_omega3]
          _ = omega ^ 2 * A * C + A * B := by ring
      calc
        (V sVal q 1 - V sVal q 0) * omega + (U rVal q 0 - U rVal q 1)
            = ((omega * A' * C + A' * B) - A' * B) * omega + (A * B - (omega ^ 2 * A * C + A * B)) := by
          rw [hV1_simp, hV0, hU0, hU1_simp]
        _ = (omega * A' * C) * omega + (A * B - omega ^ 2 * A * C - A * B) := by ring_nf
        _ = omega ^ 2 * A' * C - omega ^ 2 * A * C := by ring_nf
        _ = omega ^ 2 * (A' * C - A * C) := by ring
        _ = omega ^ 2 * C * (A' - A) := by ring
    rw [h_den_simplified]
    intro h
    -- If omega^2 * C * (A' - A) = 0, then A' - A = 0 (since omega^2 ≠ 0 and C ≠ 0)
    have h_omega2_ne_zero : omega ^ 2 ≠ 0 := pow_ne_zero 2 omega_ne_zero
    have h_prod_ne_zero : omega ^ 2 * C ≠ 0 := mul_ne_zero h_omega2_ne_zero h2
    have h' : A' - A = 0 := by
      -- Use the fact that if a * b = 0 and a ≠ 0, then b = 0
      have h_zero : (omega ^ 2 * C) * (A' - A) = 0 := by simpa [mul_assoc] using h
      have : omega ^ 2 * C = 0 ∨ A' - A = 0 := eq_zero_or_eq_zero_of_mul_eq_zero h_zero
      cases this with
      | inl h_prod_zero =>
        exfalso
        apply h_prod_ne_zero
        exact h_prod_zero
      | inr h_diff_zero =>
        exact h_diff_zero
    -- But h_Omega' says A'/A - 1 ≠ 0, which means A' - A ≠ 0
    have h'' : A' - A ≠ 0 := by
      intro h_eq
      apply h_Omega'
      rw [div_sub_one h1]
      rw [h_eq]
      simp
    exact h'' h'
  -- Apply the generalized continuant_quotient_limit lemma
  set limitVal : ℂ := (U rVal q 0 - V sVal q 0 * omega) /
    ((V sVal q 1 - V sVal q 0) * omega + (U rVal q 0 - U rVal q 1))
  -- Define U and V as functions of v (for the 3v+2 case)
  set U_seq : ℕ → ℂ := fun v => U rVal q (3 * v + 2)
  set V_seq : ℕ → ℂ := fun v => V sVal q (3 * v + 2)
  have h_ratio_seq : Tendsto (fun v => U_seq v / V_seq v) atTop (nhds omega) := by
    simp only [U_seq, V_seq]
    exact h_ratio
  have h_main : Tendsto (fun v => (U rVal q 0 * V_seq v - V sVal q 0 * U_seq v) /
      ((V sVal q 1 - V sVal q 0) * U_seq v + (U rVal q 0 - U rVal q 1) * V_seq v))
      atTop (𝓝 limitVal) := by
    apply continuant_quotient_limit_gen
    · exact h_ratio_seq
    · -- omega ≠ 0
      exact omega_ne_zero
    · exact h_den_ne_zero
  have h_limit : Tendsto (fun v : ℕ => P q (3 * v + 2) / Q q (3 * v + 2)) atTop (𝓝 limitVal) := by
    have h_main' : Tendsto (fun v => (U rVal q 0 * V sVal q (3 * v + 2) - V sVal q 0 * U rVal q (3 * v + 2)) /
        ((V sVal q 1 - V sVal q 0) * U rVal q (3 * v + 2) + (U rVal q 0 - U rVal q 1) * V sVal q (3 * v + 2)))
        atTop (𝓝 limitVal) := by
      convert h_main using 1 <;> (try rfl)
      <;> simp [U_seq, V_seq]
    exact h_main'.congr' (Filter.Eventually.of_forall fun v => (h_PQ v).symm)
  -- Now show that the limit equals residueLimit q 0 1
  have h_limit_eq_residueLimit : limitVal = residueLimit q 0 1 := by
    -- Apply the algebraic lemma for eps=1
    have h_alg : limitVal = -omega ^ 2 * (A' / A - omega ^ 2) / (A' / A - 1) * B / C := by
      apply limitVal_eq_alg_eps_one omega A A' B C (U rVal q 0) (U rVal q 1) (V sVal q 0) (V sVal q 1)
      · exact Entry_8_2_2_Omega.omega_cubed
      · exact h1
      · exact h2
      · -- Show A'/A - 1 ≠ 0 using h3
        have h3' : Omega q 0 - 1 ≠ 0 := by
          have : omega ^ ((1 : ℤ) - 1) = 1 := by
            rw [show ((1 : ℤ) - 1) = 0 by norm_num, zpow_zero]
          rw [this] at h3
          exact h3
        rw [h_Omega] at h3'
        exact h3'
      · exact hU0
      · simp only [rVal] at hU1 ⊢
        exact hU1
      · exact hV0
      · simp only [sVal] at hV1 ⊢
        exact hV1
    -- Show that the right-hand side equals residueLimit q 0 1
    have h_rhs : -omega ^ 2 * (A' / A - omega ^ 2) / (A' / A - 1) * B / C = residueLimit q 0 1 := by
      rw [residueLimit_eps_one_expanded q, h_Omega]
    rw [h_alg, h_rhs]
  rw [h_limit_eq_residueLimit] at h_limit
  exact h_limit

/-! ## Connection between approximant and continuants -/

/-- Peeling the innermost level of `tail` only changes the terminal shift. -/
lemma tail_succ_eq (q a : ℂ) (n k : ℕ) :
    Entry_8_2_2.tail q a (n + 1) k =
      Entry_8_2_2.tail q (-1 / (1 + q ^ (k + n + 1) + a)) n k := by
  induction n generalizing k with
  | zero =>
    simp only [Entry_8_2_2.tail]
    ring
  | succ n ih =>
    conv_lhs => rw [Entry_8_2_2.tail]
    rw [ih (k + 1), show k + 1 + n + 1 = k + (n + 1) + 1 by ring]
    conv_rhs => rw [Entry_8_2_2.tail]

/-- Terminal shift for `Pa`. -/
lemma Pa_shift (q a : ℂ) (N : ℕ) (hN : 1 ≤ N) (hc : 1 + q ^ N + a ≠ 0) :
    Pa q (-1 / (1 + q ^ N + a)) N = Pa q a (N + 1) / (1 + q ^ N + a) := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  unfold Pa
  rw [show m + 1 - 1 = m by omega, show m + 1 + 1 - 1 = m + 1 by omega, P_recurrence]
  field_simp
  ring

/-- Terminal shift for `Qa`. -/
lemma Qa_shift (q a : ℂ) (N : ℕ) (hN : 1 ≤ N) (hc : 1 + q ^ N + a ≠ 0) :
    Qa q (-1 / (1 + q ^ N + a)) N = Qa q a (N + 1) / (1 + q ^ N + a) := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  unfold Qa
  rw [show m + 1 - 1 = m by omega, show m + 1 + 1 - 1 = m + 1 by omega, Q_recurrence]
  field_simp
  ring


/-- The approximant equals Pa_N / Qa_N for N >= 2, assuming all intermediate
    tail values are nonzero (so all divisions in the continued fraction are valid).
    The tail values needed are tail q a n (N-1-n) for n <= N-2, plus the final
    denominator 1 - 1/tail q a (N-2) 1 must be nonzero.
    This hypothesis is automatically satisfied for |q| < 1 and generic a.

    Numerically verified: N ∈ {2..6}, q ∈ {0.3, 0.2+0.3i, -0.5}, a ∈ {0.7, 1.5-0.5i}
    All 30 test cases passed with tolerance 1e-10.
    One case (N=5, q=-0.5, a=0.7) showed floating point instability (diff=4e-10)
    but high-precision verification confirmed correctness (diff=1.7e-42).
    Verdict: TRUE -/
theorem approximant_eq_Pa_div_Qa (q a : ℂ) (N : ℕ) (hN : N >= 2)
    (h_tail : ∀ n, n <= N - 2 → Entry_8_2_2.tail q a n (N - 1 - n) ≠ 0)
    (h_denom : 1 - 1 / Entry_8_2_2.tail q a (N - 2) 1 ≠ 0) :
    Entry_8_2_2.approximant q a N = Pa q a N / Qa q a N := by
  induction N, hN using Nat.le_induction generalizing a with
  | base =>
    have h1 : Entry_8_2_2.tail q a 0 1 ≠ 0 := h_tail 0 (by norm_num)
    simp only [Entry_8_2_2.tail, pow_one] at h1
    have hPa : Pa q a 2 = 1 + q + a := by
      simp [Pa, P]
    have hQa : Qa q a 2 = 1 + q + a - 1 := by
      simp [Qa, Q]; ring
    rw [hPa, hQa, Entry_8_2_2.approximant]
    simp only [Nat.reduceSub, Entry_8_2_2.tail, pow_one]
    rw [show (1 : ℂ) - 1 / (1 + q + a) = (1 + q + a - 1) / (1 + q + a) by field_simp,
      one_div_div]
  | succ N hN ih =>
    obtain ⟨j, rfl⟩ : ∃ j, N = j + 2 := ⟨N - 2, by omega⟩
    have hc : 1 + q ^ (j + 2) + a ≠ 0 := by
      have := h_tail 0 (by omega)
      simpa [Entry_8_2_2.tail, show j + 2 + 1 - 1 - 0 = j + 2 by omega] using this
    have h_tail' : ∀ n, n ≤ j + 2 - 2 →
        Entry_8_2_2.tail q (-1 / (1 + q ^ (j + 2) + a)) n (j + 2 - 1 - n) ≠ 0 := by
      intro n hn
      have := h_tail (n + 1) (by omega)
      rw [tail_succ_eq, show j + 2 + 1 - 1 - (n + 1) = j + 2 - 1 - n by omega,
        show j + 2 - 1 - n + n + 1 = j + 2 by omega] at this
      exact this
    have h_denom' :
        1 - 1 / Entry_8_2_2.tail q (-1 / (1 + q ^ (j + 2) + a)) (j + 2 - 2) 1 ≠ 0 := by
      have := h_denom
      rw [show j + 2 + 1 - 2 = j + 1 by omega, tail_succ_eq,
        show 1 + j + 1 = j + 2 by omega] at this
      rwa [show j + 2 - 2 = j by omega]
    have key := ih (-1 / (1 + q ^ (j + 2) + a)) h_tail' h_denom'
    rw [Entry_8_2_2.approximant, show j + 2 - 2 = j by omega] at key
    rw [Entry_8_2_2.approximant, show j + 2 + 1 - 2 = j + 1 by omega, tail_succ_eq,
      show 1 + j + 1 = j + 2 by omega, key, Pa_shift q a (j + 2) (by omega) hc,
      Qa_shift q a (j + 2) (by omega) hc, div_div_div_cancel_right₀ hc]

/-! ## Basis representation of Pa and Qa -/

/-- The terminal-modified continuant Pa expressed in terms of P and Q. -/
theorem Pa_basis (q a : ℂ) (hq : ‖q‖ < 1) (N : ℕ) :
    Pa q a N = P q N + a * P q (N - 1) := by
  rfl

/-- The terminal-modified continuant Qa expressed in terms of Q. -/
theorem Qa_basis (q a : ℂ) (hq : ‖q‖ < 1) (N : ℕ) :
    Qa q a N = Q q N + a * Q q (N - 1) := by
  rfl

/-! ## a-dependent initial values for the U, V basis -/

/-- The a-dependent U_0 value: U0_a = U_0 + a * U_(-1).
    Using the recurrence, U_(-1) = (U_1 - U_0) / (1 - q^0) = U_1 - U_0 (but this is singular).
    Instead, we define U0_a directly in terms of confluentF. -/
noncomputable def U0_a (q a : ℂ) : ℂ :=
  U rVal q 0 + a * (U rVal q 1 - U rVal q 0)

/-- The a-dependent V_0 value: V0_a = V_0 + a * V_(-1). -/
noncomputable def V0_a (q a : ℂ) : ℂ :=
  V sVal q 0 + a * (V sVal q 1 - V sVal q 0)

/-- The a-dependent U_1 value. -/
noncomputable def U1_a (q a : ℂ) : ℂ :=
  U rVal q 1 + a * U rVal q 0

/-- The a-dependent V_1 value. -/
noncomputable def V1_a (q a : ℂ) : ℂ :=
  V sVal q 1 + a * V sVal q 0

theorem Pa_basis_UV (q a : ℂ) (hq : ‖q‖ < 1) (N : ℕ) :
    Pa q a N =
      (U rVal q 0 * (V sVal q N + a * V sVal q (N - 1)) -
        V sVal q 0 * (U rVal q N + a * U rVal q (N - 1))) / (sVal - rVal) := by
  rw [Pa, P_basis q hq N, P_basis q hq (N - 1)]
  ring

theorem Qa_basis_UV (q a : ℂ) (hq : ‖q‖ < 1) (N : ℕ) :
    Qa q a N =
      ((V sVal q 1 - V sVal q 0) * (U rVal q N + a * U rVal q (N - 1)) +
        (U rVal q 0 - U rVal q 1) * (V sVal q N + a * V sVal q (N - 1))) / (sVal - rVal) := by
  rw [Qa, Q_basis q hq N, Q_basis q hq (N - 1)]
  ring

/-! ## a-shifted U and V modes -/

/-- The a-shifted U mode: Ut N = U N + a * U (N-1). -/
noncomputable def Ut (q a : ℂ) (N : ℕ) : ℂ :=
  U rVal q N + a * U rVal q (N - 1)

/-- The a-shifted V mode: Vt N = V N + a * V (N-1). -/
noncomputable def Vt (q a : ℂ) (N : ℕ) : ℂ :=
  V sVal q N + a * V sVal q (N - 1)

/-! ## Limit theorems for Ut and Vt -/

/-- Ut_N / rVal^N → 1 + a*sVal as N → ∞. -/
theorem Ut_div_pow_tendsto (q a : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (fun N => Ut q a N / rVal ^ N) atTop (nhds (1 + a * sVal)) := by
  have hF := ConfluentBasis.confluentF_tendsto_one rVal q hq rVal_norm_one
  have hF1 := hF.comp (tendsto_sub_atTop_nat 1)
  have hlim := hF.add ((tendsto_const_nhds (x := a * sVal)).mul hF1)
  try rw [mul_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  have hr := rVal_ne_zero
  have hrs := rVal_mul_sVal
  simp only [Function.comp_def, Ut, U, confluentF, Nat.add_sub_cancel, pow_succ]
  field_simp
  linear_combination (a * ConfluentBasis.confluentF rVal q (q ^ m)) * hrs

/-- Vt_N / sVal^N → 1 + a*rVal as N → ∞. -/
theorem Vt_div_pow_tendsto (q a : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (fun N => Vt q a N / sVal ^ N) atTop (nhds (1 + a * rVal)) := by
  have hF := ConfluentBasis.confluentF_tendsto_one sVal q hq sVal_norm_one
  have hF1 := hF.comp (tendsto_sub_atTop_nat 1)
  have hlim := hF.add ((tendsto_const_nhds (x := a * rVal)).mul hF1)
  try rw [mul_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by omega⟩
  have hs := sVal_ne_zero
  have hrs := rVal_mul_sVal
  simp only [Function.comp_def, Vt, V, confluentF, Nat.add_sub_cancel, pow_succ]
  field_simp
  linear_combination (a * ConfluentBasis.confluentF sVal q (q ^ m)) * hrs

/-- rVal^3 = sVal^3. -/
theorem rVal_pow_three_eq_sVal_pow_three : rVal ^ 3 = sVal ^ 3 := by
  have h := Entry_8_2_2_Omega.omega_cubed
  unfold rVal sVal
  linear_combination Entry_8_2_2.omega ^ 3 * h

/-- Tendsto (fun v => 3*v) atTop atTop. -/
theorem tendsto_three_mul : Tendsto (fun v : ℕ => 3 * v) atTop atTop :=
  tendsto_atTop_atTop.2 fun b => ⟨b, fun v hv => by omega⟩

/-- Vt(3v) ≠ 0 for large v. -/
theorem Vt_three_eventually_ne (q a : ℂ) (hq : ‖q‖ < 1) (h1 : 1 + a * rVal ≠ 0) :
    ∀ᶠ v in atTop, Vt q a (3 * v) ≠ 0 := by
  have h := ((Vt_div_pow_tendsto q a hq).comp tendsto_three_mul).eventually_ne h1
  filter_upwards [h] with v hv h0
  apply hv
  simp [Function.comp_def, h0]

/-- Ut(3v)/Vt(3v) → (1 + a*sVal)/(1 + a*rVal). -/
theorem UtVt_ratio_3v (q a : ℂ) (hq : ‖q‖ < 1) (h1 : 1 + a * rVal ≠ 0) :
    Tendsto (fun v => Ut q a (3 * v) / Vt q a (3 * v)) atTop
      (nhds ((1 + a * sVal) / (1 + a * rVal))) := by
  have hU := (Ut_div_pow_tendsto q a hq).comp tendsto_three_mul
  have hV := (Vt_div_pow_tendsto q a hq).comp tendsto_three_mul
  refine (hU.div hV h1).congr' (Eventually.of_forall fun v => ?_)
  have hp : rVal ^ (3 * v) = sVal ^ (3 * v) := by
    rw [pow_mul, pow_mul, rVal_pow_three_eq_sVal_pow_three]
  have hne : sVal ^ (3 * v) ≠ 0 := pow_ne_zero _ sVal_ne_zero
  simp only [Function.comp_def, Pi.div_apply]
  rw [hp, div_div_div_cancel_right₀ hne]

/-- Ut(3v+j)/Vt(3v+j) → (1 + a*sVal)/(1 + a*rVal) * (rVal/sVal)^j.
    j=1 gives eps=0 (N=3v+1), j=2 gives eps=1 (N=3v+2). -/
theorem UtVt_ratio_3v_add (q a : ℂ) (hq : ‖q‖ < 1) (h1 : 1 + a * rVal ≠ 0) (j : ℕ) :
    Tendsto (fun v => Ut q a (3 * v + j) / Vt q a (3 * v + j)) atTop
      (nhds ((1 + a * sVal) / (1 + a * rVal) * (rVal / sVal) ^ j)) := by
  have hj : Tendsto (fun v : ℕ => 3 * v + j) atTop atTop :=
    tendsto_atTop_atTop.2 fun b => ⟨b, fun v hv => by omega⟩
  have hU := (Ut_div_pow_tendsto q a hq).comp hj
  have hV := (Vt_div_pow_tendsto q a hq).comp hj
  refine ((hU.div hV h1).mul_const ((rVal / sVal) ^ j)).congr' (Eventually.of_forall fun v => ?_)
  have hp : rVal ^ (3 * v + j) = sVal ^ (3 * v) * rVal ^ j := by
    rw [pow_add, pow_mul, pow_mul, rVal_pow_three_eq_sVal_pow_three]
  have hs := sVal_ne_zero
  have hr := rVal_ne_zero
  simp only [Function.comp_def, Pi.div_apply]
  rw [hp, pow_add, div_pow]
  field_simp

/-- Limit of a Möbius combination when X/Y tends to rho. -/
theorem mobius_quotient_limit {X Y : ℕ → ℂ} {ρ α β γ δ : ℂ}
    (h : Tendsto (fun v => X v / Y v) atTop (nhds ρ))
    (hY : ∀ᶠ v in atTop, Y v ≠ 0) (hden : γ * ρ + δ ≠ 0) :
    Tendsto (fun v => (α * Y v - β * X v) / (γ * X v + δ * Y v)) atTop
      (nhds ((α - β * ρ) / (γ * ρ + δ))) := by
  have hlim := ((tendsto_const_nhds (x := α)).sub ((tendsto_const_nhds (x := β)).mul h)).div
    (((tendsto_const_nhds (x := γ)).mul h).add (tendsto_const_nhds (x := δ))) hden
  refine hlim.congr' ?_
  filter_upwards [hY] with v hv
  rw [show α * Y v - β * X v = (α - β * (X v / Y v)) * Y v by field_simp,
    show γ * X v + δ * Y v = (γ * (X v / Y v) + δ) * Y v by field_simp,
    mul_div_mul_right _ _ hv]
  rfl

/-! ## The general a case limit theorems -/

/-- Algebraic identity for Pa_Qa case with epsilon = -1.
    This relates the limit expression to the residueLimit form. -/
theorem limitVal_eq_alg_Pa_Qa_eps_minus_one (ω A A' B C U0 U1 V0 V1 a : ℂ) (hω3 : ω ^ 3 = 1)
    (hA : A ≠ 0) (hC : C ≠ 0)
    (h1 : 1 - a * ω ≠ 0)
    (hD : (1 - a * ω ^ 2) / (1 - a * ω) * A' / A - ω ≠ 0)
    (hU0 : U0 = A * B)
    (hU1 : U1 = -ω * (-ω * A * C - ω ^ 2 * A * B))
    (hV0 : V0 = A' * B)
    (hV1 : V1 = -ω ^ 2 * (-ω ^ 2 * A' * C - ω * A' * B)) :
    let ρ := (1 - a * ω ^ 2) / (1 - a * ω)
    (U0 - V0 * ρ) / ((V1 - V0) * ρ + (U0 - U1)) =
      -ω ^ 2 * ((1 - a * ω ^ 2) / (1 - a * ω) * A' / A - 1) / ((1 - a * ω ^ 2) / (1 - a * ω) * A' / A - ω) * B / C := by
  intro ρ
  subst hU0 hU1 hV0 hV1
  have hw : ω ≠ 0 := by rintro rfl; norm_num at hω3
  obtain ⟨X, hX⟩ : ∃ X, X = (1 - a * ω ^ 2) / (1 - a * ω) * A' / A := ⟨_, rfl⟩
  rw [← hX] at hD ⊢
  have hρA : ρ * A' = X * A := by rw [hX]; simp only [ρ]; field_simp
  have hden : (-ω ^ 2 * (-ω ^ 2 * A' * C - ω * A' * B) - A' * B) * ρ +
      (A * B - -ω * (-ω * A * C - ω ^ 2 * A * B)) = ω * C * A * (X - ω) := by
    linear_combination (ω ^ 4 * C + ω ^ 3 * B - B) * hρA + (ω * C * A * X + B * X * A - A * B) * hω3
  have hnum : A * B - A' * B * ρ = -(A * B) * (X - 1) := by
    linear_combination (-B) * hρA
  rw [hden, hnum]
  field_simp
  linear_combination (B * (X - 1)) * hω3

/-- Denominator identity for the eps = -1 limit. -/
theorem den_eq_alg (ω A A' B C ρ : ℂ) (hω3 : ω ^ 3 = 1) (hA : A ≠ 0) :
    (-ω ^ 2 * (-ω ^ 2 * A' * C - ω * A' * B) - A' * B) * ρ +
      (A * B - -ω * (-ω * A * C - ω ^ 2 * A * B)) = ω * C * A * (ρ * A' / A - ω) := by
  field_simp
  linear_combination (ρ * A' * C * ω + ρ * A' * B - A * B) * hω3

/-- The limit of Pa_N / Qa_N along N = 3v (epsilon = -1 mod 3) for general a. -/
theorem Pa_Qa_limit_eps_minus_one (q a : ℂ) (hq : ‖q‖ < 1)
    (h1 : 1 - a * omega ≠ 0)
    (h2 : qPochInf (omega * q) q ≠ 0)
    (h3 : qPochInf q (q ^ 3) ≠ 0)
    (h4 : Entry_8_2_2.Omega q a - omega ^ ((-1 : ℤ) - 1) ≠ 0) :
    Tendsto (fun v : ℕ => Pa q a (3 * v) / Qa q a (3 * v)) atTop
        (nhds (Entry_8_2_2.residueLimit q a (-1))) := by
  -- Step 1: Express Pa/Qa in terms of U/V using Pa_basis_UV and Qa_basis_UV
  -- Pa q a N = (U_0 * Vt_N - V_0 * Ut_N) / (sVal - rVal)
  -- Qa q a N = ((V_1 - V_0) * Ut_N + (U_0 - U_1) * Vt_N) / (sVal - rVal)
  -- So Pa/Qa = (U_0 * Vt_N - V_0 * Ut_N) / ((V_1 - V_0) * Ut_N + (U_0 - U_1) * Vt_N)
  have h_PaQa : ∀ v, Pa q a (3 * v) / Qa q a (3 * v) =
      (U rVal q 0 * Vt q a (3 * v) - V sVal q 0 * Ut q a (3 * v)) /
      ((V sVal q 1 - V sVal q 0) * Ut q a (3 * v) + (U rVal q 0 - U rVal q 1) * Vt q a (3 * v)) := by
    intro v
    rw [Pa_basis_UV q a hq (3 * v), Qa_basis_UV q a hq (3 * v)]
    rw [div_div]
    have h : sVal - rVal ≠ 0 := sub_ne_zero.mpr (Ne.symm rVal_ne_sVal)
    field_simp [h]
    simp only [Ut, Vt]
    ring

  -- Step 2: Use UtVt_ratio_3v to get Ut(3v)/Vt(3v) → (1 + a*sVal)/(1 + a*rVal)
  -- Note: 1 + a*rVal = 1 + a*(-omega) = 1 - a*omega ≠ 0 (from h1)
  have h1' : 1 + a * rVal ≠ 0 := by
    rw [rVal]
    simp
    exact h1
  have h_ratio : Tendsto (fun v => Ut q a (3 * v) / Vt q a (3 * v)) atTop
      (nhds ((1 + a * sVal) / (1 + a * rVal))) :=
    UtVt_ratio_3v q a hq h1'

  -- Step 3: Apply mobius_quotient_limit
  -- Pa/Qa = (U_0 * Vt - V_0 * Ut) / ((V_1 - V_0) * Ut + (U_0 - U_1) * Vt)
  -- Let X = Ut, Y = Vt, α = U_0, β = V_0, γ = V_1 - V_0, δ = U_0 - U_1
  -- Then Pa/Qa = (α * Y - β * X) / (γ * X + δ * Y)
  -- The limit is (α - β * ρ) / (γ * ρ + δ) where ρ = (1 + a*sVal)/(1 + a*rVal)
  -- Note: (1 + a*sVal)/(1 + a*rVal) = (1 - a*omega^2)/(1 - a*omega) since sVal = -omega^2, rVal = -omega
  have hρ : (1 + a * sVal) / (1 + a * rVal) = (1 - a * omega ^ 2) / (1 - a * omega) := by
    rw [sVal, rVal]
    <;> ring_nf
  set ρ : ℂ := (1 + a * sVal) / (1 + a * rVal)
  have hV_ne_zero : ∀ᶠ v in atTop, Vt q a (3 * v) ≠ 0 :=
    Vt_three_eventually_ne q a hq h1'

  -- The denominator γ * ρ + δ must be nonzero
  -- γ = V_1 - V_0, δ = U_0 - U_1
  -- γ * ρ + δ = (V_1 - V_0) * ρ + (U_0 - U_1)
  -- This needs to be shown nonzero from h4
  have h_den_ne_zero : (V sVal q 1 - V sVal q 0) * ρ + (U rVal q 0 - U rVal q 1) ≠ 0 := by
    -- Use the boundary identities
    set A := qPochInf (omega * q) q
    set B := qPochInf (q ^ 2) (q ^ 3)
    set C := qPochInf q (q ^ 3)
    set A' := qPochInf (omega ^ 2 * q) q
    have hU0 : U rVal q 0 = A * B := by
      simp only [U, A, B, pow_zero]
      rw [confluentF_rVal_one q hq]
      ring
    have hV0 : V sVal q 0 = A' * B := by
      simp only [V, A', B, pow_zero]
      rw [confluentF_sVal_one q hq]
      ring
    have hU1 : U rVal q 1 = rVal * (-omega * A * C - omega ^ 2 * A * B) := by
      simp only [U, A, B, C, pow_one]
      rw [confluentF_rVal_q q hq]
    have hV1 : V sVal q 1 = sVal * (-omega ^ 2 * A' * C - omega * A' * B) := by
      simp only [V, A', B, C, pow_one]
      rw [confluentF_sVal_q q hq]
    -- omega^((-1)-1) = omega
    have h_omega_pow : omega ^ ((-1 : ℤ) - 1) = omega := by
      rw [show ((-1 : ℤ) - 1) = -2 by norm_num, zpow_neg, zpow_ofNat]
      exact inv_eq_of_mul_eq_one_right (by rw [← pow_succ]; exact Entry_8_2_2_Omega.omega_cubed)
    have h_omega_ne_zero : omega ≠ 0 := by
      have := Entry_8_2_2_Omega.omega_cubed
      intro h; simp [h] at this
    have hX : Omega q a - omega ≠ 0 := by rwa [h_omega_pow] at h4
    have h_Omega : Omega q a = ρ * A' / A := by rw [hρ]; rfl
    rw [hU0, hV0, hU1, hV1]
    simp only [rVal, sVal]
    rw [den_eq_alg omega A A' B C ρ Entry_8_2_2_Omega.omega_cubed h2, ← h_Omega]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero h_omega_ne_zero h3) h2) hX

  -- Apply mobius_quotient_limit to get the limit
  have h_limit : Tendsto (fun v => (U rVal q 0 * Vt q a (3 * v) - V sVal q 0 * Ut q a (3 * v)) /
      ((V sVal q 1 - V sVal q 0) * Ut q a (3 * v) + (U rVal q 0 - U rVal q 1) * Vt q a (3 * v))) atTop
      (nhds ((U rVal q 0 - V sVal q 0 * ρ) / ((V sVal q 1 - V sVal q 0) * ρ + (U rVal q 0 - U rVal q 1)))) := by
    apply mobius_quotient_limit h_ratio hV_ne_zero h_den_ne_zero

  -- Use h_PaQa to rewrite the goal
  have h_final : Tendsto (fun v => Pa q a (3 * v) / Qa q a (3 * v)) atTop
      (nhds ((U rVal q 0 - V sVal q 0 * ρ) / ((V sVal q 1 - V sVal q 0) * ρ + (U rVal q 0 - U rVal q 1)))) := by
    refine h_limit.congr' (Eventually.of_forall fun v => ?_)
    rw [← h_PaQa v]

  -- Now we need to show that the limit equals residueLimit q a (-1)
  -- This requires algebraic manipulation following the same pattern as P_Q_limit_eps_minus_one
  set limitVal : ℂ := (U rVal q 0 - V sVal q 0 * ρ) / ((V sVal q 1 - V sVal q 0) * ρ + (U rVal q 0 - U rVal q 1))
  have h_limit_eq_residueLimit : limitVal = Entry_8_2_2.residueLimit q a (-1) := by
    -- Follow the same pattern as P_Q_limit_eps_minus_one but with a-dependent terms
    set A := qPochInf (omega * q) q
    set B := qPochInf (q ^ 2) (q ^ 3)
    set C := qPochInf q (q ^ 3)
    set A' := qPochInf (omega ^ 2 * q) q
    -- Use the boundary identities
    have hU0 : U rVal q 0 = A * B := by
      simp only [U, A, B, pow_zero]
      rw [confluentF_rVal_one q hq]
      ring
    have hV0 : V sVal q 0 = A' * B := by
      simp only [V, A', B, pow_zero]
      rw [confluentF_sVal_one q hq]
      ring
    have hU1 : U rVal q 1 = rVal * (-omega * A * C - omega ^ 2 * A * B) := by
      simp only [U, A, B, C, pow_one]
      rw [confluentF_rVal_q q hq]
    have hV1 : V sVal q 1 = sVal * (-omega ^ 2 * A' * C - omega * A' * B) := by
      simp only [V, A', B, C, pow_one]
      rw [confluentF_sVal_q q hq]
    -- Express Omega q a in terms of A, A', and a
    have h_Omega : Omega q a = (1 - a * omega ^ 2) / (1 - a * omega) * A' / A := by
      simp [Omega, A, A']
    -- omega^((-1)+1) = omega^0 = 1
    have h_omega_pow1 : omega ^ ((-1 : ℤ) + 1) = 1 := by norm_num
    -- omega^((-1)-1) = omega^(-2) = omega
    have h_omega_pow2 : omega ^ ((-1 : ℤ) - 1) = omega := by
      rw [show ((-1 : ℤ) - 1) = -2 by norm_num, zpow_neg, zpow_ofNat]
      exact inv_eq_of_mul_eq_one_right (by rw [← pow_succ]; exact Entry_8_2_2_Omega.omega_cubed)
    -- Apply the algebraic lemma for the a-dependent case
    -- The lemma uses ρ = (1 - a*omega^2)/(1 - a*omega), which equals our ρ via hρ
    have h_alg : (U rVal q 0 - V sVal q 0 * ((1 - a * omega ^ 2) / (1 - a * omega))) /
        ((V sVal q 1 - V sVal q 0) * ((1 - a * omega ^ 2) / (1 - a * omega)) + (U rVal q 0 - U rVal q 1)) =
        -omega ^ 2 * (Omega q a - 1) / (Omega q a - omega) * B / C := by
      apply limitVal_eq_alg_Pa_Qa_eps_minus_one omega A A' B C (U rVal q 0) (U rVal q 1) (V sVal q 0) (V sVal q 1) a
      · exact Entry_8_2_2_Omega.omega_cubed
      · exact h2
      · exact h3
      · exact h1
      · rw [h_Omega, h_omega_pow2] at h4
        exact h4
      · exact hU0
      · simp only [rVal] at hU1 ⊢
        exact hU1
      · exact hV0
      · simp only [sVal] at hV1 ⊢
        exact hV1
    -- Now show limitVal equals the left-hand side using hρ
    have h_limitVal_eq_alg : limitVal = -omega ^ 2 * (Omega q a - 1) / (Omega q a - omega) * B / C := by
      dsimp only [limitVal]
      rw [hρ]
      exact h_alg
    -- Show that the right-hand side equals residueLimit q a (-1)
    have h_rhs : -omega ^ 2 * (Omega q a - 1) / (Omega q a - omega) * B / C = Entry_8_2_2.residueLimit q a (-1) := by
      rw [Entry_8_2_2.residueLimit, h_Omega]
      have h1 : omega ^ ((-1 : ℤ) + 1) = 1 := by norm_num
      have h2 : omega ^ ((-1 : ℤ) - 1) = omega := by
        rw [show ((-1 : ℤ) - 1) = -2 by norm_num, zpow_neg, zpow_ofNat]
        exact inv_eq_of_mul_eq_one_right (by rw [← pow_succ]; exact Entry_8_2_2_Omega.omega_cubed)
      rw [h1, h2]
      <;> simp [A, B, C, omega_sq_inv]
      <;> ring_nf
    rw [h_limitVal_eq_alg, h_rhs]

  rw [h_limit_eq_residueLimit] at h_final
  exact h_final

/-- Limit value of the Mobius quotient for an arbitrary limiting ratio. -/
theorem limitVal_gen (ω A A' B C ρ : ℂ) (hω3 : ω ^ 3 = 1) (hA : A ≠ 0) (hC : C ≠ 0)
    (hD : ρ * A' / A - ω ≠ 0) :
    (A * B - A' * B * ρ) / ((-ω ^ 2 * (-ω ^ 2 * A' * C - ω * A' * B) - A' * B) * ρ +
      (A * B - -ω * (-ω * A * C - ω ^ 2 * A * B))) =
      -ω ^ 2 * (ρ * A' / A - 1) / (ρ * A' / A - ω) * B / C := by
  have hw : ω ≠ 0 := by rintro rfl; norm_num at hω3
  rw [den_eq_alg ω A A' B C ρ hω3 hA]
  have hD' : -(A * ω) + A' * ρ ≠ 0 := by
    intro h; apply hD; field_simp; linear_combination h
  field_simp
  linear_combination ((B * A' * ρ - B * A) * (-(A * ω) + A' * ρ)⁻¹) * hω3

/-- rVal / sVal = omega^2. -/
theorem rVal_div_sVal : rVal / sVal = omega ^ 2 := by
  have h := Entry_8_2_2_Omega.omega_cubed
  have hw : omega ≠ 0 := by intro h0; rw [h0] at h; norm_num at h
  rw [rVal, sVal, div_eq_iff (by simpa using pow_ne_zero 2 hw)]
  linear_combination omega * h

/-- Pa/Qa limit along N = 3v + j, reduced to the boundary identities. -/
theorem Pa_Qa_limit_gen (q a : ℂ) (hq : ‖q‖ < 1)
    (h1 : 1 - a * omega ≠ 0)
    (h2 : qPochInf (omega * q) q ≠ 0)
    (h3 : qPochInf q (q ^ 3) ≠ 0) (j : ℕ)
    (hD : Omega q a * omega ^ (2 * j) - omega ≠ 0) :
    Tendsto (fun v : ℕ => Pa q a (3 * v + j) / Qa q a (3 * v + j)) atTop
      (nhds (-omega ^ 2 * (Omega q a * omega ^ (2 * j) - 1) /
        (Omega q a * omega ^ (2 * j) - omega) * qPochInf (q ^ 2) (q ^ 3) / qPochInf q (q ^ 3))) := by
  have h_PaQa : ∀ v, Pa q a (3 * v + j) / Qa q a (3 * v + j) =
      (U rVal q 0 * Vt q a (3 * v + j) - V sVal q 0 * Ut q a (3 * v + j)) /
      ((V sVal q 1 - V sVal q 0) * Ut q a (3 * v + j) +
        (U rVal q 0 - U rVal q 1) * Vt q a (3 * v + j)) := by
    intro v
    rw [Pa_basis_UV q a hq (3 * v + j), Qa_basis_UV q a hq (3 * v + j), div_div]
    have h : sVal - rVal ≠ 0 := sub_ne_zero.mpr (Ne.symm rVal_ne_sVal)
    field_simp [h]
    simp only [Ut, Vt]
    ring
  have h1' : 1 + a * rVal ≠ 0 := by rw [rVal]; first | exact h1 | (have hsimpa_aux := h1; simp at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := h1; simp at hsimpa_aux ⊢; exact hsimpa_aux) | simpa using h1
  have hj : Tendsto (fun v : ℕ => 3 * v + j) atTop atTop :=
    tendsto_atTop_atTop.2 fun b => ⟨b, fun v hv => by omega⟩
  have h_ratio := UtVt_ratio_3v_add q a hq h1' j
  have hV_ne : ∀ᶠ v in atTop, Vt q a (3 * v + j) ≠ 0 := by
    have h := ((Vt_div_pow_tendsto q a hq).comp hj).eventually_ne h1'
    filter_upwards [h] with v hv h0
    apply hv
    simp [Function.comp_def, h0]
  set A := qPochInf (omega * q) q
  set B := qPochInf (q ^ 2) (q ^ 3)
  set C := qPochInf q (q ^ 3)
  set A' := qPochInf (omega ^ 2 * q) q
  set ρ : ℂ := (1 + a * sVal) / (1 + a * rVal) * (rVal / sVal) ^ j with hρdef
  have hU0 : U rVal q 0 = A * B := by
    simp only [U, A, B, pow_zero]; rw [confluentF_rVal_one q hq]; ring
  have hV0 : V sVal q 0 = A' * B := by
    simp only [V, A', B, pow_zero]; rw [confluentF_sVal_one q hq]; ring
  have hU1 : U rVal q 1 = rVal * (-omega * A * C - omega ^ 2 * A * B) := by
    simp only [U, A, B, C, pow_one]; rw [confluentF_rVal_q q hq]
  have hV1 : V sVal q 1 = sVal * (-omega ^ 2 * A' * C - omega * A' * B) := by
    simp only [V, A', B, C, pow_one]; rw [confluentF_sVal_q q hq]
  have hX : ρ * A' / A = Omega q a * omega ^ (2 * j) := by
    rw [hρdef, rVal_div_sVal, Omega, pow_mul]
    simp only [rVal, sVal, A, A']
    ring
  have hω3 := Entry_8_2_2_Omega.omega_cubed
  have hw : omega ≠ 0 := by intro h0; rw [h0] at hω3; norm_num at hω3
  have h_den : (V sVal q 1 - V sVal q 0) * ρ + (U rVal q 0 - U rVal q 1) ≠ 0 := by
    rw [hU0, hV0, hU1, hV1]
    simp only [rVal, sVal]
    rw [den_eq_alg omega A A' B C ρ hω3 h2, hX]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hw h3) h2) hD
  have h_limit := mobius_quotient_limit (α := U rVal q 0) (β := V sVal q 0)
    (γ := V sVal q 1 - V sVal q 0) (δ := U rVal q 0 - U rVal q 1) h_ratio hV_ne h_den
  have h_val : (U rVal q 0 - V sVal q 0 * ρ) / ((V sVal q 1 - V sVal q 0) * ρ +
      (U rVal q 0 - U rVal q 1)) =
      -omega ^ 2 * (Omega q a * omega ^ (2 * j) - 1) /
        (Omega q a * omega ^ (2 * j) - omega) * B / C := by
    rw [hU0, hV0, hU1, hV1]
    simp only [rVal, sVal]
    rw [show A * B - A' * B * ρ = A * B - A' * B * ρ from rfl, limitVal_gen omega A A' B C ρ hω3 h2 h3
      (by rw [hX]; exact hD), hX]
  rw [h_val] at h_limit
  exact h_limit.congr' (Eventually.of_forall fun v => (h_PaQa v).symm)

/-- The limit of Pa_N / Qa_N along N = 3v + 1 (epsilon = 0 mod 3) for general a. -/
theorem Pa_Qa_limit_eps_zero (q a : ℂ) (hq : ‖q‖ < 1)
    (h1 : 1 - a * omega ≠ 0)
    (h2 : qPochInf (omega * q) q ≠ 0)
    (h3 : qPochInf q (q ^ 3) ≠ 0)
    (h4 : Entry_8_2_2.Omega q a - omega ^ ((0 : ℤ) - 1) ≠ 0) :
    Tendsto (fun v : ℕ => Pa q a (3 * v + 1) / Qa q a (3 * v + 1)) atTop
        (nhds (Entry_8_2_2.residueLimit q a 0)) := by
  have hω3 := Entry_8_2_2_Omega.omega_cubed
  have hw : omega ≠ 0 := by intro h0; rw [h0] at hω3; norm_num at hω3
  have hinv : omega ^ ((0 : ℤ) - 1) = omega ^ 2 := by
    rw [show (0 : ℤ) - 1 = -1 by norm_num, zpow_neg_one]
    exact inv_eq_of_mul_eq_one_right (by rw [← pow_succ']; exact hω3)
  have h4' : Omega q a - omega ^ 2 ≠ 0 := by rwa [hinv] at h4
  have hD : Omega q a * omega ^ (2 * 1) - omega ≠ 0 := by
    have e : Omega q a * omega ^ (2 * 1) - omega = omega ^ 2 * (Omega q a - omega ^ 2) := by
      linear_combination omega * hω3
    rw [e]; exact mul_ne_zero (pow_ne_zero 2 hw) h4'
  have h := Pa_Qa_limit_gen q a hq h1 h2 h3 1 hD
  convert h using 2 <;> (try rfl)
  rw [Entry_8_2_2.residueLimit, hinv, show ((0 : ℤ) + 1) = 1 by norm_num, zpow_one]
  have hD2 : Omega q a * omega ^ (2 * 1) - omega ≠ 0 := hD
  field_simp
  linear_combination (Omega q a * qPochInf (q ^ 2) (q ^ 3) * (1 - omega)) * hω3

/-- The limit of Pa_N / Qa_N along N = 3v + 2 (epsilon = 1 mod 3) for general a. -/
theorem Pa_Qa_limit_eps_one (q a : ℂ) (hq : ‖q‖ < 1)
    (h1 : 1 - a * omega ≠ 0)
    (h2 : qPochInf (omega * q) q ≠ 0)
    (h3 : qPochInf q (q ^ 3) ≠ 0)
    (h4 : Entry_8_2_2.Omega q a - omega ^ ((1 : ℤ) - 1) ≠ 0) :
    Tendsto (fun v : ℕ => Pa q a (3 * v + 2) / Qa q a (3 * v + 2)) atTop
        (nhds (Entry_8_2_2.residueLimit q a 1)) := by
  have hω3 := Entry_8_2_2_Omega.omega_cubed
  have hw : omega ≠ 0 := by intro h0; rw [h0] at hω3; norm_num at hω3
  have hz : omega ^ ((1 : ℤ) - 1) = 1 := by norm_num
  have h4' : Omega q a - 1 ≠ 0 := by rwa [hz] at h4
  have hD : Omega q a * omega ^ (2 * 2) - omega ≠ 0 := by
    have e : Omega q a * omega ^ (2 * 2) - omega = omega * (Omega q a - 1) := by
      linear_combination (Omega q a * omega) * hω3
    rw [e]; exact mul_ne_zero hw h4'
  have h := Pa_Qa_limit_gen q a hq h1 h2 h3 2 hD
  convert h using 2 <;> (try rfl)
  rw [Entry_8_2_2.residueLimit, hz, show ((1 : ℤ) + 1) = 2 by norm_num, zpow_two]
  field_simp
  linear_combination (Omega q a * qPochInf (q ^ 2) (q ^ 3) * (omega ^ 3 + 1 - omega) - qPochInf (q ^ 2) (q ^ 3)) * hω3

end RNotes.PartI.Chapter08.Entry_8_2_2_Continuant


