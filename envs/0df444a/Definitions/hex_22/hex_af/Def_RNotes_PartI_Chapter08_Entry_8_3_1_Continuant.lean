-- Prove2me | Definitions.hex_22.hex_af.Def_RNotes_PartI_Chapter08_Entry_8_3_1_Continuant
-- name    : RNotes_PartI_Chapter08_Entry_8_3_1_Continuant
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T23:32:50.924913+00:00
-- url     : https://prove2.me/theorems/22af05d0-6e81-5357-a994-88a958384ab6
-- title:
--   Lost Notebook formalization support module PartI.Chapter08.Entry_8_3_1_Continuant
-- statement:
--   Support module `RNotes.PartI.Chapter08.Entry_8_3_1_Continuant` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 32 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter08.Entry_8_3_1_Continuant of the rnote repository at 10f18208.

import Definitions.hex_1c.hex_4b.Def_RNotes_PartI_Chapter08_Entry_8_2_2
import Definitions.hex_d1.hex_9b.Def_RNotes_PartI_Chapter08_ConfluentBasis
import Definitions.hex_37.hex_03.Def_RNotes_Foundation_AnalyticQPochhammer
import Definitions.hex_c3.hex_68.Def_RNotes_Foundation_FiniteQPochhammer
import Definitions.hex_c8.hex_8b.Def_RNotes_PartI_Chapter08_Entry_8_2_2_Continuant
import Mathlib.Analysis.Normed.Group.Tannery
import Definitions.hex_9f.hex_15.Def_RNotes_PartI_Chapter08_Entry_8_3_1_EventualRegular

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 8.3.1: Continuant-based proof

Specialized continuant/q-series proof for the a = omega case.

This file implements the minimal machinery needed for Entry 8.3.1:
1. Finite continuant recurrence (P_N, Q_N)
2. Confluent series F_r and q-difference equation
3. Two recurrence modes solving the P/Q recurrence
4. Casoratian/basis algebra
5. Omega terminal-mode cancellation (one mode dies)
6. Two boundary q-series identities

Key insight: For a = omega, the terminal modification asymptotically
annihilates the r = -omega mode, leaving only the s = -omega^2 mode.
Thus the full sequence converges (not just three subsequences).
-/

namespace RNotes.PartI.Chapter08.Entry_8_3_1_Continuant

open RNotes.PartI.Chapter08.Entry_8_2_2
open RNotes.PartI.Chapter08.ConfluentBasis
open RNotes
open scoped BigOperators
open Filter Topology

/-! ## Common limit definition -/

/-- The common limit value when a = omega. -/
noncomputable def commonLimit (q : ℂ) : ℂ :=
  -omega * qPochInf (q ^ 2) (q ^ 3) / qPochInf q (q ^ 3)

/-! ## Source continuants -/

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
theorem P_recurrence (q : ℂ) (n : ℕ) :
    P q (n + 2) = (1 + q ^ (n + 1)) * P q (n + 1) - P q n := by
  rfl

/-- The Q continuant satisfies the recurrence relation. -/
theorem Q_recurrence (q : ℂ) (n : ℕ) :
    Q q (n + 2) = (1 + q ^ (n + 1)) * Q q (n + 1) - Q q n := by
  rfl

/-! ## Terminal modification for a = omega -/

/-- The terminal-modified continuant P with a = omega.
    Pomega_N = P_N + omega * P_(N-1) -/
noncomputable def Pomega (q : ℂ) (N : ℕ) : ℂ :=
  P q N + omega * P q (N - 1)

/-- The terminal-modified continuant Q with a = omega.
    Qomega_N = Q_N + omega * Q_(N-1) -/
noncomputable def Qomega (q : ℂ) (N : ℕ) : ℂ :=
  Q q N + omega * Q q (N - 1)

/-! ## Confluent series F_r -/

/-- The two special values of r for Entry 8.3.1. -/
noncomputable def r_val : ℂ := -omega
noncomputable def s_val : ℂ := -omega ^ 2

/-- Alias for ConfluentBasis.confluentF. -/
noncomputable def confluentF (r q t : ℂ) : ℂ :=
  ConfluentBasis.confluentF r q t

/-- The q-difference equation for F_r (from ConfluentBasis).
    r * F_r(q^2 * t) + r^(-1) * F_r(t) = (1 + q * t) * F_r(q * t).

    This holds when r satisfies r² - r + 1 = 0.
-/
theorem confluentF_qdiff (r q t : ℂ) (hq : ‖q‖ < 1) (hrnorm : ‖r‖ = 1)
    (hr : r ≠ 0) (hrpoly : r ^ 2 - r + 1 = 0) :
    r * confluentF r q (q ^ 2 * t) + r⁻¹ * confluentF r q t =
      (1 + q * t) * confluentF r q (q * t) := by
  exact ConfluentBasis.confluentF_qdifference r q t hq hrnorm hr hrpoly

/-! ## Recurrence modes -/

/-- The first recurrence mode: U_N = r^N * F_r(q^N) -/
noncomputable def U (r q : ℂ) (N : ℕ) : ℂ :=
  r ^ N * confluentF r q (q ^ N)

/-- The second recurrence mode: V_N = s^N * F_s(q^N) -/
noncomputable def V (s q : ℂ) (N : ℕ) : ℂ :=
  s ^ N * confluentF s q (q ^ N)

/-! ## The modes satisfy the continuant recurrence -/

/-- The U mode satisfies the continuant recurrence.
    U_N = (1 + q^(N-1)) * U_(N-1) - U_(N-2) for N >= 2. -/
theorem U_recurrence (r q : ℂ) (N : ℕ) (hN : N >= 2) (hr : r ≠ 0)
    (hq : ‖q‖ < 1) (hrnorm : ‖r‖ = 1) (hrpoly : r ^ 2 - r + 1 = 0) :
    U r q N = (1 + q ^ (N - 1)) * U r q (N - 1) - U r q (N - 2) := by
  cases N with
  | zero => contradiction
  | succ N' =>
    cases N' with
    | zero => contradiction
    | succ n =>
      -- N = n + 2, so N - 1 = n + 1, N - 2 = n
      unfold U
      have hqdiff := confluentF_qdifference r q (q ^ n) hq hrnorm hr hrpoly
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
      calc
        r ^ (n + 2) * confluentF r q (q ^ (n + 2))
            = r ^ (n + 1) * (r * confluentF r q (q ^ (n + 2))) := by ring
        _ = r ^ (n + 1) * ((1 + q ^ (n + 1)) * confluentF r q (q ^ (n + 1)) -
                            r⁻¹ * confluentF r q (q ^ n)) := by
          have h2' : r * confluentF r q (q ^ (n + 2)) =
              (1 + q ^ (n + 1)) * confluentF r q (q ^ (n + 1)) - r⁻¹ * confluentF r q (q ^ n) := by
            calc
              r * confluentF r q (q ^ (n + 2))
                  = (1 + q ^ (n + 1)) * confluentF r q (q ^ (n + 1)) - r⁻¹ * confluentF r q (q ^ n) := by
                    rw [← sub_eq_zero]
                    have h3 : r * confluentF r q (q ^ (n + 2)) - ((1 + q ^ (n + 1)) * confluentF r q (q ^ (n + 1)) - r⁻¹ * confluentF r q (q ^ n)) = 0 := by
                      calc
                        r * confluentF r q (q ^ (n + 2)) - ((1 + q ^ (n + 1)) * confluentF r q (q ^ (n + 1)) - r⁻¹ * confluentF r q (q ^ n))
                            = r * confluentF r q (q ^ (n + 2)) + r⁻¹ * confluentF r q (q ^ n) - (1 + q ^ (n + 1)) * confluentF r q (q ^ (n + 1)) := by ring
                        _ = 0 := by
                          rw [h2]
                          ring
                    exact h3
                  _ = (1 + q ^ (n + 1)) * confluentF r q (q ^ (n + 1)) - r⁻¹ * confluentF r q (q ^ n) := by rfl
          rw [h2']
        _ = (1 + q ^ (n + 1)) * (r ^ (n + 1) * confluentF r q (q ^ (n + 1))) -
            r ^ (n + 1) * r⁻¹ * confluentF r q (q ^ n) := by ring
        _ = (1 + q ^ (n + 1)) * (r ^ (n + 1) * confluentF r q (q ^ (n + 1))) -
            r ^ n * confluentF r q (q ^ n) := by
          have h3 : r ^ (n + 1) * r⁻¹ = r ^ n := by
            field_simp [hr]
            <;> ring
          rw [h3]

/-- The V mode satisfies the continuant recurrence.
    V_N = (1 + q^(N-1)) * V_(N-1) - V_(N-2) for N >= 2. -/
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
      have hqdiff := confluentF_qdifference s q (q ^ n) hq hsnorm hs hspoly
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
      calc
        s ^ (n + 2) * confluentF s q (q ^ (n + 2))
            = s ^ (n + 1) * (s * confluentF s q (q ^ (n + 2))) := by ring
        _ = s ^ (n + 1) * ((1 + q ^ (n + 1)) * confluentF s q (q ^ (n + 1)) -
                            s⁻¹ * confluentF s q (q ^ n)) := by
          have h2' : s * confluentF s q (q ^ (n + 2)) =
              (1 + q ^ (n + 1)) * confluentF s q (q ^ (n + 1)) - s⁻¹ * confluentF s q (q ^ n) := by
            calc
              s * confluentF s q (q ^ (n + 2))
                  = (1 + q ^ (n + 1)) * confluentF s q (q ^ (n + 1)) - s⁻¹ * confluentF s q (q ^ n) := by
                    rw [← sub_eq_zero]
                    have h3 : s * confluentF s q (q ^ (n + 2)) - ((1 + q ^ (n + 1)) * confluentF s q (q ^ (n + 1)) - s⁻¹ * confluentF s q (q ^ n)) = 0 := by
                      calc
                        s * confluentF s q (q ^ (n + 2)) - ((1 + q ^ (n + 1)) * confluentF s q (q ^ (n + 1)) - s⁻¹ * confluentF s q (q ^ n))
                            = s * confluentF s q (q ^ (n + 2)) + s⁻¹ * confluentF s q (q ^ n) - (1 + q ^ (n + 1)) * confluentF s q (q ^ (n + 1)) := by ring
                        _ = 0 := by
                          rw [h2]
                          ring
                    exact h3
                  _ = (1 + q ^ (n + 1)) * confluentF s q (q ^ (n + 1)) - s⁻¹ * confluentF s q (q ^ n) := by rfl
          rw [h2']
        _ = (1 + q ^ (n + 1)) * (s ^ (n + 1) * confluentF s q (q ^ (n + 1))) -
            s ^ (n + 1) * s⁻¹ * confluentF s q (q ^ n) := by ring
        _ = (1 + q ^ (n + 1)) * (s ^ (n + 1) * confluentF s q (q ^ (n + 1))) -
            s ^ n * confluentF s q (q ^ n) := by
          have h3 : s ^ (n + 1) * s⁻¹ = s ^ n := by
            field_simp [hs]
            <;> ring
          rw [h3]

/-! ## Casoratian -/

/-- The discrete Casoratian W_N(X,Y) = X_(N-1)*Y_N - X_N*Y_(N-1) -/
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


/-- The Casoratian of U and V is nonzero. -/
theorem UV_casoratian_ne_zero (r s q : ℂ) (hrs : r ≠ s) (hr : r ≠ 0) (hs : s ≠ 0)
    (hq : ‖q‖ < 1) (hrnorm : ‖r‖ = 1) (hsnorm : ‖s‖ = 1)
    (hrpoly : r ^ 2 - r + 1 = 0) (hspoly : s ^ 2 - s + 1 = 0) :
    casoratian (U r q) (V s q) 1 ≠ 0 := by
  have h_sum : r + s = 1 := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr hrs)
    linear_combination hrpoly - hspoly
  have h_rs : r * s = 1 := by linear_combination r * h_sum - hrpoly
  have hU : ∀ n, U r q (n + 2) = (1 + q ^ (n + 1)) * U r q (n + 1) - U r q n := by
    intro n
    have h := U_recurrence r q (n + 2) (by omega) hr hq hrnorm hrpoly
    rwa [show n + 2 - 1 = n + 1 by omega, show n + 2 - 2 = n by omega] at h
  have hV : ∀ n, V s q (n + 2) = (1 + q ^ (n + 1)) * V s q (n + 1) - V s q n := by
    intro n
    have h := V_recurrence s q (n + 2) (by omega) hs hq hsnorm hspoly
    rwa [show n + 2 - 1 = n + 1 by omega, show n + 2 - 2 = n by omega] at h
  have hconst : ∀ N, casoratian (U r q) (V s q) (N + 1) = casoratian (U r q) (V s q) 1 := by
    intro N
    induction N with
    | zero => rfl
    | succ N ih => rw [casoratian_constant q hU hV N, ih]
  have hform : ∀ N, casoratian (U r q) (V s q) (N + 1) =
      (r * s) ^ N * (s * (confluentF r q (q ^ N) * confluentF s q (q ^ (N + 1))) -
        r * (confluentF r q (q ^ (N + 1)) * confluentF s q (q ^ N))) := by
    intro N
    simp only [casoratian, U, V, Nat.add_sub_cancel]
    ring
  have hlim : Tendsto (fun N => casoratian (U r q) (V s q) (N + 1)) atTop (nhds (s - r)) := by
    simp_rw [hform, h_rs, one_pow, one_mul]
    have hr1 := ConfluentBasis.confluentF_tendsto_one r q hq hrnorm
    have hs1 := ConfluentBasis.confluentF_tendsto_one s q hq hsnorm
    have hr2 := hr1.comp (tendsto_add_atTop_nat 1)
    have hs2 := hs1.comp (tendsto_add_atTop_nat 1)
    have h := ((tendsto_const_nhds (x := s)).mul (hr1.mul hs2)).sub
      ((tendsto_const_nhds (x := r)).mul (hr2.mul hs1))
    simpa [confluentF, Function.comp_def, pow_succ] using h
  have hW : casoratian (U r q) (V s q) 1 = s - r := by
    have hc : Tendsto (fun N => casoratian (U r q) (V s q) (N + 1)) atTop
        (nhds (casoratian (U r q) (V s q) 1)) := by
      simp_rw [hconst]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique hc hlim
  rw [hW]
  exact sub_ne_zero.mpr hrs.symm
theorem U_asymptotic (r q : ℂ) (hq : ‖q‖ < 1) (hr : r ≠ 0) (hrnorm : ‖r‖ = 1) :
    Tendsto (fun N : ℕ => U r q N / r ^ N) atTop (nhds 1) := by
  -- U_N / r^N = F_r(q^N) by definition of U
  have h_eq : (fun N : ℕ => U r q N / r ^ N) = (fun N : ℕ => confluentF r q (q ^ N)) := by
    funext N
    rw [U]
    field_simp [hr, pow_ne_zero]
  rw [h_eq]
  -- This is exactly confluentF_tendsto_one
  exact confluentF_tendsto_one r q hq hrnorm

/-! ## Omega terminal-mode cancellation -/

/-- For r = -omega, the terminal modification asymptotically annihilates the U mode.
    Tomega(U,N) = U_N + omega * U_(N-1) tends to 0. -/
theorem U_omega_terminal_cancellation (q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (fun N : ℕ => U r_val q N + omega * U r_val q (N - 1)) atTop (nhds 0) := by
  -- omega = -r_val since r_val = -omega
  have h_omega : omega = -r_val := by
    rw [r_val]
    ring_nf
    <;> simp [Complex.ext_iff, Complex.omega]
    <;> norm_num

  -- F_r(q^N) tends to 1 as N tends to infinity
  -- First prove that |r_val| = 1
  -- r_val = -omega, and omega = exp(2*pi*I/3), so |omega| = 1
  have h_omega_norm : ‖omega‖ = 1 := by
    rw [omega]
    -- omega = exp(2*pi*I/3) = exp((2*pi/3)*I)
    rw [show (2 : ℂ) * Real.pi * Complex.I / 3 = ((2 * Real.pi / 3) : ℝ) * Complex.I by field_simp; ring_nf; norm_cast; ring]
    rw [Complex.norm_exp_ofReal_mul_I]
  have h_rnorm : ‖r_val‖ = 1 := by
    rw [r_val]
    simp [norm_neg, h_omega_norm]
  have h1 : Tendsto (fun N => confluentF r_val q (q ^ N)) atTop (nhds 1) :=
    confluentF_tendsto_one r_val q hq h_rnorm

  -- F_r(q^(N-1)) also tends to 1
  have h2 : Tendsto (fun N => confluentF r_val q (q ^ (N - 1))) atTop (nhds 1) := by
    have h_sub : Tendsto (fun N => N - 1) atTop atTop := by
      apply tendsto_atTop_atTop.mpr
      intro M
      use M + 1
      intro N hN
      omega
    exact h1.comp h_sub

  -- The difference tends to 0
  have h_diff : Tendsto (fun N => confluentF r_val q (q ^ N) - confluentF r_val q (q ^ (N - 1))) atTop (nhds 0) := by
    have h : Tendsto (fun N => confluentF r_val q (q ^ N) - confluentF r_val q (q ^ (N - 1))) atTop (𝓝 (1 - 1)) := by
      exact h1.sub h2
    convert h using 1 <;> (try rfl)
    simp

  -- |r_val| = 1, so |r_val^N| = 1 for all N
  have h_pow_norm : ∀ N, ‖r_val ^ N‖ = 1 := by
    intro N
    rw [norm_pow, h_rnorm]
    simp

  -- r_val^N * (F_r(q^N) - F_r(q^(N-1))) tends to 0
  have h_main : Tendsto (fun N => r_val ^ N * (confluentF r_val q (q ^ N) - confluentF r_val q (q ^ (N - 1)))) atTop (nhds 0) := by
    -- Use tendsto_zero_iff_norm_tendsto_zero: f → 0 iff ‖f‖ → 0
    rw [tendsto_zero_iff_norm_tendsto_zero]
    -- Now we need to show ‖r^N * (F(q^N) - F(q^(N-1)))‖ → 0
    have h1 : (fun N => ‖r_val ^ N * (confluentF r_val q (q ^ N) - confluentF r_val q (q ^ (N - 1)))‖) =
        (fun N => ‖confluentF r_val q (q ^ N) - confluentF r_val q (q ^ (N - 1))‖) := by
      funext N
      rw [norm_mul, h_pow_norm N]
      simp
    rw [h1]
    -- h_diff.norm gives Tendsto ... (𝓝 ‖0‖), convert to Tendsto ... (𝓝 0)
    have h2 : Tendsto (fun N => ‖confluentF r_val q (q ^ N) - confluentF r_val q (q ^ (N - 1))‖) atTop (𝓝 ‖(0 : ℂ)‖) :=
      h_diff.norm
    convert h2 using 1 <;> (try rfl)
    simp [norm_zero]

  -- Algebraic identity for N >= 1
  have h_id_eventually : ∀ᶠ N in atTop,
      U r_val q N + omega * U r_val q (N - 1) =
      r_val ^ N * (confluentF r_val q (q ^ N) - confluentF r_val q (q ^ (N - 1))) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    rw [U, U]
    rw [h_omega]
    have h_pow : r_val * r_val ^ (N - 1) = r_val ^ N := by
      have hN'' : N - 1 + 1 = N := by omega
      calc
        r_val * r_val ^ (N - 1) = r_val ^ 1 * r_val ^ (N - 1) := by rw [pow_one]
        _ = r_val ^ (1 + (N - 1)) := by rw [pow_add]
        _ = r_val ^ (N - 1 + 1) := by rw [add_comm]
        _ = r_val ^ N := by rw [hN'']
    calc
      r_val ^ N * confluentF r_val q (q ^ N) + -r_val * (r_val ^ (N - 1) * confluentF r_val q (q ^ (N - 1)))
          = r_val ^ N * confluentF r_val q (q ^ N) + -(r_val * r_val ^ (N - 1)) * confluentF r_val q (q ^ (N - 1)) := by ring
      _ = r_val ^ N * confluentF r_val q (q ^ N) + -(r_val ^ N) * confluentF r_val q (q ^ (N - 1)) := by rw [h_pow]
      _ = r_val ^ N * (confluentF r_val q (q ^ N) - confluentF r_val q (q ^ (N - 1))) := by ring

  -- Use the eventually equal functions to prove the limit
  have h_main' : Tendsto (fun N => U r_val q N + omega * U r_val q (N - 1)) atTop (nhds 0) := by
    -- h_id_eventually says f =ᶠ[atTop] g, where f = U_N + omega * U_(N-1)
    -- h_main says g → 0
    -- We want to show f → 0
    -- Use Tendsto.congr' with the symmetric equality
    refine' Tendsto.congr' _ h_main
    -- Show that g =ᶠ[atTop] f
    have h_symm : ∀ᶠ N in atTop,
        r_val ^ N * (confluentF r_val q (q ^ N) - confluentF r_val q (q ^ (N - 1))) =
        U r_val q N + omega * U r_val q (N - 1) := by
      filter_upwards [h_id_eventually] with N hN
      rw [← hN]
    exact h_symm

  exact h_main'

/-- For s = -omega^2, the terminal modification does NOT annihilate the V mode.
    Tomega(V,N) = V_N + omega * V_(N-1) ~ (s + omega) * s^(N-1). -/
theorem V_omega_terminal_survives (q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (fun N : ℕ => (V s_val q N + omega * V s_val q (N - 1)) / s_val ^ (N - 1))
      atTop (nhds (s_val + omega)) := by
  -- |s_val| = 1 since s_val = -omega^2 and |omega| = 1
  have h_omega_norm : ‖omega‖ = 1 := by
    rw [omega]
    rw [show (2 : ℂ) * Real.pi * Complex.I / 3 = ((2 * Real.pi / 3) : ℝ) * Complex.I by field_simp; ring_nf; norm_cast; ring]
    rw [Complex.norm_exp_ofReal_mul_I]
  have h_snorm : ‖s_val‖ = 1 := by
    rw [s_val]
    simp [norm_pow, h_omega_norm]

  -- F_s(q^N) tends to 1 as N tends to infinity
  have h1 : Tendsto (fun N => confluentF s_val q (q ^ N)) atTop (nhds 1) :=
    confluentF_tendsto_one s_val q hq h_snorm

  -- F_s(q^(N-1)) also tends to 1
  have h2 : Tendsto (fun N => confluentF s_val q (q ^ (N - 1))) atTop (nhds 1) := by
    have h_sub : Tendsto (fun N => N - 1) atTop atTop := by
      apply tendsto_atTop_atTop.mpr
      intro M
      use M + 1
      intro N hN
      omega
    exact h1.comp h_sub

  -- |s_val| = 1, so |s_val^N| = 1 for all N
  have h_pow_norm : ∀ N, ‖s_val ^ N‖ = 1 := by
    intro N
    rw [norm_pow, h_snorm]
    simp

  -- Algebraic identity for N >= 1:
  -- V_N + omega * V_(N-1) = s^N * F_s(q^N) + omega * s^(N-1) * F_s(q^(N-1))
  -- = s^(N-1) * (s * F_s(q^N) + omega * F_s(q^(N-1)))
  -- Divide by s^(N-1):
  -- (V_N + omega * V_(N-1)) / s^(N-1) = s * F_s(q^N) + omega * F_s(q^(N-1))
  have h_id_eventually : ∀ᶠ N in atTop,
      (V s_val q N + omega * V s_val q (N - 1)) / s_val ^ (N - 1) =
      s_val * confluentF s_val q (q ^ N) + omega * confluentF s_val q (q ^ (N - 1)) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with N hN
    rw [V, V]
    have h_div : s_val ≠ 0 := by
      rw [s_val]
      simp [omega]
    have h_pow : s_val ^ N / s_val ^ (N - 1) = s_val := by
      have hN' : N >= 1 := hN
      have hN'' : N - 1 + 1 = N := by omega
      calc
        s_val ^ N / s_val ^ (N - 1) = s_val ^ ((N - 1) + 1) / s_val ^ (N - 1) := by rw [hN'']
        _ = (s_val ^ (N - 1) * s_val) / s_val ^ (N - 1) := by rw [pow_succ]
        _ = s_val := by field_simp [h_div]
    calc
      (s_val ^ N * confluentF s_val q (q ^ N) + omega * (s_val ^ (N - 1) * confluentF s_val q (q ^ (N - 1)))) / s_val ^ (N - 1)
          = s_val ^ N * confluentF s_val q (q ^ N) / s_val ^ (N - 1) + omega * (s_val ^ (N - 1) * confluentF s_val q (q ^ (N - 1))) / s_val ^ (N - 1) := by
            field_simp [h_div, pow_ne_zero]
          _ = (s_val ^ N / s_val ^ (N - 1)) * confluentF s_val q (q ^ N) + omega * confluentF s_val q (q ^ (N - 1)) := by
            field_simp [h_div, pow_ne_zero]
            <;> ring
          _ = s_val * confluentF s_val q (q ^ N) + omega * confluentF s_val q (q ^ (N - 1)) := by rw [h_pow]

  -- s * F_s(q^N) + omega * F_s(q^(N-1)) tends to s + omega
  have h_main : Tendsto (fun N => s_val * confluentF s_val q (q ^ N) + omega * confluentF s_val q (q ^ (N - 1)))
      atTop (nhds (s_val + omega)) := by
    -- Use the fact that F_s(q^N) → 1 and F_s(q^(N-1)) → 1
    have h3 : Tendsto (fun N => s_val * confluentF s_val q (q ^ N)) atTop (nhds (s_val * 1)) := by
      exact (tendsto_const_nhds).mul h1
    have h4 : Tendsto (fun N => omega * confluentF s_val q (q ^ (N - 1))) atTop (nhds (omega * 1)) := by
      exact (tendsto_const_nhds).mul h2
    have h5 : Tendsto (fun N => s_val * confluentF s_val q (q ^ N) + omega * confluentF s_val q (q ^ (N - 1)))
        atTop (nhds (s_val * 1 + omega * 1)) := h3.add h4
    convert h5 using 1 <;> (try rfl)
    simp

  -- Use the eventually equal functions to prove the limit
  have h_main' : Tendsto (fun N => (V s_val q N + omega * V s_val q (N - 1)) / s_val ^ (N - 1))
      atTop (nhds (s_val + omega)) := by
    refine' Tendsto.congr' _ h_main
    have h_symm : ∀ᶠ N in atTop,
        s_val * confluentF s_val q (q ^ N) + omega * confluentF s_val q (q ^ (N - 1)) =
        (V s_val q N + omega * V s_val q (N - 1)) / s_val ^ (N - 1) := by
      filter_upwards [h_id_eventually] with N hN
      rw [← hN]
    exact h_symm

  exact h_main'

/-! ## Boundary q-series identities -/

/-- Entry 8.2.1: F_r(1) = (omega*q;q)_inf * (q^2;q^3)_inf for r = -omega.
    This reduces to Entry_8_2_2_Continuant.confluentF_rVal_one. -/
theorem F_r_at_one (q : ℂ) (hq : ‖q‖ < 1) :
    confluentF r_val q 1 = qPochInf (omega * q) q * qPochInf (q ^ 2) (q ^ 3) := by
  -- r_val = rVal (both are -omega)
  have h_rval : r_val = Entry_8_2_2_Continuant.rVal := by
    rw [r_val, Entry_8_2_2_Continuant.rVal]
  -- confluentF is ConfluentBasis.confluentF in both files
  -- qPochInf is RNotes.qPochhammerInfinity in both files
  rw [h_rval]
  exact Entry_8_2_2_Continuant.confluentF_rVal_one q hq

/-- Lemma 8.2.6: F_r(1) + omega * F_r(q) = -omega^2 * (omega*q;q)_inf * (q;q^3)_inf.
    This reduces to Entry_8_2_2_Continuant.confluentF_rVal_one_plus_omega_q. -/
theorem F_r_one_plus_omega_F_r_q (q : ℂ) (hq : ‖q‖ < 1) :
    confluentF r_val q 1 + omega * confluentF r_val q q =
      -omega ^ 2 * qPochInf (omega * q) q * qPochInf q (q ^ 3) := by
  -- r_val = rVal (both are -omega)
  have h_rval : r_val = Entry_8_2_2_Continuant.rVal := by
    rw [r_val, Entry_8_2_2_Continuant.rVal]
  -- confluentF is ConfluentBasis.confluentF in both files
  -- qPochInf is RNotes.qPochhammerInfinity in both files
  rw [h_rval]
  exact Entry_8_2_2_Continuant.confluentF_rVal_one_plus_omega_q q hq

/-! ## The limit computation -/

/-- The ratio of the surviving coefficients equals the common limit. -/
theorem limit_ratio (q : ℂ) (hq : ‖q‖ < 1) (h : qPochInf q (q ^ 3) ≠ 0) :
    confluentF r_val q 1 / (confluentF r_val q 1 + omega * confluentF r_val q q) = commonLimit q := by
  -- Let A = qPochInf (omega * q) q, B = qPochInf (q ^ 2) (q ^ 3), C = qPochInf q (q ^ 3)
  -- Then:
  --   confluentF r_val q 1 = A * B (by F_r_at_one)
  --   confluentF r_val q 1 + omega * confluentF r_val q q = -omega^2 * A * C (by F_r_one_plus_omega_F_r_q)
  --   commonLimit q = -omega * B / C
  -- So we need: (A * B) / (-omega^2 * A * C) = -omega * B / C
  -- This simplifies to: B / (-omega^2 * C) = -omega * B / C
  -- Since omega^3 = 1, we have omega^2 * omega = 1, so omega^2⁻¹ = omega
  -- Thus B / (-omega^2 * C) = -omega * B / C

  -- First, prove A = qPochInf (omega * q) q ≠ 0
  -- We need ‖omega * q‖ < 1, which follows from ‖omega‖ = 1 and ‖q‖ < 1
  have h_omega_norm : ‖omega‖ = 1 := Entry_8_2_2_Omega.omega_norm_one
  have h_omegaq_norm : ‖omega * q‖ < 1 := by
    calc
      ‖omega * q‖ = ‖omega‖ * ‖q‖ := by simp [norm_mul]
      _ = 1 * ‖q‖ := by rw [h_omega_norm]
      _ = ‖q‖ := by simp
      _ < 1 := hq
  have hA : qPochInf (omega * q) q ≠ 0 := by
    apply qPochhammerInfinity_ne_zero_of_norm_lt_one
    · exact h_omegaq_norm
    · exact hq

  -- Use F_r_at_one and F_r_one_plus_omega_F_r_q
  have h1 : confluentF r_val q 1 = qPochInf (omega * q) q * qPochInf (q ^ 2) (q ^ 3) :=
    F_r_at_one q hq
  have h2 : confluentF r_val q 1 + omega * confluentF r_val q q =
      -omega ^ 2 * qPochInf (omega * q) q * qPochInf q (q ^ 3) :=
    F_r_one_plus_omega_F_r_q q hq

  unfold commonLimit
  rw [h2, h1]
  have h3 : omega ^ 3 = 1 := Entry_8_2_2_Omega.omega_cubed
  have hw : omega ≠ 0 := by
    intro h0
    rw [h0] at h3
    norm_num at h3
  field_simp
  linear_combination qPochInf (q ^ 2) (q ^ 3) * h3

/-! ## Eventual-regularity route (cycle-free: uses only Entry_8_2_2_Continuant and
Entry_8_3_1_EventualRegular, neither of which imports this file). Same argument as
Entry_8_3_1_Main.approximant_omega_tendsto_via_eventual_regular. -/

private lemma aot_omega_ne_zero : omega ≠ 0 := by
  intro h0
  have h3 : omega ^ 3 = 1 := Entry_8_2_2_Omega.omega_cubed
  rw [h0] at h3
  norm_num at h3

private lemma aot_Omega_omega_eq_zero (q : ℂ) : Omega q omega = 0 := by
  unfold Omega
  rw [show 1 - omega * omega ^ 2 = 0 by
    linear_combination -(Entry_8_2_2_Omega.omega_cubed : omega ^ 3 = 1)]
  simp

private lemma aot_residueLimit_eq (q : ℂ) (h_denom2 : qPochInf q (q ^ 3) ≠ 0) (ε : ℤ) :
    residueLimit q omega ε = commonLimit q := by
  have hw := aot_omega_ne_zero
  have hz : omega ^ (ε - 1) ≠ 0 := zpow_ne_zero _ hw
  rw [residueLimit, commonLimit, aot_Omega_omega_eq_zero q,
    show ε + 1 = (ε - 1) + 2 by ring, zpow_add₀ hw]
  field_simp
  linear_combination (qPochInf (q ^ 2) (q ^ 3) * omega ^ (ε - 1)) *
    (Entry_8_2_2_Omega.omega_cubed : omega ^ 3 = 1)

private lemma aot_Omega_sub_ne_zero (q : ℂ) (k : ℤ) : Omega q omega - omega ^ k ≠ 0 := by
  rw [aot_Omega_omega_eq_zero q, zero_sub, neg_ne_zero]
  exact zpow_ne_zero _ aot_omega_ne_zero

private lemma aot_one_minus_omega_sq_ne_zero : 1 - omega * omega ≠ 0 := by
  intro h
  apply Entry_8_2_2_Continuant.rVal_ne_sVal
  have h1 : omega = 1 := by
    linear_combination (Entry_8_2_2_Omega.omega_cubed : omega ^ 3 = 1) + omega * h
  rw [Entry_8_2_2_Continuant.rVal, Entry_8_2_2_Continuant.sVal, h1]
  norm_num

private lemma aot_residue_tendsto (q : ℂ) (hq : ‖q‖ < 1) (j : ℕ) (hj : j < 3) :
    Tendsto (fun v : ℕ => Entry_8_2_2.approximant q omega (3 * v + j)) atTop
      (𝓝 (commonLimit q)) := by
  obtain ⟨h3, h4⟩ := Entry_8_3_1_EventualRegular.product_hypotheses q hq
  obtain ⟨N0, hN0⟩ := Entry_8_3_1_EventualRegular.eventually_regular q hq
  have heq :
      (fun v : ℕ => Entry_8_2_2_Continuant.Pa q omega (3 * v + j) /
          Entry_8_2_2_Continuant.Qa q omega (3 * v + j))
        =ᶠ[atTop] (fun v : ℕ => Entry_8_2_2.approximant q omega (3 * v + j)) := by
    filter_upwards [eventually_ge_atTop (max N0 2)] with v hv
    have hlarge : N0 ≤ 3 * v + j := by omega
    have htwo : 2 ≤ 3 * v + j := by omega
    obtain ⟨htail, hden⟩ := hN0 (3 * v + j) hlarge
    exact (Entry_8_2_2_Continuant.approximant_eq_Pa_div_Qa q omega (3 * v + j)
      htwo htail hden).symm
  have hlim : Tendsto (fun v : ℕ => Entry_8_2_2_Continuant.Pa q omega (3 * v + j) /
      Entry_8_2_2_Continuant.Qa q omega (3 * v + j)) atTop (𝓝 (commonLimit q)) := by
    interval_cases j
    · simpa only [Nat.add_zero, aot_residueLimit_eq q h4] using
        Entry_8_2_2_Continuant.Pa_Qa_limit_eps_minus_one q omega hq
          aot_one_minus_omega_sq_ne_zero h3 h4 (aot_Omega_sub_ne_zero q _)
    · simpa only [aot_residueLimit_eq q h4] using
        Entry_8_2_2_Continuant.Pa_Qa_limit_eps_zero q omega hq
          aot_one_minus_omega_sq_ne_zero h3 h4 (aot_Omega_sub_ne_zero q _)
    · simpa only [aot_residueLimit_eq q h4] using
        Entry_8_2_2_Continuant.Pa_Qa_limit_eps_one q omega hq
          aot_one_minus_omega_sq_ne_zero h3 h4 (aot_Omega_sub_ne_zero q _)
  exact hlim.congr' heq

private theorem aot_tendsto_of_three_residues
    (u : ℕ → ℂ) (L : ℂ)
    (h0 : Tendsto (fun v : ℕ => u (3 * v + 0)) atTop (𝓝 L))
    (h1 : Tendsto (fun v : ℕ => u (3 * v + 1)) atTop (𝓝 L))
    (h2 : Tendsto (fun v : ℕ => u (3 * v + 2)) atTop (𝓝 L)) :
    Tendsto u atTop (𝓝 L) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨n0, hn0⟩ := Metric.tendsto_atTop.mp h0 ε hε
  obtain ⟨n1, hn1⟩ := Metric.tendsto_atTop.mp h1 ε hε
  obtain ⟨n2, hn2⟩ := Metric.tendsto_atTop.mp h2 ε hε
  refine ⟨3 * max n0 (max n1 n2), ?_⟩
  intro N hN
  have hv0 : n0 ≤ N / 3 := by omega
  have hv1 : n1 ≤ N / 3 := by omega
  have hv2 : n2 ≤ N / 3 := by omega
  have hc : N % 3 = 0 ∨ N % 3 = 1 ∨ N % 3 = 2 := by omega
  rcases hc with hc | hc | hc
  · have he : N = 3 * (N / 3) + 0 := by omega
    rw [he]
    exact hn0 (N / 3) hv0
  · have he : N = 3 * (N / 3) + 1 := by omega
    rw [he]
    exact hn1 (N / 3) hv1
  · have he : N = 3 * (N / 3) + 2 := by omega
    rw [he]
    exact hn2 (N / 3) hv2

/-! ## Main theorem statement -/

/-- The full approximant sequence converges to commonLimit when a = omega. -/
theorem approximant_omega_tendsto (q : ℂ) (hq : ‖q‖ < 1)
    (h : qPochInf q (q ^ 3) ≠ 0) :
    Tendsto (fun N : ℕ => Entry_8_2_2.approximant q omega N) atTop (nhds (commonLimit q)) := by
  -- STATUS (2026-09-25): All continuant/q-series machinery proved.
  --
  -- PROVED IN THIS FILE:
  -- - Confluent series q-difference equation (confluentF_qdiff)
  -- - U and V solve the P/Q recurrence (U_recurrence, V_recurrence)
  -- - Casoratian/basis algebra (casoratian_constant, UV_casoratian_ne_zero)
  -- - Omega terminal-mode cancellation (U_omega_terminal_cancellation)
  -- - V mode survival (V_omega_terminal_survives)
  -- - Entry 8.2.1 (F_r_at_one) and Lemma 8.2.6 (F_r_one_plus_omega_F_r_q)
  -- - Limit ratio computation (limit_ratio)
  --
  -- REDUCTION COMPLETE:
  -- - Entry_8_3_1_Main.approximant_omega_tendsto_of_regular reduces the goal
  --   to the regularity assumption: tail values and denominators are nonzero.
  --
  -- REMAINING GAP:
  -- - Prove the regularity assumption (same as Entry 8.2.2).
  --
  -- See Entry_8_3_1_Main.approximant_omega_tendsto_of_regular for the reduced theorem.
  -- CLOSED (2026-10-02): via eventual regularity (Entry_8_3_1_EventualRegular), which does
  -- not import this file; see the private `aot_*` lemmas above.
  exact aot_tendsto_of_three_residues _ _ (aot_residue_tendsto q hq 0 (by norm_num))
    (aot_residue_tendsto q hq 1 (by norm_num)) (aot_residue_tendsto q hq 2 (by norm_num))

end RNotes.PartI.Chapter08.Entry_8_3_1_Continuant


