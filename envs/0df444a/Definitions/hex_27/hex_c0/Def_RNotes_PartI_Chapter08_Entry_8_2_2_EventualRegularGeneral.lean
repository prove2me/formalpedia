-- Prove2me | Definitions.hex_27.hex_c0.Def_RNotes_PartI_Chapter08_Entry_8_2_2_EventualRegularGeneral
-- name    : RNotes_PartI_Chapter08_Entry_8_2_2_EventualRegularGeneral
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T23:48:12.363974+00:00
-- url     : https://prove2.me/theorems/27c0184e-c351-5c3a-bf6c-9865a6139e08
-- title:
--   Lost Notebook formalization support module PartI.Chapter08.Entry_8_2_2_EventualRegularGeneral
-- statement:
--   Support module `RNotes.PartI.Chapter08.Entry_8_2_2_EventualRegularGeneral` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 18 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter08.Entry_8_2_2_EventualRegularGeneral of the rnote repository at 10f18208.

import Definitions.hex_c8.hex_8b.Def_RNotes_PartI_Chapter08_Entry_8_2_2_Continuant
import Definitions.hex_9f.hex_15.Def_RNotes_PartI_Chapter08_Entry_8_3_1_EventualRegular
import Definitions.hex_96.hex_ea.Def_RNotes_PartI_Chapter08_Entry_8_2_2_Omega
import Definitions.hex_2b.hex_31.Def_RNotes_PartI_Chapter08_Entry_8_2_2_TRC_TerminalRowSmallJ

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Entry 8.2.2: Eventual regularity for general a

This file proves eventual regularity for general a (not just a = omega).
The route follows ChatGPT Q8416 §4:

1. Define terminalRow (the two-mode generalization of the omega row)
2. Prove terminalRow_recurrence, terminalRow_at_m, terminalRow_terminal, terminalRow_outer
3. Prove terminalRow_eventually_ne (the key two-mode internal-row theorem)
4. Prove Qa_eventually_ne from existing machinery
5. Handle the q = 0 endpoint
6. Assemble eventually_regular_general

The three Omega exclusions are exactly what's needed for the outer denominator
nonvanishing. Internal-row nonvanishing is independent of Omega when q ≠ 0.
-/

namespace RNotes.PartI.Chapter08.Entry_8_2_2_EventualRegularGeneral

open Filter Topology
open RNotes.PartI.Chapter08.Entry_8_2_2
open RNotes.PartI.Chapter08.Entry_8_2_2_Continuant
open RNotes.PartI.Chapter08.Entry_8_3_1_EventualRegular
open scoped BigOperators

/-! ## The terminal row (two-mode generalization) -/

/-- The terminal row for general a.

This is the unscaled generalization of the omega row. At a = omega,
it reduces to the existing row definition (up to scaling).

terminalRow q a m j = U(rVal, j) * Vt(q,a,m+1) - V(sVal, j) * Ut(q,a,m+1)

where Ut and Vt are the terminal modifications:
  Ut(q,a,N) = U(rVal, N) + a * U(rVal, N-1)
  Vt(q,a,N) = V(sVal, N) + a * V(sVal, N-1)
-/
noncomputable def terminalRow (q a : ℂ) (m j : ℕ) : ℂ :=
  U rVal q j * Vt q a (m + 1) - V sVal q j * Ut q a (m + 1)

/-! ## Terminal row identities -/

/-- The terminal row satisfies the continuant recurrence in j. -/
theorem terminalRow_recurrence
    (q a : ℂ) (hq : ‖q‖ < 1) (m j : ℕ) :
    terminalRow q a m (j + 2) =
      (1 + q ^ (j + 1)) * terminalRow q a m (j + 1) -
        terminalRow q a m j := by
  unfold terminalRow
  rw [U_recurrence_all rVal q rVal_ne_zero hq rVal_norm_one rVal_poly j,
      V_recurrence_all sVal q sVal_ne_zero hq sVal_norm_one sVal_poly j]
  ring

/-- At j = m, the terminal row equals the Casoratian value sVal - rVal. -/
theorem terminalRow_at_m
    (q a : ℂ) (hq : ‖q‖ < 1) (m : ℕ) :
    terminalRow q a m m = sVal - rVal := by
  unfold terminalRow Ut Vt
  -- Simplify (m + 1 - 1) to m
  simp [Nat.add_sub_cancel]
  -- terminalRow q a m m = U(rVal, m) * Vt(q,a,m+1) - V(sVal, m) * Ut(q,a,m+1)
  --                   = U(rVal, m) * (V(sVal, m+1) + a * V(sVal, m))
  --                   - V(sVal, m) * (U(rVal, m+1) + a * U(rVal, m))
  --                   = U(rVal, m) * V(sVal, m+1) + a * U(rVal, m) * V(sVal, m)
  --                   - V(sVal, m) * U(rVal, m+1) - a * V(sVal, m) * U(rVal, m)
  --                   = U(rVal, m) * V(sVal, m+1) - V(sVal, m) * U(rVal, m+1)
  --                   = casoratian(U, V)(m+1)
  --                   = UV_casoratian q = sVal - rVal
  have h1 : U rVal q m * (V sVal q (m + 1) + a * V sVal q m) -
            V sVal q m * (U rVal q (m + 1) + a * U rVal q m) =
        U rVal q m * V sVal q (m + 1) - V sVal q m * U rVal q (m + 1) := by
    ring
  rw [h1]
  -- Now we have U(rVal, m) * V(sVal, m+1) - V(sVal, m) * U(rVal, m+1)
  -- This is casoratian(U, V)(m+1) = UV_casoratian q
  -- casoratian X Y N = X (N-1) * Y N - X N * Y (N-1)
  -- So casoratian (U rVal q) (V sVal q) (m+1) = U(rVal, m) * V(sVal, m+1) - U(rVal, m+1) * V(sVal, m)
  have h2 : U rVal q m * V sVal q (m + 1) - V sVal q m * U rVal q (m + 1) =
      U rVal q m * V sVal q (m + 1) - U rVal q (m + 1) * V sVal q m := by
    ring
  rw [h2]
  have h3 : U rVal q m * V sVal q (m + 1) - U rVal q (m + 1) * V sVal q m =
      casoratian (U rVal q) (V sVal q) (m + 1) := by
    unfold casoratian
    simp [Nat.add_sub_cancel]
  rw [h3]
  -- The Casoratian is constant, so casoratian(U, V)(m+1) = casoratian(U, V)(1) = UV_casoratian q
  have h4 : casoratian (U rVal q) (V sVal q) (m + 1) = UV_casoratian q := by
    simp [UV_casoratian]
    -- Use UV_casoratian_constant to show casoratian is constant
    have h_const : ∀ N, casoratian (U rVal q) (V sVal q) (N + 1) = casoratian (U rVal q) (V sVal q) 1 := by
      intro N
      induction N with
      | zero => rfl
      | succ N ih =>
        change casoratian (U rVal q) (V sVal q) (N + 2) = _
        rw [UV_casoratian_constant q hq N, ih]
    rw [h_const m]
  rw [h4]
  -- UV_casoratian q = sVal - rVal
  rw [UV_casoratian_eq q hq]

/-- At j = m+1, the terminal row equals -a times the value at j = m. -/
theorem terminalRow_terminal
    (q a : ℂ) (hq : ‖q‖ < 1) (m : ℕ) :
    terminalRow q a m (m + 1) = -a * terminalRow q a m m := by
  unfold terminalRow Ut Vt
  -- terminalRow q a m (m+1) = U(rVal, m+1) * Vt(q,a,m+1) - V(sVal, m+1) * Ut(q,a,m+1)
  --                         = U(rVal, m+1) * (V(sVal, m+1) + a * V(sVal, m))
  --                         - V(sVal, m+1) * (U(rVal, m+1) + a * U(rVal, m))
  -- Simplify to: -a * (U(rVal, m) * V(sVal, m+1) - V(sVal, m) * U(rVal, m+1))
  have h1 : U rVal q (m + 1) * (V sVal q (m + 1) + a * V sVal q (m + 1 - 1)) -
            V sVal q (m + 1) * (U rVal q (m + 1) + a * U rVal q (m + 1 - 1)) =
        -a * (U rVal q m * V sVal q (m + 1) - V sVal q m * U rVal q (m + 1)) := by
    simp only [Nat.add_sub_cancel]
    ring
  rw [h1]
  -- Now show that (U(rVal, m) * V(sVal, m+1) - V(sVal, m) * U(rVal, m+1))
  -- equals terminalRow q a m m
  have h2 : terminalRow q a m m =
        U rVal q m * V sVal q (m + 1) - V sVal q m * U rVal q (m + 1) := by
    unfold terminalRow Ut Vt
    simp only [Nat.add_sub_cancel]
    ring
  rw [←h2]
  unfold terminalRow Ut Vt at *
  simp only [Nat.add_sub_cancel]

/-- The outer denominator equals (sVal - rVal) * Qa. -/
theorem terminalRow_outer
    (q a : ℂ) (hq : ‖q‖ < 1) (m : ℕ) :
    terminalRow q a m 0 - terminalRow q a m 1 =
      (sVal - rVal) * Qa q a (m + 1) := by
  rw [Qa_basis_UV q a hq (m + 1)]
  unfold terminalRow Ut Vt
  have hD : sVal - rVal ≠ 0 :=
    sub_ne_zero.mpr (Ne.symm rVal_ne_sVal)
  field_simp [hD] <;> ring

/-! ## The key two-mode internal-row theorem -/

/--
The terminal row is eventually nonzero, uniformly in positions j ≤ m.

This is the two-mode generalization of the omega proof. No Omega hypothesis
is needed here; the proof uses the U/V asymptotics and the nonzero Casoratian.
-/
theorem terminalRow_eventually_ne
    (q a : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    ∀ᶠ m : ℕ in atTop,
      ∀ j : ℕ, j ≤ m → terminalRow q a m j ≠ 0 := by
  -- Proved in the cycle-free copy of the downstream terminal-row chain
  -- (`Entry_8_2_2_TRC_*`), whose `terminalRow` has the identical body.
  exact RNotes.PartI.Chapter08.Entry_8_2_2_TRC_TerminalRowSmallJ.terminalRow_eventually_ne'
    q a hq hq0

/-! ## Outer denominator nonvanishing -/

/--
Qa is eventually nonzero under the three Omega exclusions.

This extracts the eventual nonvanishing from the existing
Pa_Qa_limit_eps_* proofs using UtVt_ratio_3v_add and den_eq_alg.
-/
theorem Qa_eventually_ne
    (q a : ℂ) (hq : ‖q‖ < 1)
    (h1 : 1 - a * omega ≠ 0)
    (hA : qPochInf (omega * q) q ≠ 0)
    (hC : qPochInf q (q ^ 3) ≠ 0)
    (hm1 : Omega q a - omega ^ ((-1 : ℤ) - 1) ≠ 0)
    (h0  : Omega q a - omega ^ ((0 : ℤ) - 1) ≠ 0)
    (h1' : Omega q a - omega ^ ((1 : ℤ) - 1) ≠ 0) :
    ∀ᶠ N : ℕ in atTop, Qa q a N ≠ 0 := by
  have hω3 : omega ^ 3 = 1 :=
    Entry_8_2_2_Omega.omega_cubed
  have hω : omega ≠ 0 := by
    intro hz
    rw [hz] at hω3
    norm_num at hω3

  -- The numerator product (q^2;q^3)_∞ is also automatically nonzero.
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq
      (by norm_num : (2 : ℕ) ≠ 0)
  have hq3 : ‖q ^ 3‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq
      (by norm_num : (3 : ℕ) ≠ 0)
  have hB : qPochInf (q ^ 2) (q ^ 3) ≠ 0 := by
    change RNotes.qPochhammerInfinity (q ^ 2) (q ^ 3) ≠ 0
    exact RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one
      (q ^ 2) (q ^ 3) hq2 hq3

  -- Normalize the two negative powers of omega occurring in the
  -- denominator exclusions.
  have hpow_m2 : omega ^ ((-1 : ℤ) - 1) = omega := by
    rw [show ((-1 : ℤ) - 1) = -2 by norm_num,
      zpow_neg, zpow_ofNat]
    exact inv_eq_of_mul_eq_one_right
      (by
        rw [← pow_succ]
        exact hω3)

  have hpow_m1 : omega ^ ((0 : ℤ) - 1) = omega ^ 2 := by
    rw [show ((0 : ℤ) - 1) = -1 by norm_num, zpow_neg_one]
    exact inv_eq_of_mul_eq_one_right
      (by
        rw [← pow_succ']
        exact hω3)

  -- Nonzero numerator factors for the three residue limits.
  -- eps = -1: numerator is Omega - 1, supplied by h1'.
  have hnum_m1 :
      Omega q a - omega ^ ((-1 : ℤ) + 1) ≠ 0 := by
    have hn : omega ^ ((-1 : ℤ) + 1) = 1 := by
      norm_num
    have hp : omega ^ ((1 : ℤ) - 1) = 1 := by
      norm_num
    rw [hn]
    rw [hp] at h1'
    exact h1'

  -- eps = 0: numerator is Omega - omega, supplied by hm1.
  have hnum0 :
      Omega q a - omega ^ ((0 : ℤ) + 1) ≠ 0 := by
    have hn : omega ^ ((0 : ℤ) + 1) = omega := by
      rw [show ((0 : ℤ) + 1) = 1 by norm_num, zpow_one]
    rw [hn]
    rw [hpow_m2] at hm1
    exact hm1

  -- eps = 1: numerator is Omega - omega^2, supplied by h0.
  have hnum1 :
      Omega q a - omega ^ ((1 : ℤ) + 1) ≠ 0 := by
    have hn : omega ^ ((1 : ℤ) + 1) = omega ^ 2 := by
      rw [show ((1 : ℤ) + 1) = 2 by norm_num, zpow_ofNat]
    rw [hn]
    rw [hpow_m1] at h0
    exact h0

  -- Each residue-class quotient has a nonzero limit.
  have hLm1 : residueLimit q a (-1) ≠ 0 := by
    unfold residueLimit
    exact div_ne_zero
      (mul_ne_zero
        (div_ne_zero
          (mul_ne_zero
            (neg_ne_zero.mpr (pow_ne_zero 2 hω))
            hnum_m1)
          hm1)
        hB)
      hC

  have hL0 : residueLimit q a 0 ≠ 0 := by
    unfold residueLimit
    exact div_ne_zero
      (mul_ne_zero
        (div_ne_zero
          (mul_ne_zero
            (neg_ne_zero.mpr (pow_ne_zero 2 hω))
            hnum0)
          h0)
        hB)
      hC

  have hL1 : residueLimit q a 1 ≠ 0 := by
    unfold residueLimit
    exact div_ne_zero
      (mul_ne_zero
        (div_ne_zero
          (mul_ne_zero
            (neg_ne_zero.mpr (pow_ne_zero 2 hω))
            hnum1)
          h1')
        hB)
      hC

  -- The existing Pa/Qa limit theorems now say that each quotient
  -- is eventually nonzero.
  have hquot_m1 :
      ∀ᶠ v : ℕ in atTop,
        Pa q a (3 * v) / Qa q a (3 * v) ≠ 0 :=
    (Pa_Qa_limit_eps_minus_one
      q a hq h1 hA hC hm1).eventually_ne hLm1

  have hquot0 :
      ∀ᶠ v : ℕ in atTop,
        Pa q a (3 * v + 1) / Qa q a (3 * v + 1) ≠ 0 :=
    (Pa_Qa_limit_eps_zero
      q a hq h1 hA hC h0).eventually_ne hL0

  have hquot1 :
      ∀ᶠ v : ℕ in atTop,
        Pa q a (3 * v + 2) / Qa q a (3 * v + 2) ≠ 0 :=
    (Pa_Qa_limit_eps_one
      q a hq h1 hA hC h1').eventually_ne hL1

  -- If Qa vanished, the corresponding quotient would be zero
  -- (Lean's field division is totalized).
  have hQa_m1 :
      ∀ᶠ v : ℕ in atTop, Qa q a (3 * v) ≠ 0 := by
    filter_upwards [hquot_m1] with v hv hzero
    apply hv
    simp [hzero]

  have hQa0 :
      ∀ᶠ v : ℕ in atTop, Qa q a (3 * v + 1) ≠ 0 := by
    filter_upwards [hquot0] with v hv hzero
    apply hv
    simp [hzero]

  have hQa1 :
      ∀ᶠ v : ℕ in atTop, Qa q a (3 * v + 2) ≠ 0 := by
    filter_upwards [hquot1] with v hv hzero
    apply hv
    simp [hzero]

  -- Recombine the three residue classes.
  obtain ⟨n0, hn0⟩ := Filter.eventually_atTop.mp hQa_m1
  obtain ⟨n1, hn1⟩ := Filter.eventually_atTop.mp hQa0
  obtain ⟨n2, hn2⟩ := Filter.eventually_atTop.mp hQa1

  apply Filter.eventually_atTop.mpr
  refine ⟨3 * max n0 (max n1 n2), ?_⟩
  intro N hN

  have hv0 : n0 ≤ N / 3 := by omega
  have hv1 : n1 ≤ N / 3 := by omega
  have hv2 : n2 ≤ N / 3 := by omega

  have hc : N % 3 = 0 ∨ N % 3 = 1 ∨ N % 3 = 2 := by
    omega
  rcases hc with hc | hc | hc
  · have he : N = 3 * (N / 3) := by
      omega
    rw [he]
    exact hn0 (N / 3) hv0
  · have he : N = 3 * (N / 3) + 1 := by
      omega
    rw [he]
    exact hn1 (N / 3) hv1
  · have he : N = 3 * (N / 3) + 2 := by
      omega
    rw [he]
    exact hn2 (N / 3) hv2

/-! ## The q = 0 endpoint -/

/-- At q = 0, qPochInf 0 0 simplifies to 1. -/
lemma qPochInf_at_zero : qPochInf 0 0 = 1 := by
  simp [qPochInf]

/-- At q = 0, Omega simplifies to (1 - a*omega^2)/(1 - a*omega). -/
lemma Omega_zero (a : ℂ) :
    Omega 0 a = (1 - a * omega ^ 2) / (1 - a * omega) := by
  simp [Omega, qPochInf]

/-- At q = 0, a = 0 is excluded by the epsilon = 1 hypothesis. -/
lemma a_ne_zero_of_Omega_exclusions (a : ℂ)
    (h1 : Omega 0 a - omega ^ ((1 : ℤ) - 1) ≠ 0) :
    a ≠ 0 := by
  intro ha
  rw [ha] at h1
  simp_all [Omega, qPochInf, zpow_ofNat]

/-- omega⁻¹ = omega^2 since omega^3 = 1. -/
lemma omega_inv_eq_sq : omega⁻¹ = omega ^ 2 := by
  have : omega * omega ^ 2 = 1 := by
    calc
      omega * omega ^ 2 = omega ^ 3 := by ring_nf
      _ = 1 := by rw [Entry_8_2_2_Omega.omega_cubed]
  rw [inv_eq_of_mul_eq_one_right this]

/-- 1 + omega ≠ 0. -/
lemma one_plus_omega_ne_zero : 1 + omega ≠ 0 := by
  intro h
  simp [Complex.ext_iff, omega, Complex.exp_re, Complex.exp_im] at h
  -- h : 1 + Real.cos (2 * Real.pi / 3) = 0 ∧ Real.sin (2 * Real.pi / 3) = 0
  -- Real.cos (2 * Real.pi / 3) = -1/2, so 1 + (-1/2) = 1/2 ≠ 0
  have : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring]
    rw [Real.cos_sub, Real.cos_pi_div_three]
    norm_num
  have : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show (2 * Real.pi / 3 : ℝ) = Real.pi - Real.pi / 3 by ring]
    rw [Real.sin_sub, Real.sin_pi, Real.cos_pi_div_three, Real.sin_pi_div_three]
    norm_num
  simp_all

/-- (1 + omega^2)/(1 + omega) = omega^2. -/
lemma omega_identity : (1 + omega ^ 2) / (1 + omega) = omega ^ 2 := by
  field_simp [one_plus_omega_ne_zero]
  rw [mul_add]
  rw [show omega^2 * omega = omega^3 by ring]
  rw [Entry_8_2_2_Omega.omega_cubed]
  ring

/-- At q = 0, a = -1 is excluded by the epsilon = 0 hypothesis. -/
lemma a_ne_neg_one_of_Omega_exclusions (a : ℂ)
    (h0 : Omega 0 a - omega ^ ((0 : ℤ) - 1) ≠ 0) :
    a ≠ -1 := by
  intro ha
  rw [ha] at h0
  simp_all [Omega, qPochInf, omega_identity, omega_inv_eq_sq]

/-- At q = 0 with a ≠ 0, -1, the tail is 3-periodic and nonzero. -/
lemma tail_zero_periodic
    (a : ℂ) (ha0 : a ≠ 0) (ham1 : a ≠ -1) (n k : ℕ) (hk : k ≥ 1) :
    tail 0 a n k =
      if n % 3 = 0 then 1 + a
      else if n % 3 = 1 then a / (1 + a)
      else -1 / a := by
  have ha1 : (1 : ℂ) + a ≠ 0 := by
    intro h
    apply ham1
    linear_combination h

  have hstep0 :
      (1 : ℂ) - 1 / (1 + a) = a / (1 + a) := by
    field_simp [ha1]
    <;> ring

  have hstep1 :
      (1 : ℂ) - 1 / (a / (1 + a)) = -1 / a := by
    rw [one_div_div]
    field_simp [ha0]
    <;> ring

  have hstep2 :
      (1 : ℂ) - 1 / ((-1 : ℂ) / a) = 1 + a := by
    rw [one_div_div]
    field_simp [ha0]
    <;> ring

  induction n generalizing k with
  | zero =>
      simp [tail, zero_pow (by omega : k ≠ 0)]
  | succ n ih =>
      rw [tail, ih (k + 1) (by omega),
        zero_pow (by omega : k ≠ 0), add_zero]

      have hmod :
          n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by
        omega
      rcases hmod with h0 | h1 | h2
      · have hs : (Nat.succ n) % 3 = 1 := by
          omega
        simpa [h0, hs] using hstep0
      · have hs : (Nat.succ n) % 3 = 2 := by
          omega
        simpa [h1, hs] using hstep1
      · have hs : (Nat.succ n) % 3 = 0 := by
          omega
        simpa [h2, hs] using hstep2

/-- At q = 0 with a ≠ 0, -1, regularity holds for all N ≥ 2. -/
theorem eventually_regular_zero
    (a : ℂ) (ha0 : a ≠ 0) (ham1 : a ≠ -1) :
    ∃ N0 : ℕ, ∀ N ≥ N0, RegularAt 0 a N := by
  have ha1 : (1 : ℂ) + a ≠ 0 := by
    intro h
    apply ham1
    linear_combination h

  have hv0 : (1 : ℂ) + a ≠ 0 :=
    ha1

  have hv1 : a / (1 + a) ≠ 0 :=
    div_ne_zero ha0 ha1

  have hv2 : (-1 : ℂ) / a ≠ 0 :=
    div_ne_zero (by norm_num) ha0

  have hstep0 :
      (1 : ℂ) - 1 / (1 + a) = a / (1 + a) := by
    field_simp [ha1]
    <;> ring

  have hstep1 :
      (1 : ℂ) - 1 / (a / (1 + a)) = -1 / a := by
    rw [one_div_div]
    field_simp [ha0]
    <;> ring

  have hstep2 :
      (1 : ℂ) - 1 / ((-1 : ℂ) / a) = 1 + a := by
    rw [one_div_div]
    field_simp [ha0]
    <;> ring

  have hs0 : (1 : ℂ) - 1 / (1 + a) ≠ 0 := by
    rw [hstep0]
    exact hv1

  have hs1 : (1 : ℂ) - 1 / (a / (1 + a)) ≠ 0 := by
    rw [hstep1]
    exact hv2

  have hs2 : (1 : ℂ) - 1 / ((-1 : ℂ) / a) ≠ 0 := by
    rw [hstep2]
    exact hv0

  refine ⟨2, ?_⟩
  intro N hN
  constructor
  · intro n hn
    have hk : 1 ≤ N - 1 - n := by
      omega
    rw [tail_zero_periodic a ha0 ham1 n (N - 1 - n) hk]

    have hmod :
        n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by
      omega
    rcases hmod with h0 | h1 | h2
    · simpa [h0] using hv0
    · simpa [h1] using hv1
    · simpa [h2] using hv2

  · rw [tail_zero_periodic a ha0 ham1 (N - 2) 1 (by omega)]

    have hmod :
        (N - 2) % 3 = 0 ∨
          (N - 2) % 3 = 1 ∨
          (N - 2) % 3 = 2 := by
      omega
    rcases hmod with h0 | h1 | h2
    · simpa [h0] using hs0
    · simpa [h1] using hs1
    · simpa [h2] using hs2

/-! ## The sharper regularity helper -/

/--
Regularity from a row that satisfies the recurrence and terminal conditions.
This version only requires nonvanishing at indices j ≤ m.
-/
theorem regular_of_row_le
    (q a : ℂ) (m : ℕ) (hm : 1 ≤ m) (Y : ℕ → ℂ)
    (hY : ∀ j : ℕ, j ≤ m → Y j ≠ 0)
    (hrec : ∀ j : ℕ,
      Y (j + 2) =
        (1 + q ^ (j + 1)) * Y (j + 1) - Y j)
    (hterminal : Y (m + 1) = -a * Y m)
    (houter : Y 0 - Y 1 ≠ 0) :
    RegularAt q a (m + 1) := by
  have htail : ∀ n k : ℕ, 1 ≤ k → k + n = m →
      tail q a n k = Y (k - 1) / Y k := by
    intro n
    induction n with
    | zero =>
        intro k hk hkm
        have hkeq : k = m := by omega
        subst k
        have hs := hrec (m - 1)
        rw [show m - 1 + 2 = m + 1 by omega,
          show m - 1 + 1 = m by omega, hterminal] at hs
        dsimp only [tail]
        apply (eq_div_iff (hY m (by omega))).mpr
        linear_combination -hs
    | succ n ih =>
        intro k hk hkm
        have hn := ih (k + 1) (by omega) (by omega)
        have hs := hrec (k - 1)
        rw [show k - 1 + 2 = k + 1 by omega,
          show k - 1 + 1 = k by omega] at hs
        rw [tail, hn]
        simp only [Nat.add_sub_cancel, one_div_div]
        field_simp [hY k (by omega)]
        <;> linear_combination -hs
  constructor
  · intro n hn
    have hk : 1 ≤ m - n := by omega
    have hkn : (m - n) + n = m := by omega
    have ht := htail n (m - n) hk hkn
    have ht' : tail q a n (m + 1 - 1 - n) =
        Y (m - n - 1) / Y (m - n) := by
      simpa only [Nat.add_sub_cancel] using ht
    rw [ht']
    exact div_ne_zero
      (hY (m - n - 1) (by omega))
      (hY (m - n) (by omega))
  · have ht : tail q a (m + 1 - 2) 1 = Y 0 / Y 1 := by
      simpa using htail (m + 1 - 2) 1 (by omega) (by omega)
    rw [ht]
    intro hz
    have he : (1 : ℂ) = Y 1 / Y 0 := by
      simpa only [one_div_div] using sub_eq_zero.mp hz
    have he' : Y 0 = Y 1 := by
      simpa only [one_mul] using
        (eq_div_iff (hY 0 (by omega))).mp he
    exact houter (sub_eq_zero.mpr he')

/-! ## Assembly: eventual regularity for general a -/

/--
Eventual regularity for general a under the Entry 8.2.2 hypotheses.

This is the main theorem that feeds into entry_8_2_2_of_eventually_regular.
-/
theorem eventually_regular_general
    (q a : ℂ)
    (hq : ‖q‖ < 1)
    (haω : 1 - a * omega ≠ 0)
    (hA : qPochInf (omega * q) q ≠ 0)
    (hC : qPochInf q (q ^ 3) ≠ 0)
    (hm1 : Omega q a - omega ^ ((-1 : ℤ) - 1) ≠ 0)
    (h0  : Omega q a - omega ^ ((0 : ℤ) - 1) ≠ 0)
    (hp1 : Omega q a - omega ^ ((1 : ℤ) - 1) ≠ 0) :
    ∃ N0 : ℕ, ∀ N ≥ N0, RegularAt q a N := by
  by_cases hq0 : q = 0
  · -- q = 0 case
    subst q
    have ha0 : a ≠ 0 :=
      a_ne_zero_of_Omega_exclusions a hp1
    have ham1 : a ≠ -1 :=
      a_ne_neg_one_of_Omega_exclusions a h0
    exact eventually_regular_zero a ha0 ham1
  · -- q ≠ 0 case
    have hinner := terminalRow_eventually_ne q a hq hq0
    have hQa := Qa_eventually_ne q a hq haω hA hC hm1 h0 hp1

    obtain ⟨M1, hM1⟩ := Filter.eventually_atTop.mp hinner
    obtain ⟨M2, hM2⟩ := Filter.eventually_atTop.mp hQa

    refine ⟨max (max (M1 + 1) M2) 2, ?_⟩
    intro N hN
    let m := N - 1
    have hm : 1 ≤ m := by
      dsimp only [m]
      omega
    have hm1 : M1 ≤ m := by
      dsimp only [m]
      omega
    have hNm2 : M2 ≤ m + 1 := by
      dsimp only [m]
      omega

    have hrows :
        ∀ j : ℕ, j ≤ m →
          terminalRow q a m j ≠ 0 :=
      hM1 m hm1

    have hQa : Qa q a (m + 1) ≠ 0 :=
      hM2 (m + 1) hNm2

    have houter :
        terminalRow q a m 0 -
          terminalRow q a m 1 ≠ 0 := by
      rw [terminalRow_outer q a hq m]
      exact mul_ne_zero
        (sub_ne_zero.mpr (Ne.symm rVal_ne_sVal))
        hQa

    have hterm := terminalRow_terminal q a hq m

    have hreg :=
      regular_of_row_le q a m hm
        (terminalRow q a m)
        hrows
        (terminalRow_recurrence q a hq m)
        hterm
        houter

    simpa only [m, show N - 1 + 1 = N by omega] using hreg

end RNotes.PartI.Chapter08.Entry_8_2_2_EventualRegularGeneral


