-- Prove2me | Definitions.hex_b8.hex_9e.Def_RNotes_PartII_Chapter06_Entry_6_3_7_SearsAugmentation
-- name    : RNotes_PartII_Chapter06_Entry_6_3_7_SearsAugmentation
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T22:26:17.954636+00:00
-- url     : https://prove2.me/theorems/b89e3754-66ea-5399-9ac2-928d1e1b83a4
-- title:
--   Lost Notebook formalization support module PartII.Chapter06.Entry_6_3_7_SearsAugmentation
-- statement:
--   Support module `RNotes.PartII.Chapter06.Entry_6_3_7_SearsAugmentation` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 35 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter06.Entry_6_3_7_SearsAugmentation of the rnote repository at 0e5db5df.

import Definitions.hex_60.hex_1f.Def_RNotes_PartII_Chapter01_StandardHeine
import Definitions.hex_2d.hex_f3.Def_RNotes_PartII_Chapter01_QGauss
import Definitions.hex_55.hex_e8.Def_RNotes_PartII_Chapter03_RamanujanOnePsiOne
import Definitions.hex_37.hex_03.Def_RNotes_Foundation_AnalyticQPochhammer
import Definitions.hex_3f.hex_77.Def_RNotes_Foundation_FiniteAnalyticQPochhammer
import Definitions.hex_78.hex_3c.Def_RNotesQseries_Chapter03

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Sears augmentation: two-term seed and Heine instances

This file develops the augmentation machinery for proving the Sears three-term
connection formula. The route is:

1. Two-term 2phi1 seed from Heine + Ramanujan 1psi1 (§2-9 of Q8245)
2. Product-tail form of the seed (§10)
3. Cauchy q-difference augmentation (§11-17)
4. Generic three-term 3phi2 identity (§18)
5. Specialization to Sears-base variables (§19-23)
6. Continuation from seed domain to full regular domain (§24-30)

The key insight: the old `searsConnectionTerm` with `‖beta/f‖ < 1` is a dead kernel.
The actual seed uses `‖f/beta‖ < 1`, and continuation reaches the full domain.
-/

namespace RNotes.PartII.Chapter06.Entry_6_3_7_SearsAugmentation

open RNotes
open RNotes.PartII.Chapter01
open RNotes.PartII.Chapter03
open Upstream
open RNotesQseries
open Filter
open scoped Topology

/-! ## Notation and temporary parameters -/

/-- The two-term seed series Sb(a,b,c).

This is a 2phi1 series with specific parameter choices designed so that
Heine's transformation gives a clean 1phi1 form.

Sb(a,b,c) = sum_n (b;Q)_n (a/c;Q)_n / (Q;Q)_n (Q*b/c;Q)_n * Q^n

Convergence requires |a/c| < 1 and |Q| < 1.
-/
noncomputable def Sb (a b c Q : ℂ) : ℂ :=
  ∑' n, (finiteQPoch b Q n * finiteQPoch (a / c) Q n) /
        (finiteQPoch Q Q n * finiteQPoch (Q * b / c) Q n) * Q ^ n

/-- The two-term seed series Sc(a,b,c).

Sc(a,b,c) = sum_n (c;Q)_n (a/b;Q)_n / (Q;Q)_n (Q*c/b;Q)_n * Q^n

Convergence requires |c| < 1 and |Q| < 1.
-/
noncomputable def Sc (a b c Q : ℂ) : ℂ :=
  ∑' n, (finiteQPoch c Q n * finiteQPoch (a / b) Q n) /
        (finiteQPoch Q Q n * finiteQPoch (Q * c / b) Q n) * Q ^ n

/-! ## Section 3: First Heine instance -/

/--
First Heine transformation instance for Sb.

Apply StandardHeine.transformation_extended with:
- alpha = b
- betaH = a/c
- gamma = Q*b/c
- q = Q
- t = Q

This gives:
Sb(a,b,c) = Hb(a,b,c) * Ub(a,b,c)

where:
Hb = P(a/c) * P(b*Q) / (P(Q*b/c) * P(Q))
Ub = 1phi1(Q*b/a; b*Q; Q, a/c)

The convergence requirement is |a/c| < 1.
-/
noncomputable def Hb (a b c Q : ℂ) : ℂ :=
  qPochhammerInfinity (a / c) Q * qPochhammerInfinity (b * Q) Q /
  (qPochhammerInfinity (Q * b / c) Q * qPochhammerInfinity Q Q)

/-- The 1phi1 series from the first Heine transformation.

Ub(a,b,c) = sum_n (Q*b/a;Q)_n / (b*Q;Q)_n * (a/c)^n
-/
noncomputable def Ub (a b c Q : ℂ) : ℂ :=
  ∑' n, finiteQPoch (Q * b / a) Q n / finiteQPoch (b * Q) Q n * (a / c) ^ n

/--
First Heine instance: Sb = Hb * Ub.

This uses StandardHeine.transformation_crossMultiplied with parameters:
- leftSeries a = b (Sb's first upper parameter)
- leftSeries b = a/c (Sb's second upper parameter)
- leftSeries c = Q*b/c (Sb's lower parameter)
- q = Q
- t = Q

The transformation gives:
P(Q*b/c) * P(Q) * Sb = P(a/c) * P(b*Q) * rightSeries

where rightSeries = sum_n (Q*b/a;Q)_n / (b*Q;Q)_n * (a/c)^n = Ub.
-/
theorem Sb_eq_Hb_Ub
    (a b c Q : ℂ)
    (hQ : ‖Q‖ < 1)
    (hQ_nz : Q ≠ 0)
    (ha_c : ‖a / c‖ < 1)
    (hb_nz : b ≠ 0)
    (hc_nz : c ≠ 0)
    (ha_nz : a ≠ 0)
    (hden : ∀ n, finiteQPoch (Q * b / c) Q n ≠ 0)
    (hden2 : ∀ n, finiteQPoch (b * Q) Q n ≠ 0) :
    Sb a b c Q = Hb a b c Q * Ub a b c Q := by
  -- MASTER 2026-09-26
  have hH := StandardHeine.transformation_crossMultiplied b (a / c) (Q * b / c) Q Q
    hQ ha_c (div_ne_zero ha_nz hc_nz) hQ hden hden2
  have hQQ : ∀ n, finiteQPoch Q Q n ≠ 0 :=
    fun n => finiteQPoch_ne_zero_of_norm_lt_one Q Q hQ hQ n
  have hleft : Sb a b c Q = StandardHeine.leftSeries b (a / c) (Q * b / c) Q Q := rfl
  have hright : StandardHeine.rightSeries b (a / c) (Q * b / c) Q Q = Ub a b c Q := by
    unfold StandardHeine.rightSeries Ub
    refine tsum_congr fun n => ?_
    unfold StandardHeine.rightTerm
    rw [show Q * b / c / (a / c) = Q * b / a by field_simp]
    have h1 := hQQ n
    have h2 := hden2 n
    field_simp
  have hP1 : qPochhammerInfinity (Q * b / c) Q ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_finiteQPoch _ _ hQ hden
  have hP2 : qPochhammerInfinity Q Q ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_finiteQPoch _ _ hQ hQQ
  rw [hleft, ← hright]
  unfold Hb
  rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero hP1 hP2)]
  linear_combination hH
/-! ## Section 4: Second Heine instance -/

/--
Second Heine transformation instance for Sc.

Apply StandardHeine with:
- alpha = a/b
- betaH = c
- gamma = Q*c/b
- q = Q
- t = Q

This gives:
Sc(a,b,c) = Hc(a,b,c) * Uc(a,b,c)

where:
Hc = P(c) * P(a*Q/b) / (P(Q*c/b) * P(Q))
Uc = 1phi1(Q/b; a*Q/b; Q, c)

The convergence requirement is |c| < 1.
-/
noncomputable def Hc (a b c Q : ℂ) : ℂ :=
  qPochhammerInfinity c Q * qPochhammerInfinity (a * Q / b) Q /
  (qPochhammerInfinity (Q * c / b) Q * qPochhammerInfinity Q Q)

/-- The 1phi1 series from the second Heine transformation.

Uc(a,b,c) = sum_n (Q/b;Q)_n / (a*Q/b;Q)_n * c^n
-/
noncomputable def Uc (a b c Q : ℂ) : ℂ :=
  ∑' n, finiteQPoch (Q / b) Q n / finiteQPoch (a * Q / b) Q n * c ^ n

/--
Second Heine instance: Sc = Hc * Uc.

This uses StandardHeine.transformation_crossMultiplied with parameters:
- leftSeries a = a/b (Sc's second upper parameter)
- leftSeries b = c (Sc's first upper parameter)
- leftSeries c = Q*c/b (Sc's lower parameter)
- q = Q
- t = Q

The transformation gives:
P(Q*c/b) * P(Q) * Sc = P(c) * P(a*Q/b) * rightSeries

where rightSeries = sum_n (Q/b;Q)_n / (a*Q/b;Q)_n * c^n = Uc.
-/
theorem Sc_eq_Hc_Uc
    (a b c Q : ℂ)
    (hQ : ‖Q‖ < 1)
    (hc : ‖c‖ < 1)
    (hb_nz : b ≠ 0)
    (ha_nz : a ≠ 0)
    (hc_nz : c ≠ 0)
    (hden : ∀ n, finiteQPoch (Q * c / b) Q n ≠ 0)
    (hden2 : ∀ n, finiteQPoch (a * Q / b) Q n ≠ 0) :
    Sc a b c Q = Hc a b c Q * Uc a b c Q := by
  -- MASTER 2026-09-26: same pattern as Sb_eq_Hb_Ub
  have hH := StandardHeine.transformation_crossMultiplied (a / b) c (Q * c / b) Q Q
    hQ hc hc_nz hQ hden (by
      intro n
      have h_div : a / b * Q = a * Q / b := by field_simp
      rw [h_div]
      exact hden2 n)
  have hQQ : ∀ n, finiteQPoch Q Q n ≠ 0 :=
    fun n => finiteQPoch_ne_zero_of_norm_lt_one Q Q hQ hQ n
  have hleft : Sc a b c Q = StandardHeine.leftSeries (a / b) c (Q * c / b) Q Q := by
    unfold Sc StandardHeine.leftSeries StandardHeine.leftTerm
    congr
    ext n
    ring
  have hright : StandardHeine.rightSeries (a / b) c (Q * c / b) Q Q = Uc a b c Q := by
    unfold StandardHeine.rightSeries Uc
    refine tsum_congr fun n => ?_
    unfold StandardHeine.rightTerm
    rw [show Q * c / b / c = Q / b by field_simp [hc_nz]]
    have h1 := hQQ n
    have h2 := hden2 n
    field_simp
  have hP1 : qPochhammerInfinity (Q * c / b) Q ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_finiteQPoch _ _ hQ hden
  have hP2 : qPochhammerInfinity Q Q ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_finiteQPoch _ _ hQ hQQ
  rw [hleft, ← hright]
  unfold Hc
  -- The goal is: P(Q*c/b) * P(Q) * Hc * Uc = P(c) * P(a*Q/b) * Uc
  -- After unfolding Hc: P(Q*c/b) * P(Q) * (P(c) * P(a*Q/b) / (P(Q*c/b) * P(Q))) * Uc = P(c) * P(a*Q/b) * Uc
  -- Simplify: P(c) * P(a*Q/b) * Uc = P(c) * P(a*Q/b) * Uc
  -- But hH gives: P(Q*c/b) * P(Q) * leftSeries = P(c) * P(a/b*Q) * rightSeries
  -- We need P(a/b*Q) = P(a*Q/b)
  have h_div : a / b * Q = a * Q / b := by field_simp
  have hP_eq : qPochhammerInfinity (a / b * Q) Q = qPochhammerInfinity (a * Q / b) Q := by rw [h_div]
  rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero hP1 hP2)]
  rw [hP_eq] at hH
  linear_combination hH

/-! ## Section 2: The two-term seed equation (2.2) -/

/--
The two-term seed equation (2.2) from Q8245.

Sb + P(a/c)*P(c/b)*P(b) / (P(b/c)*P(a/b)*P(c)) * Sc = P(a)*P(c/b) / (P(c)*P(a/b))

This is proved using:
1. First Heine instance: Sb = Hb * Ub
2. Second Heine instance: Sc = Hc * Uc
3. Ramanujan 1psi1: Ub + Npsi = product formula
4. NEG identity: Npsi = c*(b-1)/(b-a) * Uc
5. Algebraic simplification using P(x) = (1-x) * P(x*Q)

Convergence requirements:
- |Q| < 1
- |a/c| < 1
- |c| < 1
- |a| < 1 (for q-Gauss, since |a| = |a/c| * |c|)
-/
theorem twoPhiOneSeed
    (a b c Q : ℂ)
    (hQ : ‖Q‖ < 1)
    (hQ_nz : Q ≠ 0)
    (ha_c : ‖a / c‖ < 1)
    (hc : ‖c‖ < 1)
    (ha : ‖a‖ < 1)
    (hcb : ‖c / b‖ < 1)
    (hab : ‖a / b‖ < 1)
    (hb_nz : b ≠ 0)
    (hc_nz : c ≠ 0)
    (ha_nz : a ≠ 0)
    (hden : ∀ n, finiteQPoch (Q * b / c) Q n ≠ 0)
    (hden2 : ∀ n, finiteQPoch (Q * c / b) Q n ≠ 0)
    (hden3 : ∀ n, finiteQPoch (b * Q) Q n ≠ 0)
    (hden4 : ∀ n, finiteQPoch (a * Q / b) Q n ≠ 0)
    (hden5 : ∀ n, finiteQPoch (Q / b) Q n ≠ 0)
    (hden6 : ∀ n, finiteQPoch (Q * b / a) Q n ≠ 0)
    (hden7 : ∀ n, finiteQPoch (a / b) Q n ≠ 0)
    (hab_nz : a ≠ b) :
    Sb a b c Q +
      (qPochhammerInfinity (a / c) Q * qPochhammerInfinity (c / b) Q * qPochhammerInfinity b Q) /
      (qPochhammerInfinity (b / c) Q * qPochhammerInfinity (a / b) Q * qPochhammerInfinity c Q) *
      Sc a b c Q
    =
      (qPochhammerInfinity a Q * qPochhammerInfinity (c / b) Q) /
      (qPochhammerInfinity c Q * qPochhammerInfinity (a / b) Q) := by
  -- Step 1: Set up Ramanujan 1psi1 parameters
  let Apsi : ℂ := Q * b / a
  let Bpsi : ℂ := b * Q
  let zpsi : ℂ := a / c

  -- Step 2: Check the Domain conditions for Ramanujan 1psi1
  have hzpsi_lt_one : ‖zpsi‖ < 1 := by
    dsimp [zpsi]
    exact ha_c
  have hB_div_Az_lt_one : ‖Bpsi / (Apsi * zpsi)‖ < 1 := by
    dsimp [Apsi, Bpsi, zpsi]
    have h : (b * Q) / ((Q * b / a) * (a / c)) = c := by
      field_simp [ha_nz, hb_nz, hc_nz]
      <;> ring
    rw [h]
    exact hc
  have hApsi_nz : Apsi ≠ 0 := by
    dsimp [Apsi]
    intro h
    have : Q * b / a = 0 := by exact h
    field_simp [ha_nz, hb_nz, hQ_nz] at this
    <;> simp_all
  have hBpsi_nz : Bpsi ≠ 0 := by
    dsimp [Bpsi]
    exact mul_ne_zero hb_nz hQ_nz
  have hzpsi_nz : zpsi ≠ 0 := by
    dsimp [zpsi]
    exact div_ne_zero ha_nz hc_nz

  -- Denominator admissible conditions
  have hden_Bpsi : ∀ n, finiteQPoch Bpsi Q n ≠ 0 := by
    intro n
    dsimp [Bpsi]
    exact hden3 n
  have hden_Q_div_Apsi : ∀ n, finiteQPoch (Q / Apsi) Q n ≠ 0 := by
    intro n
    dsimp [Apsi]
    have h_div : Q / (Q * b / a) = a / b := by field_simp [ha_nz, hb_nz]
    rw [h_div]
    exact hden7 n

  -- Build the Domain and DenominatorAdmissible instances
  have hDomain : RamanujanOnePsiOne.Domain Apsi Bpsi Q zpsi := by
    unfold RamanujanOnePsiOne.Domain
    exact ⟨hQ, hzpsi_lt_one, hB_div_Az_lt_one, hApsi_nz, hBpsi_nz, hQ_nz, hzpsi_nz⟩
  have hDenomAdm : RamanujanOnePsiOne.DenominatorAdmissible Apsi Bpsi Q := by
    unfold RamanujanOnePsiOne.DenominatorAdmissible
    exact ⟨hden_Bpsi, hden_Q_div_Apsi⟩

  -- Use Ramanujan 1psi1: positiveSeries + negativeSeries = productValue
  have h1psi1 := RamanujanOnePsiOne.onePsiOne hDomain hDenomAdm

  -- Step 3: Show Ub = positiveSeries
  have hUb_eq_positive : Ub a b c Q = RamanujanOnePsiOne.positiveSeries Apsi Bpsi Q zpsi := by
    dsimp [Ub, Apsi, Bpsi, zpsi, RamanujanOnePsiOne.positiveSeries]
    congr

  -- Step 4: NEG identity: negativeSeries = c*(b-1)/(b-a) * Uc
  -- First prove the head shift lemma (locally)
  -- (a;q)_(n+1) = (1-a) * (a*q;q)_n
  have headShift : ∀ (x : ℂ) (n : ℕ), finiteQPoch x Q (n + 1) = (1 - x) * finiteQPoch (x * Q) Q n := by
    intro x n
    induction n with
    | zero =>
      simp [finiteQPoch]
      <;> ring
    | succ n ih =>
      simp_all [finiteQPoch, pow_succ, mul_assoc, mul_comm, mul_left_comm]
      <;> ring_nf
      <;> simp_all [finiteQPoch]
      <;> ring_nf

  have hNEG : RamanujanOnePsiOne.negativeSeries Apsi Bpsi Q zpsi = c * (b - 1) / (b - a) * Uc a b c Q := by
    -- First compute the RHS in terms of the sum
    have h_rhs : c * (b - 1) / (b - a) * Uc a b c Q =
        (1 - 1 / b) / (1 - a / b) * c * (∑' m, finiteQPoch (Q / b) Q m / finiteQPoch (a * Q / b) Q m * c ^ m) := by
      dsimp [Uc]
      -- Simplify (b-1)/(b-a) = (1-1/b)/(1-a/b)
      have h6 : (1 - 1 / b) / (1 - a / b) = (b - 1) / (b - a) := by
        field_simp [hb_nz, hab_nz]
        <;> ring_nf
      rw [h6]
      ring_nf
    rw [h_rhs]
    -- Now we need to show: negativeSeries = (1-1/b)/(1-a/b) * c * (∑' m, finiteQPoch (Q/b) Q m / finiteQPoch (a*Q/b) Q m * c^m)
    -- Prove term-wise equality
    have h_term : ∀ m, RamanujanOnePsiOne.negativeTerm Apsi Bpsi Q zpsi m =
        (1 - 1 / b) / (1 - a / b) * c * (finiteQPoch (Q / b) Q m / finiteQPoch (a * Q / b) Q m * c ^ m) := by
      intro m
      dsimp [RamanujanOnePsiOne.negativeTerm, Apsi, Bpsi, zpsi]
      -- Simplify the parameters
      have h1 : Q / (b * Q) = 1 / b := by field_simp [hb_nz, hQ_nz]
      have h2 : Q / (Q * b / a) = a / b := by field_simp [ha_nz, hb_nz, hQ_nz]
      have h3 : (b * Q) / ((Q * b / a) * (a / c)) = c := by field_simp [ha_nz, hb_nz, hc_nz]
      rw [h1, h2, h3]
      -- Now use headShift
      have h_num := headShift (1 / b) m
      have h_den := headShift (a / b) m
      calc
        finiteQPoch (1 / b) Q (m + 1) / finiteQPoch (a / b) Q (m + 1) * c ^ (m + 1)
          = ((1 - 1 / b) * finiteQPoch (1 / b * Q) Q m) / ((1 - a / b) * finiteQPoch (a / b * Q) Q m) * c ^ (m + 1) := by
            rw [h_num, h_den]
          _ = ((1 - 1 / b) * finiteQPoch (Q / b) Q m) / ((1 - a / b) * finiteQPoch (a * Q / b) Q m) * c ^ (m + 1) := by
            rw [show 1 / b * Q = Q / b by ring, show a / b * Q = a * Q / b by ring]
          _ = (1 - 1 / b) / (1 - a / b) * (finiteQPoch (Q / b) Q m / finiteQPoch (a * Q / b) Q m) * c ^ (m + 1) := by
            field_simp [hb_nz]
            <;> ring_nf
          _ = (1 - 1 / b) / (1 - a / b) * (finiteQPoch (Q / b) Q m / finiteQPoch (a * Q / b) Q m) * c * c ^ m := by
            rw [pow_succ]
            <;> ring_nf
          _ = (1 - 1 / b) / (1 - a / b) * c * (finiteQPoch (Q / b) Q m / finiteQPoch (a * Q / b) Q m * c ^ m) := by
            ring_nf
    -- Now apply term-wise equality to the sum
    dsimp [RamanujanOnePsiOne.negativeSeries]
    -- Use tsum_congr to apply term-wise equality
    rw [show (∑' m, RamanujanOnePsiOne.negativeTerm Apsi Bpsi Q zpsi m) =
        ∑' m, (1 - 1 / b) / (1 - a / b) * c * (finiteQPoch (Q / b) Q m / finiteQPoch (a * Q / b) Q m * c ^ m) by
      congr
      funext m
      exact h_term m]
    -- Factor out (1-1/b)/(1-a/b) * c
    rw [← tsum_mul_left]

  -- Step 5: Substitute into 1psi1
  have h1psi1_subst : Ub a b c Q + c * (b - 1) / (b - a) * Uc a b c Q =
      RamanujanOnePsiOne.productValue Apsi Bpsi Q zpsi := by
    calc
      Ub a b c Q + c * (b - 1) / (b - a) * Uc a b c Q
        = RamanujanOnePsiOne.positiveSeries Apsi Bpsi Q zpsi + RamanujanOnePsiOne.negativeSeries Apsi Bpsi Q zpsi := by
          rw [hUb_eq_positive, hNEG]
        _ = RamanujanOnePsiOne.productValue Apsi Bpsi Q zpsi := by
          exact h1psi1

  -- Step 6: Express in terms of Sb and Sc
  have hP_ac_nz : qPochhammerInfinity (a / c) Q ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one (a / c) Q ha_c hQ
  have hP_bQ_nz : qPochhammerInfinity (b * Q) Q ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_finiteQPoch (b * Q) Q hQ hden3
  have hP_Qbc_nz : qPochhammerInfinity (Q * b / c) Q ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_finiteQPoch (Q * b / c) Q hQ hden
  have hP_Q_nz : qPochhammerInfinity Q Q ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one Q Q hQ hQ
  have hP_c_nz : qPochhammerInfinity c Q ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one c Q hc hQ
  have hP_aQb_nz : qPochhammerInfinity (a * Q / b) Q ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_finiteQPoch (a * Q / b) Q hQ hden4
  have hP_Qcb_nz : qPochhammerInfinity (Q * c / b) Q ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_finiteQPoch (Q * c / b) Q hQ hden2

  have hHb_nz : Hb a b c Q ≠ 0 := by
    unfold Hb
    apply div_ne_zero
    · apply mul_ne_zero <;> assumption
    · apply mul_ne_zero <;> assumption
  have hHc_nz : Hc a b c Q ≠ 0 := by
    unfold Hc
    apply div_ne_zero
    · apply mul_ne_zero <;> assumption
    · apply mul_ne_zero <;> assumption

  have hUb_eq : Ub a b c Q = Sb a b c Q / Hb a b c Q := by
    have h := Sb_eq_Hb_Ub a b c Q hQ hQ_nz ha_c hb_nz hc_nz ha_nz hden hden3
    rw [h]
    field_simp [hHb_nz]
  have hUc_eq : Uc a b c Q = Sc a b c Q / Hc a b c Q := by
    have h := Sc_eq_Hc_Uc a b c Q hQ hc hb_nz ha_nz hc_nz hden2 hden4
    rw [h]
    field_simp [hHc_nz]

  have h1psi1_Sb_Sc : Sb a b c Q / Hb a b c Q + c * (b - 1) / (b - a) * (Sc a b c Q / Hc a b c Q) =
      RamanujanOnePsiOne.productValue Apsi Bpsi Q zpsi := by
    rw [hUb_eq, hUc_eq] at h1psi1_subst
    exact h1psi1_subst

  have h1psi1_scaled : Sb a b c Q + Hb a b c Q * c * (b - 1) / (b - a) / Hc a b c Q * Sc a b c Q =
      Hb a b c Q * RamanujanOnePsiOne.productValue Apsi Bpsi Q zpsi := by
    calc
      Sb a b c Q + Hb a b c Q * c * (b - 1) / (b - a) / Hc a b c Q * Sc a b c Q
        = Hb a b c Q * (Sb a b c Q / Hb a b c Q + c * (b - 1) / (b - a) * (Sc a b c Q / Hc a b c Q)) := by
          field_simp [hHb_nz, hHc_nz]
          <;> ring
        _ = Hb a b c Q * RamanujanOnePsiOne.productValue Apsi Bpsi Q zpsi := by
          rw [h1psi1_Sb_Sc]

  -- Step 7: P-shift algebra to complete the proof
  -- We need to show:
  -- (1) Hb * c*(b-1)/(b-a) / Hc = P(a/c)*P(c/b)*P(b) / (P(b/c)*P(a/b)*P(c))
  -- (2) Hb * productValue = P(a)*P(c/b) / (P(c)*P(a/b))

  -- P-shift identity: P(x) = (1-x) * P(x*Q)
  -- Use qPochhammerInfinity_eq_finite_mul_shift with n=1:
  -- P(x) = finiteQPoch x Q 1 * P(x*Q) = (1-x) * P(x*Q)
  have P_shift : ∀ (x : ℂ), qPochhammerInfinity x Q = (1 - x) * qPochhammerInfinity (x * Q) Q := by
    intro x
    rw [qPochhammerInfinity_eq_finite_mul_shift x Q hQ 1]
    simp [finiteQPoch, pow_one, mul_one]
    <;> ring_nf

  -- For (1): Show Hb * c*(b-1)/(b-a) / Hc = P(a/c)*P(c/b)*P(b) / (P(b/c)*P(a/b)*P(c))
  have hcoeff_eq : Hb a b c Q * c * (b - 1) / (b - a) / Hc a b c Q =
      qPochhammerInfinity (a / c) Q * qPochhammerInfinity (c / b) Q * qPochhammerInfinity b Q /
      (qPochhammerInfinity (b / c) Q * qPochhammerInfinity (a / b) Q * qPochhammerInfinity c Q) := by
    -- MASTER 2026-09-26 (VERIFIED)
    have hbc : b ≠ c := by
      intro h; rw [h, div_self hc_nz, norm_one] at hcb; exact lt_irrefl _ hcb
    have hba : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab_nz)
    have hcb' : c - b ≠ 0 := sub_ne_zero.mpr (Ne.symm hbc)
    have e1 := P_shift b
    have e2 := P_shift (c / b)
    have e3 := P_shift (b / c)
    have e4 := P_shift (a / b)
    rw [show c / b * Q = Q * c / b by ring] at e2
    rw [show b / c * Q = Q * b / c by ring] at e3
    rw [show a / b * Q = a * Q / b by ring] at e4
    have n1 : qPochhammerInfinity (b * Q) Q ≠ 0 := qPochhammerInfinity_ne_zero_of_finiteQPoch _ _ hQ hden3
    have n2 : qPochhammerInfinity (Q * b / c) Q ≠ 0 := qPochhammerInfinity_ne_zero_of_finiteQPoch _ _ hQ hden
    have n3 : qPochhammerInfinity (Q * c / b) Q ≠ 0 := qPochhammerInfinity_ne_zero_of_finiteQPoch _ _ hQ hden2
    have n4 : qPochhammerInfinity (a * Q / b) Q ≠ 0 := qPochhammerInfinity_ne_zero_of_finiteQPoch _ _ hQ hden4
    have n5 : qPochhammerInfinity Q Q ≠ 0 :=
      qPochhammerInfinity_ne_zero_of_finiteQPoch _ _ hQ (fun n => finiteQPoch_ne_zero_of_norm_lt_one Q Q hQ hQ n)
    have n6 : qPochhammerInfinity c Q ≠ 0 :=
      qPochhammerInfinity_ne_zero_of_finiteQPoch _ _ hQ (fun n => finiteQPoch_ne_zero_of_norm_lt_one c Q hc hQ n)
    unfold Hb Hc
    rw [e1, e2, e3, e4]
    generalize qPochhammerInfinity (b * Q) Q = X1 at n1 ⊢
    generalize qPochhammerInfinity (Q * b / c) Q = X2 at n2 ⊢
    generalize qPochhammerInfinity (Q * c / b) Q = X3 at n3 ⊢
    generalize qPochhammerInfinity (a * Q / b) Q = X4 at n4 ⊢
    generalize qPochhammerInfinity Q Q = X5 at n5 ⊢
    generalize qPochhammerInfinity c Q = X6 at n6 ⊢
    have hbc2 : 1 - b / c ≠ 0 := by
      rw [sub_ne_zero, ne_comm, Ne, div_eq_one_iff_eq hc_nz]; exact hbc
    have hab2 : 1 - a / b ≠ 0 := by
      rw [sub_ne_zero, ne_comm, Ne, div_eq_one_iff_eq hb_nz]; exact hab_nz
    field_simp
    ring

  -- For (2): Show Hb * productValue = P(a)*P(c/b) / (P(c)*P(a/b))
  have hrhs_eq : Hb a b c Q * RamanujanOnePsiOne.productValue Apsi Bpsi Q zpsi =
      qPochhammerInfinity a Q * qPochhammerInfinity (c / b) Q /
      (qPochhammerInfinity c Q * qPochhammerInfinity (a / b) Q) := by
    -- MASTER 2026-09-26 (VERIFIED)
    have f1 : Bpsi / Apsi = a := by simp only [Apsi, Bpsi]; field_simp
    have f2 : Apsi * zpsi = Q * b / c := by simp only [Apsi, zpsi]; field_simp
    have f3 : Q / (Apsi * zpsi) = c / b := by rw [f2]; field_simp
    have f4 : Bpsi / (Apsi * zpsi) = c := by rw [f2]; simp only [Bpsi]; field_simp
    have f5 : Q / Apsi = a / b := by simp only [Apsi]; field_simp
    have f6 : zpsi = a / c := rfl
    have f7 : Bpsi = b * Q := rfl
    unfold RamanujanOnePsiOne.productValue Hb
    rw [f1, f3, f4, f5, f2, f6, f7]
    have n1 : qPochhammerInfinity (b * Q) Q ≠ 0 := qPochhammerInfinity_ne_zero_of_finiteQPoch _ _ hQ hden3
    have n2 : qPochhammerInfinity (Q * b / c) Q ≠ 0 := qPochhammerInfinity_ne_zero_of_finiteQPoch _ _ hQ hden
    have n5 : qPochhammerInfinity Q Q ≠ 0 :=
      qPochhammerInfinity_ne_zero_of_finiteQPoch _ _ hQ (fun n => finiteQPoch_ne_zero_of_norm_lt_one Q Q hQ hQ n)
    have n7 : qPochhammerInfinity (a / c) Q ≠ 0 :=
      qPochhammerInfinity_ne_zero_of_finiteQPoch _ _ hQ (fun n => finiteQPoch_ne_zero_of_norm_lt_one _ Q ha_c hQ n)
    have n2' : qPochhammerInfinity (b * Q / c) Q ≠ 0 := by
      rw [show b * Q / c = Q * b / c by ring]; exact n2
    field_simp

  -- Final step: Substitute into the equation
  calc
    Sb a b c Q +
      qPochhammerInfinity (a / c) Q * qPochhammerInfinity (c / b) Q * qPochhammerInfinity b Q /
          (qPochhammerInfinity (b / c) Q * qPochhammerInfinity (a / b) Q * qPochhammerInfinity c Q) *
        Sc a b c Q
      = Sb a b c Q + Hb a b c Q * c * (b - 1) / (b - a) / Hc a b c Q * Sc a b c Q := by
        rw [hcoeff_eq]
    _ = Hb a b c Q * RamanujanOnePsiOne.productValue Apsi Bpsi Q zpsi := by
      rw [h1psi1_scaled]
    _ = qPochhammerInfinity a Q * qPochhammerInfinity (c / b) Q /
        (qPochhammerInfinity c Q * qPochhammerInfinity (a / b) Q) := by
        rw [hrhs_eq]


/-! ## Section 10: Product-tail form of the seed

Equation (2.3) from Q8245:

P(a)/[P(b)P(c)P(a/b)P(a/c)]
= 1/[P(b)P(c/b)] * sum_n (b)_n Q^n / [(Q)_n (b*Q/c)_n P(a*Q^n/c)]
+ 1/[P(c)P(b/c)] * sum_n (c)_n Q^n / [(Q)_n (c*Q/b)_n P(a*Q^n/b)]

This is obtained from the two-term seed (2.2) by dividing each side by
P(b)P(c)P(a/b)P(a/c) and using the finite-tail splitting:

(a/c)_n / P(a/c) = 1/P(a*Q^n/c)
(a/b)_n / P(a/b) = 1/P(a*Q^n/b)
-/

/-- The product-tail series for the Sb branch.

SbTail(a,b,c,Q) = sum_n (b)_n Q^n / [(Q)_n (b*Q/c)_n P(a*Q^n/c)]

This is Sb(a,b,c) divided by P(a/c), expressed in product-tail form.
-/
noncomputable def SbTail (a b c Q : ℂ) : ℂ :=
  ∑' n, finiteQPoch b Q n * Q ^ n /
        (finiteQPoch Q Q n * finiteQPoch (Q * b / c) Q n * qPochhammerInfinity (a * Q ^ n / c) Q)

/-- The product-tail series for the Sc branch.

ScTail(a,b,c,Q) = sum_n (c)_n Q^n / [(Q)_n (c*Q/b)_n P(a*Q^n/b)]

This is Sc(a,b,c) divided by P(a/b), expressed in product-tail form.
-/
noncomputable def ScTail (a b c Q : ℂ) : ℂ :=
  ∑' n, finiteQPoch c Q n * Q ^ n /
        (finiteQPoch Q Q n * finiteQPoch (Q * c / b) Q n * qPochhammerInfinity (a * Q ^ n / b) Q)

/--
Product-tail form of the two-term seed (equation 2.3).

P(a)/[P(b)P(c)P(a/b)P(a/c)]
= 1/[P(b)P(c/b)] * SbTail(a,b,c,Q)
+ 1/[P(c)P(b/c)] * ScTail(a,b,c,Q)

This is obtained from twoPhiOneSeed by dividing by P(b)P(c)P(a/b)P(a/c)
and using the finite-tail splitting identity.
-/
theorem twoPhiOneSeed_productTail
    (a b c Q : ℂ)
    (hQ : ‖Q‖ < 1)
    (hQ_nz : Q ≠ 0)
    (ha_c : ‖a / c‖ < 1)
    (hc : ‖c‖ < 1)
    (ha : ‖a‖ < 1)
    (hcb : ‖c / b‖ < 1)
    (hab : ‖a / b‖ < 1)
    (hb_nz : b ≠ 0)
    (hc_nz : c ≠ 0)
    (ha_nz : a ≠ 0)
    (hden : ∀ n, finiteQPoch (Q * b / c) Q n ≠ 0)
    (hden2 : ∀ n, finiteQPoch (Q * c / b) Q n ≠ 0)
    (hden3 : ∀ n, finiteQPoch (b * Q) Q n ≠ 0)
    (hden4 : ∀ n, finiteQPoch (a * Q / b) Q n ≠ 0)
    (hden5 : ∀ n, finiteQPoch (Q / b) Q n ≠ 0)
    (hden6 : ∀ n, finiteQPoch (Q * b / a) Q n ≠ 0)
    (hden7 : ∀ n, finiteQPoch (a / b) Q n ≠ 0)
    (hab_nz : a ≠ b)
    (hPb_nz : qPochhammerInfinity b Q ≠ 0) :
    qPochhammerInfinity a Q / (qPochhammerInfinity b Q * qPochhammerInfinity c Q * qPochhammerInfinity (a / b) Q * qPochhammerInfinity (a / c) Q)
      =
      SbTail a b c Q / (qPochhammerInfinity b Q * qPochhammerInfinity (c / b) Q)
    +
      ScTail a b c Q / (qPochhammerInfinity c Q * qPochhammerInfinity (b / c) Q) := by
  have hseed := twoPhiOneSeed a b c Q hQ hQ_nz ha_c hc ha hcb hab hb_nz hc_nz ha_nz hden hden2 hden3 hden4 hden5 hden6 hden7 hab_nz
  have hQQ : ∀ n, finiteQPoch Q Q n ≠ 0 := fun n => finiteQPoch_ne_zero_of_norm_lt_one Q Q hQ hQ n
  have hP_ac_nz : qPochhammerInfinity (a / c) Q ≠ 0 := qPochhammerInfinity_ne_zero_of_norm_lt_one (a / c) Q ha_c hQ
  have hP_ab_nz : qPochhammerInfinity (a / b) Q ≠ 0 := qPochhammerInfinity_ne_zero_of_norm_lt_one (a / b) Q hab hQ
  have hP_c_nz : qPochhammerInfinity c Q ≠ 0 := qPochhammerInfinity_ne_zero_of_norm_lt_one c Q hc hQ
  have hP_cb_nz : qPochhammerInfinity (c / b) Q ≠ 0 := qPochhammerInfinity_ne_zero_of_norm_lt_one (c / b) Q hcb hQ
  -- P(b/c) is also nonzero.  The shifted tail is controlled by hden,
  -- while hcb rules out the missing head factor b/c = 1.
  have hbc : b ≠ c := by
    intro hbc_eq
    rw [hbc_eq, div_self hc_nz, norm_one] at hcb
    exact lt_irrefl _ hcb
  have hhead_bc : 1 - b / c ≠ 0 := by
    rw [sub_ne_zero, ne_comm, Ne, div_eq_one_iff_eq hc_nz]
    exact hbc
  have hP_Qbc_nz : qPochhammerInfinity (Q * b / c) Q ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_finiteQPoch (Q * b / c) Q hQ hden
  have hP_bc_nz : qPochhammerInfinity (b / c) Q ≠ 0 := by
    have hs := qPochhammerInfinity_eq_finite_mul_shift (b / c) Q hQ 1
    have hfin : finiteQPoch (b / c) Q 1 ≠ 0 := by
      simpa [finiteQPoch] using hhead_bc
    have htail : qPochhammerInfinity ((b / c) * Q ^ 1) Q ≠ 0 := by
      have harg : (b / c) * Q ^ 1 = Q * b / c := by simp only [pow_one]; ring
      rw [harg]
      exact hP_Qbc_nz
    rw [hs]
    exact mul_ne_zero hfin htail
  -- SbTail = Sb / P(a/c).
  have hSbTail : SbTail a b c Q = Sb a b c Q / qPochhammerInfinity (a / c) Q := by
    unfold SbTail Sb
    rw [← tsum_div_const]
    refine tsum_congr fun n => ?_
    have hs := qPochhammerInfinity_eq_finite_mul_shift (a / c) Q hQ n
    have harg : (a / c) * Q ^ n = a * Q ^ n / c := by ring
    rw [harg] at hs
    have hfin : finiteQPoch (a / c) Q n ≠ 0 := by
      intro hz
      apply hP_ac_nz
      rw [hs, hz, zero_mul]
    have htail : qPochhammerInfinity (a * Q ^ n / c) Q ≠ 0 := by
      intro hz
      apply hP_ac_nz
      rw [hs, hz, mul_zero]
    rw [hs]
    field_simp [hQQ n, hden n, hfin, htail]
    <;> ring
  -- ScTail = Sc / P(a/b).
  have hScTail : ScTail a b c Q = Sc a b c Q / qPochhammerInfinity (a / b) Q := by
    unfold ScTail Sc
    rw [← tsum_div_const]
    refine tsum_congr fun n => ?_
    have hs := qPochhammerInfinity_eq_finite_mul_shift (a / b) Q hQ n
    have harg : (a / b) * Q ^ n = a * Q ^ n / b := by ring
    rw [harg] at hs
    have hfin : finiteQPoch (a / b) Q n ≠ 0 := by
      intro hz
      apply hP_ab_nz
      rw [hs, hz, zero_mul]
    have htail : qPochhammerInfinity (a * Q ^ n / b) Q ≠ 0 := by
      intro hz
      apply hP_ab_nz
      rw [hs, hz, mul_zero]
    rw [hs]
    field_simp [hQQ n, hden2 n, hfin, htail]
    <;> ring
  -- Substitute the two tail identities.
  rw [hSbTail, hScTail]
  -- Use field_simp to clear all denominators and reduce to the seed equation
  have hden_all : qPochhammerInfinity b Q * qPochhammerInfinity c Q * qPochhammerInfinity (a / b) Q * qPochhammerInfinity (a / c) Q * qPochhammerInfinity (c / b) Q * qPochhammerInfinity (b / c) Q ≠ 0 := by
    apply mul_ne_zero
    · apply mul_ne_zero
      · apply mul_ne_zero
        · apply mul_ne_zero
          · apply mul_ne_zero
            · exact hPb_nz
            · exact hP_c_nz
          · exact hP_ab_nz
        · exact hP_ac_nz
      · exact hP_cb_nz
    · exact hP_bc_nz
  -- The goal is: P(a)/[P(b)P(c)P(a/b)P(a/c)] = Sb/[P(b)P(c/b)P(a/c)] + Sc/[P(c)P(b/c)P(a/b)]
  -- After clearing denominators, this becomes:
  -- P(a)P(c/b)P(b/c) = SbP(c)P(b/c)P(a/b) + ScP(b)P(a/c)P(c/b)
  -- which is exactly hseed.
  field_simp [hPb_nz, hP_c_nz, hP_ab_nz, hP_ac_nz, hP_cb_nz, hP_bc_nz, hden_all] at hseed ⊢
  -- Now the goal should match hseed (possibly with terms reordered)
  have h7 : Sb a b c Q * qPochhammerInfinity (b / c) Q * qPochhammerInfinity (a / b) Q * qPochhammerInfinity c Q +
        qPochhammerInfinity (a / c) Q * qPochhammerInfinity (c / b) Q * qPochhammerInfinity b Q * Sc a b c Q =
      qPochhammerInfinity (c / b) Q * qPochhammerInfinity (b / c) Q * qPochhammerInfinity a Q := hseed
  -- The goal after field_simp should be exactly h7 (with possibly different term order)
  rw [h7]

/-! ## P-shift identity for infinite q-Pochhammer

The fundamental recurrence: (a;q)_∞ = (1-a) * (a*q;q)_∞
-/

/--
P-shift identity: (a;q)_∞ = (1-a) * (a*q;q)_∞.

This is the fundamental recurrence for infinite q-Pochhammer symbols.
-/
lemma qPochhammerInfinity_shift (a q : ℂ) (hq : ‖q‖ < 1) :
    qPochhammerInfinity a q = (1 - a) * qPochhammerInfinity (a * q) q := by
  -- P(a) = ∏_{n=0}^∞ (1 - a*q^n) = (1-a) * ∏_{n=1}^∞ (1 - a*q^n)
  --      = (1-a) * ∏_{n=0}^∞ (1 - a*q^{n+1}) = (1-a) * P(a*q)
  -- Split off the n=0 term using prod_mul_tprod_nat_mul'
  have htail : Multipliable (fun n : ℕ => qPochhammerFactor a q (n + 1)) :=
    (qPochhammer_converges (a * q) q hq).multipliable.congr (by
      intro n
      simp [qPochhammerFactor, pow_add, pow_one]
      ring)
  have hsplit :
      (∏ i ∈ Finset.range 1, qPochhammerFactor a q i) *
          (∏' n : ℕ, qPochhammerFactor a q (n + 1)) =
        ∏' n : ℕ, qPochhammerFactor a q n :=
    Multipliable.prod_mul_tprod_nat_mul' (k := 1) htail
  -- The first term is (1-a)
  have hfirst : (∏ i ∈ Finset.range 1, qPochhammerFactor a q i) = (1 - a) := by
    simp [qPochhammerFactor, pow_zero, Finset.prod_range_succ]
  -- The tail equals P(a*q)
  have htailEq :
      (∏' n : ℕ, qPochhammerFactor a q (n + 1)) =
        qPochhammerInfinity (a * q) q := by
    unfold qPochhammerInfinity
    apply tprod_congr
    intro n
    simp [qPochhammerFactor, pow_succ]
    ring
  -- Combine
  unfold qPochhammerInfinity at *
  rw [← hsplit]
  rw [hfirst]
  rw [htailEq]

/--
Finite-tail splitting: P(a) = (a;Q)_n * P(a*Q^n).

This is the n-fold iteration of qPochhammerInfinity_shift.
-/
lemma qPochhammerInfinity_split_finite (a q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    qPochhammerInfinity a q = finiteQPoch a q n * qPochhammerInfinity (a * q ^ n) q := by
  induction n with
  | zero =>
    simp [finiteQPoch, pow_zero]
  | succ n ih =>
    have h1 : qPochhammerInfinity a q = finiteQPoch a q n * qPochhammerInfinity (a * q ^ n) q := ih
    have h2 : qPochhammerInfinity (a * q ^ n) q =
        (1 - a * q ^ n) * qPochhammerInfinity (a * q ^ n * q) q := by
      rw [qPochhammerInfinity_shift (a * q ^ n) q hq]
    have h3 : finiteQPoch a q (n + 1) = finiteQPoch a q n * (1 - a * q ^ n) := by
      simp [finiteQPoch]
    have h4 : a * q ^ n * q = a * q ^ (n + 1) := by ring
    calc
      qPochhammerInfinity a q = finiteQPoch a q n * qPochhammerInfinity (a * q ^ n) q := h1
      _ = finiteQPoch a q n * ((1 - a * q ^ n) * qPochhammerInfinity (a * q ^ n * q) q) := by rw [h2]
      _ = finiteQPoch a q n * ((1 - a * q ^ n) * qPochhammerInfinity (a * q ^ (n + 1)) q) := by rw [h4]
      _ = (finiteQPoch a q n * (1 - a * q ^ n)) * qPochhammerInfinity (a * q ^ (n + 1)) q := by ring
      _ = finiteQPoch a q (n + 1) * qPochhammerInfinity (a * q ^ (n + 1)) q := by rw [h3]

/-! ## Helper for refactored seed (Q8366)

The original twoPhiOneSeed uses ‖c/b‖ < 1 to deduce b ≠ c.
For the augmentation route, we need a version that only requires b ≠ c
explicitly, since the augmentation domain has ‖f/beta‖ < 1, not ‖beta/f‖ < 1.
-/

/--
Ratio product nonvanishing from explicit inequality.

If u ≠ v, v ≠ 0, and the shifted tail Q*u/v has all finite products nonzero,
then P(u/v) ≠ 0.

This replaces the need for ‖u/v‖ < 1 in the seed hypotheses.
-/
lemma ratio_product_ne_zero
    (u v Q : ℂ) (hQ : ‖Q‖ < 1)
    (hv : v ≠ 0) (huv : u ≠ v)
    (htail : ∀ n : ℕ, finiteQPoch (Q * u / v) Q n ≠ 0) :
    qPochhammerInfinity (u / v) Q ≠ 0 := by
  have hhead : 1 - u / v ≠ 0 := by
    apply sub_ne_zero.mpr
    intro h
    exact huv ((div_eq_one_iff_eq hv).mp h.symm)
  have hP : qPochhammerInfinity ((u / v) * Q) Q ≠ 0 := by
    rw [show (u / v) * Q = Q * u / v by ring]
    exact qPochhammerInfinity_ne_zero_of_finiteQPoch
      (Q * u / v) Q hQ htail
  rw [qPochhammerInfinity_shift (u / v) Q hQ]
  exact mul_ne_zero hhead hP

/-! ## Section 11: Cauchy q-difference operator

Define the Cauchy q-difference operator:
D_Q F(x) := (F(x) - F(Q*x))/x

And the finite operator:
T_N(d,tau)F(x) := sum_{k=0}^N (d)_k/(Q)_k * tau^k * D_Q^k F(x)
-/

/-- The Cauchy q-difference operator.

D_Q F(x) = (F(x) - F(Q*x))/x

This is the basic q-difference operator used in the augmentation machinery.
-/
noncomputable def cauchyQDiff (Q : ℂ) (F : ℂ → ℂ) (x : ℂ) : ℂ :=
  (F x - F (Q * x)) / x

/-- Iterated Cauchy q-difference operator.

cauchyQDiffIter Q F k x = D_Q^k F(x)

Defined recursively: D_Q^0 F = F, D_Q^(k+1) F = D_Q (D_Q^k F)
-/
noncomputable def cauchyQDiffIter (Q : ℂ) (F : ℂ → ℂ) : ℕ → ℂ → ℂ
  | 0, x => F x
  | k + 1, x => cauchyQDiff Q (cauchyQDiffIter Q F k) x

/-- Linearity of cauchyQDiff: D_Q (F + G) = D_Q F + D_Q G -/
lemma cauchyQDiff_add (Q : ℂ) (F G : ℂ → ℂ) (x : ℂ) (hx : x ≠ 0) :
    cauchyQDiff Q (F + G) x = cauchyQDiff Q F x + cauchyQDiff Q G x := by
  simp [cauchyQDiff]
  field_simp [hx]
  ring

/-- Linearity of cauchyQDiff: D_Q (c * F) = c * D_Q F -/
lemma cauchyQDiff_const_mul (Q : ℂ) (c : ℂ) (F : ℂ → ℂ) (x : ℂ) (hx : x ≠ 0) :
    cauchyQDiff Q (fun y => c * F y) x = c * cauchyQDiff Q F x := by
  simp [cauchyQDiff]
  field_simp [hx]

/-- Linearity of cauchyQDiff over finite sums -/
lemma cauchyQDiff_finset_sum (Q : ℂ) (s : Finset ℕ) (F : ℕ → ℂ → ℂ) (x : ℂ) (hx : x ≠ 0) :
    cauchyQDiff Q (fun y => Finset.sum s fun j => F j y) x =
      Finset.sum s fun j => cauchyQDiff Q (F j) x := by
  induction' s using Finset.induction with a s ha ih
  · simp [cauchyQDiff]
  · have h1 : (fun y => Finset.sum (insert a s) fun j => F j y) =
          (fun y => F a y + Finset.sum s fun i => F i y) := by
      funext y
      rw [Finset.sum_insert ha]
    rw [h1]
    have h2 : cauchyQDiff Q (fun y => F a y + Finset.sum s fun i => F i y) x =
          cauchyQDiff Q (F a) x + cauchyQDiff Q (fun y => Finset.sum s fun i => F i y) x := by
      simp [cauchyQDiff]
      field_simp [hx]
      ring
    rw [h2]
    simp [ih]
    rw [Finset.sum_insert ha]

/-- The finite Cauchy augmentation operator.

T_N(d,tau)F(x) = sum_{k=0}^N (d)_k/(Q)_k * tau^k * D_Q^k F(x)

This is the bounded version of the augmentation operator. The infinite
operator T(d,tau) is introduced after absolute convergence is proved.
-/
noncomputable def cauchyAugmentFinite (d tau Q : ℂ) (F : ℂ → ℂ) (N : ℕ) (x : ℂ) : ℂ :=
  Finset.sum (Finset.range (N + 1)) fun k =>
    finiteQPoch d Q k / finiteQPoch Q Q k * tau ^ k * cauchyQDiffIter Q F k x

/-! ## Section 12: Exact finite q-difference identity (LEIB)

For H_n(x) := x^n/P(x*s), prove:
D_Q^k H_n(x) = 1/P(x*s) * sum_{j=0}^{min(k,n)} [k choose j]_Q * (Q)_n/(Q)_(n-j) * x^(n-j) * s^(k-j) * (x*s)_j
-/

/-- The function H_n(x) = x^n / P(x*s).

This is the basic function whose q-differences we compute in the LEIB identity.
-/
noncomputable def H_n (n : ℕ) (s x : ℂ) (Q : ℂ) : ℂ :=
  x ^ n / qPochhammerInfinity (x * s) Q

/-- q-factorial: [n]_Q! = (Q;Q)_n.

This is used in the q-binomial coefficient.
-/
abbrev qFactorial (Q : ℂ) (n : ℕ) : ℂ :=
  finiteQPoch Q Q n

/-- q-binomial coefficient: [n choose k]_Q = (Q;Q)_n / ((Q;Q)_k * (Q;Q)_(n-k)).

The q-analogue of the binomial coefficient.
-/
noncomputable def qBinomialCoeff (Q : ℂ) (n k : ℕ) : ℂ :=
  if k ≤ n then
    finiteQPoch Q Q n / (finiteQPoch Q Q k * finiteQPoch Q Q (n - k))
  else 0

/--
q-Pascal identity with nonzero hypothesis (for use in cauchyLeibniz).
The identity without `hQ_nz` is false at `Q = 1` (division by zero in `qBinomialCoeff`);
see `RNotes/Refutations/Entry_6_3_7_SearsAugmentation_Refutation.lean`.

[k+1 choose j+1]_Q = Q^(j+1) * [k choose j+1]_Q + [k choose j]_Q

This version includes the hypothesis `hQ_nz : ∀ m, finiteQPoch Q Q m ≠ 0`
that `cauchyLeibniz` already provides, so no new assumption is added.

Proved by transferring from the upstream `gaussianBinom_pascal_alt` lemma
using `gaussianBinom_mul_qPochhammer_eq` to relate the two definitions.
-/
lemma qBinomialCoeff_pascal_of_ne (Q : ℂ) (n j : ℕ) (hj : j ≤ n)
    (hQ_nz : ∀ m, finiteQPoch Q Q m ≠ 0) :
    qBinomialCoeff Q (n + 1) (j + 1) =
      Q ^ (j + 1) * qBinomialCoeff Q n (j + 1) + qBinomialCoeff Q n j := by
  -- Step 1: Define helper lemma relating qBinomialCoeff to gaussianBinom
  have h_eq : ∀ (n k : ℕ), k ≤ n →
      qBinomialCoeff Q n k = RNotesQseries.gaussianBinom Q n k := by
    intro n k hk
    unfold qBinomialCoeff
    simp [hk]
    -- Use gaussianBinom_mul_qPochhammer_eq: gaussianBinom q n k * qPochhammer q k * qPochhammer q (n-k) = qPochhammer q n
    have h1 : RNotesQseries.gaussianBinom Q n k *
          RNotesQseries.qPochhammer Q k *
          RNotesQseries.qPochhammer Q (n - k) =
        RNotesQseries.qPochhammer Q n := by
      apply RNotesQseries.PartI.Ch03.gaussianBinom_mul_qPochhammer_eq Q n k hk
    -- finiteQPochhammer Q m = RNotesQseries.qPochhammer Q m by definition
    have h2 : RNotesQseries.qPochhammer Q k = Upstream.finiteQPochhammer Q k := by rfl
    have h3 : RNotesQseries.qPochhammer Q (n - k) = Upstream.finiteQPochhammer Q (n - k) := by rfl
    have h4 : RNotesQseries.qPochhammer Q n = Upstream.finiteQPochhammer Q n := by rfl
    rw [h2, h3, h4] at h1
    -- finiteQPoch Q Q m = finiteQPochhammer Q m when a = q
    have h5 : ∀ m, finiteQPoch Q Q m = Upstream.finiteQPochhammer Q m := by
      intro m
      simp [finiteQPoch, Upstream.finiteQPochhammer]
    have h6 : finiteQPoch Q Q k ≠ 0 := hQ_nz k
    have h7 : finiteQPoch Q Q (n - k) ≠ 0 := hQ_nz (n - k)
    have h8 : finiteQPoch Q Q k * finiteQPoch Q Q (n - k) ≠ 0 := by
      apply mul_ne_zero <;> assumption
    -- Rewrite h1 using finiteQPoch Q Q (reverse direction)
    rw [← h5 k, ← h5 (n - k), ← h5 n] at h1
    -- Rearrange: gaussianBinom = finiteQPoch Q Q n / (finiteQPoch Q Q k * finiteQPoch Q Q (n-k))
    have h9 : RNotesQseries.gaussianBinom Q n k =
          finiteQPoch Q Q n / (finiteQPoch Q Q k * finiteQPoch Q Q (n - k)) := by
      rw [← h1]
      field_simp [h6, h7, h8]
    rw [h9]
    -- Convert qPochhammer to finiteQPochhammer, then to finiteQPoch Q Q
    simp [h2, h3, h4, h5]
  -- Step 2: Apply gaussianBinom_pascal_alt
  have h_pascal : RNotesQseries.gaussianBinom Q (n + 1) (j + 1) =
        Q ^ (j + 1) * RNotesQseries.gaussianBinom Q n (j + 1) +
        RNotesQseries.gaussianBinom Q n j := by
    apply RNotesQseries.PartI.Ch03.gaussianBinom_pascal_alt Q n j hj
  -- Step 3: Convert back to qBinomialCoeff
  have h1 : j + 1 ≤ n + 1 := by omega
  have h2 : qBinomialCoeff Q (n + 1) (j + 1) = RNotesQseries.gaussianBinom Q (n + 1) (j + 1) := by
    apply h_eq (n + 1) (j + 1) h1
  rw [h2, h_pascal]
  by_cases h3 : j + 1 ≤ n
  · -- Case j + 1 ≤ n: both terms on RHS are nonzero
    have h4 : qBinomialCoeff Q n (j + 1) = RNotesQseries.gaussianBinom Q n (j + 1) := by
      apply h_eq n (j + 1) h3
    have h5 : qBinomialCoeff Q n j = RNotesQseries.gaussianBinom Q n j := by
      apply h_eq n j hj
    rw [h4, h5]
  · -- Case j + 1 > n: the first term on RHS is 0
    have h4 : j = n := by omega
    have h5 : qBinomialCoeff Q n (j + 1) = 0 := by
      unfold qBinomialCoeff
      simp [h3]
    have h6 : RNotesQseries.gaussianBinom Q n (j + 1) = 0 := by
      rw [h4]
      apply RNotesQseries.PartI.Ch03.gaussianBinom_eq_zero_of_lt Q
      omega
    have h7 : qBinomialCoeff Q n j = RNotesQseries.gaussianBinom Q n j := by
      rw [h4]
      apply h_eq n n (by rfl)
    rw [h5, h6, h7]

/--
The key first-order recurrence for the LEIB identity.

D_Q [x^m / P(x*s*Q^j)] = s*Q^j * x^m/P(x*s*Q^j) + (1-Q^m) * x^(m-1)/P(x*s*Q^(j+1))

This is the fundamental identity that drives the induction.
-/
theorem cauchyLeibniz_recurrence
    (Q : ℂ) (hQ : ‖Q‖ < 1)
    (s x : ℂ) (hx_nz : x ≠ 0) (hs_nz : s ≠ 0)
    (m j : ℕ)
    (hP_nz : qPochhammerInfinity (x * s * Q ^ j) Q ≠ 0)
    (hP'_nz : qPochhammerInfinity (x * s * Q ^ (j + 1)) Q ≠ 0) :
    cauchyQDiff Q (fun y => y ^ m / qPochhammerInfinity (y * s * Q ^ j) Q) x =
      s * Q ^ j * (x ^ m / qPochhammerInfinity (x * s * Q ^ j) Q) +
      (1 - Q ^ m) * (x ^ (m - 1) / qPochhammerInfinity (x * s * Q ^ (j + 1)) Q) := by
  -- D_Q F(x) = (F(x) - F(Q*x)) / x
  simp [cauchyQDiff]
  -- F(Q*x) = (Q*x)^m / P(Q*x*s*Q^j) = Q^m * x^m / P(x*s*Q^(j+1))
  have h1 : qPochhammerInfinity (Q * x * s * Q ^ j) Q = qPochhammerInfinity (x * s * Q ^ (j + 1)) Q := by
    rw [show Q * x * s * Q ^ j = x * s * Q ^ (j + 1) by ring]
  rw [h1]
  -- Use P-shift: P(x*s*Q^j) = (1 - x*s*Q^j) * P(x*s*Q^(j+1))
  have h2 : qPochhammerInfinity (x * s * Q ^ j) Q =
      (1 - x * s * Q ^ j) * qPochhammerInfinity (x * s * Q ^ (j + 1)) Q := by
    rw [qPochhammerInfinity_shift (x * s * Q ^ j) Q (hq := hQ)]
    <;> ring_nf
  rw [h2]
  -- Now simplify the expression
  have h3 : 1 - x * s * Q ^ j ≠ 0 := by
    intro h
    apply hP_nz
    rw [h2, h, zero_mul]
  field_simp [hP_nz, hP'_nz, h3, hx_nz, sub_ne_zero]
  -- Case m = 0
  cases m with
  | zero =>
    simp only [pow_zero]
    ring
  | succ m =>
    -- Case m > 0: x^(m-1) = x^m / x
    simp only [pow_succ]
    -- Simplify m + 1 - 1 = m using omega
    have h : m + 1 - 1 = m := by omega
    -- Rewrite the exponent
    rw [h]
    -- Simplify the algebraic expression
    ring

/--
Helper: shifted infinite q-Pochhammer is nonzero.
-/
private theorem shiftedP_ne_zero
    (z Q : ℂ) (hQ : ‖Q‖ < 1)
    (hP : qPochhammerInfinity z Q ≠ 0)
    (j : ℕ) :
    qPochhammerInfinity (z * Q ^ j) Q ≠ 0 := by
  have hs := qPochhammerInfinity_split_finite z Q hQ j
  intro hz
  apply hP
  rw [hs, hz, mul_zero]

/--
Helper: finite/infinite ratio equals inverse of shifted infinite.
-/
private theorem finite_div_infinite_eq_inv_shift
    (z Q : ℂ) (hQ : ‖Q‖ < 1)
    (hP : qPochhammerInfinity z Q ≠ 0)
    (j : ℕ) :
    finiteQPoch z Q j / qPochhammerInfinity z Q =
      1 / qPochhammerInfinity (z * Q ^ j) Q := by
  have hs := qPochhammerInfinity_split_finite z Q hQ j
  have ht : qPochhammerInfinity (z * Q ^ j) Q ≠ 0 :=
    shiftedP_ne_zero z Q hQ hP j
  have hf : finiteQPoch z Q j ≠ 0 := by
    intro hz
    apply hP
    rw [hs, hz, zero_mul]
  rw [hs]
  field_simp [hf, ht]

/--
Tail-normalized term for LEIB sum.
-/
private noncomputable def leibTailTerm
    (Q s : ℂ) (n k j : ℕ) (x : ℂ) : ℂ :=
  (qBinomialCoeff Q k j *
      finiteQPoch Q Q n /
        finiteQPoch Q Q (n - j) *
      s ^ (k - j)) *
    (x ^ (n - j) /
      qPochhammerInfinity (x * s * Q ^ j) Q)

/--
Tail-normalized LEIB sum.
-/
private noncomputable def leibTailSum
    (Q s : ℂ) (n k : ℕ) (x : ℂ) : ℂ :=
  ∑ j ∈ Finset.range (min k n + 1),
    leibTailTerm Q s n k j x

/--
Bridge between original RHS and tail-normalized sum.
-/
private theorem leibRhs_eq_tailSum
    (Q : ℂ) (hQ : ‖Q‖ < 1)
    (s x : ℂ)
    (hP : qPochhammerInfinity (x * s) Q ≠ 0)
    (n k : ℕ) :
    (1 / qPochhammerInfinity (x * s) Q) *
        Finset.sum (Finset.range (min k n + 1)) (fun j =>
          qBinomialCoeff Q k j *
            finiteQPoch Q Q n /
              finiteQPoch Q Q (n - j) *
            x ^ (n - j) *
            s ^ (k - j) *
            finiteQPoch (x * s) Q j)
      =
      leibTailSum Q s n k x := by
  unfold leibTailSum leibTailTerm
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have htail := finite_div_infinite_eq_inv_shift (x * s) Q hQ hP j
  have hxpart :
      x ^ (n - j) /
          qPochhammerInfinity (x * s * Q ^ j) Q =
        x ^ (n - j) *
          (finiteQPoch (x * s) Q j /
            qPochhammerInfinity (x * s) Q) := by
    rw [htail]
    ring
  rw [hxpart]
  ring

/--
The min-truncated LEIB tail sum may be extended to the fixed range 0,...,n.
For j > k, qBinomialCoeff Q k j is definitionally zero.
-/
private theorem leibTailSum_eq_fullRange
    (Q s : ℂ) (n k : ℕ) (x : ℂ) :
    leibTailSum Q s n k x =
      ∑ j ∈ Finset.range (n + 1),
        leibTailTerm Q s n k j x := by
  unfold leibTailSum
  refine Finset.sum_subset ?_ ?_
  · intro j hj
    have hj' : j < min k n + 1 := Finset.mem_range.mp hj
    apply Finset.mem_range.mpr
    omega
  · intro j hjBig hjSmall
    have hjn : j < n + 1 := Finset.mem_range.mp hjBig
    have hjSmall' : ¬ j < min k n + 1 := by
      simpa only [Finset.mem_range] using hjSmall
    have hjk : ¬ j ≤ k := by
      omega
    simp [leibTailTerm, qBinomialCoeff, hjk]

/--
One Cauchy q-difference advances the tail-normalized LEIB sum by one
iteration index.
-/
private theorem leibTailSum_succ
    (Q : ℂ) (hQ : ‖Q‖ < 1)
    (s x : ℂ) (hx_nz : x ≠ 0) (hs_nz : s ≠ 0)
    (hP_nz : qPochhammerInfinity (x * s) Q ≠ 0)
    (n k : ℕ)
    (hQ_nz : ∀ m, finiteQPoch Q Q m ≠ 0) :
    cauchyQDiff Q (leibTailSum Q s n k) x =
      leibTailSum Q s n (k + 1) x := by
  -- Same-index contribution after applying cauchyLeibniz_recurrence.
  let A : ℕ → ℂ := fun j =>
    (Q ^ j * qBinomialCoeff Q k j *
        finiteQPoch Q Q n / finiteQPoch Q Q (n - j) *
        s ^ (k + 1 - j)) *
      (x ^ (n - j) /
        qPochhammerInfinity (x * s * Q ^ j) Q)

  -- Carry from old index j to new index j+1.
  let B : ℕ → ℂ := fun j =>
    (qBinomialCoeff Q k j *
        finiteQPoch Q Q n / finiteQPoch Q Q (n - (j + 1)) *
        s ^ (k - j)) *
      (x ^ (n - (j + 1)) /
        qPochhammerInfinity (x * s * Q ^ (j + 1)) Q)

  have hqBinom_zero (r : ℕ) :
      qBinomialCoeff Q r 0 = 1 := by
    simp only [qBinomialCoeff, Nat.zero_le, if_true, Nat.sub_zero,
      Upstream.finiteQPoch_zero, one_mul]
    exact div_self (hQ_nz r)

  -- The new j=0 term is exactly the old same-index contribution A 0.
  have hhead :
      leibTailTerm Q s n (k + 1) 0 x = A 0 := by
    simp [leibTailTerm, A, hqBinom_zero, hQ_nz n]

  -- For 0 ≤ j < n, q-Pascal combines the same-index term at j+1
  -- with the carry from j.
  have hcombine (j : ℕ) (hjn : j < n) :
      leibTailTerm Q s n (k + 1) (j + 1) x =
        A (j + 1) + B j := by
    by_cases hjk : j ≤ k
    · have hp :=
        qBinomialCoeff_pascal_of_ne Q k j hjk hQ_nz
      have hsub :
          k + 1 - (j + 1) = k - j := by
        omega
      dsimp [leibTailTerm, A, B]
      rw [hp, hsub]
      ring
    · have hjk0 : ¬ j ≤ k := hjk
      have hjk1 : ¬ j + 1 ≤ k := by
        omega
      have hjk2 : ¬ j + 1 ≤ k + 1 := by
        omega
      simp [leibTailTerm, A, B, qBinomialCoeff,
        hjk0, hjk1, hjk2]

  -- Differentiate one old term.  The second summand is normalized to B j
  -- when j<n; at j=n it is zero because 1-Q^(n-n)=0.
  have hdiff (j : ℕ) (hjn_le : j ≤ n) :
      cauchyQDiff Q
          (fun y => leibTailTerm Q s n k j y) x =
        A j + (if j < n then B j else 0) := by
    by_cases hjk : j ≤ k
    · have hPj :
          qPochhammerInfinity (x * s * Q ^ j) Q ≠ 0 :=
        shiftedP_ne_zero (x * s) Q hQ hP_nz j
      have hPj1 :
          qPochhammerInfinity (x * s * Q ^ (j + 1)) Q ≠ 0 :=
        shiftedP_ne_zero (x * s) Q hQ hP_nz (j + 1)

      unfold leibTailTerm
      rw [cauchyQDiff_const_mul Q
        (qBinomialCoeff Q k j *
          finiteQPoch Q Q n / finiteQPoch Q Q (n - j) *
          s ^ (k - j))
        (fun y =>
          y ^ (n - j) /
            qPochhammerInfinity (y * s * Q ^ j) Q)
        x hx_nz]
      rw [cauchyLeibniz_recurrence
        Q hQ s x hx_nz hs_nz (n - j) j hPj hPj1]

      by_cases hjn : j < n
      · rw [if_pos hjn]

        have hkSub :
            k + 1 - j = (k - j) + 1 := by
          omega
        have hnSub :
            n - j - 1 = n - (j + 1) := by
          omega

        -- (Q;Q)_(n-j)
        --   = (Q;Q)_(n-j-1) * (1 - Q^(n-j)).
        have hdenStep :
            finiteQPoch Q Q (n - j) =
              finiteQPoch Q Q (n - (j + 1)) *
                (1 - Q ^ (n - j)) := by
          have hsub :
              n - j = (n - (j + 1)) + 1 := by
            omega
          rw [hsub, Upstream.finiteQPoch_succ, pow_succ]
          ring

        have hfac :
            1 - Q ^ (n - j) ≠ 0 := by
          intro hz
          apply hQ_nz (n - j)
          rw [hdenStep, hz, mul_zero]

        dsimp [A, B]
        rw [hkSub, pow_succ, hnSub, hdenStep]
        field_simp [hPj, hPj1,
          hQ_nz (n - (j + 1)), hfac] <;>
          ring

      · have hjeq : j = n := by
          omega
        subst j
        rw [if_neg (Nat.lt_irrefl n)]
        have hkSub :
            k + 1 - n = (k - n) + 1 := by
          omega
        dsimp [A, B]
        rw [hkSub, pow_succ]
        simp [Upstream.finiteQPoch_zero] <;>
          ring

    · have hq0 :
          qBinomialCoeff Q k j = 0 := by
        unfold qBinomialCoeff
        simp [hjk]
      simp [leibTailTerm, A, B, hq0, cauchyQDiff]

  -- The carry sum over range (n+1) loses only its last, zero boundary term.
  have hif :
      (∑ j ∈ Finset.range (n + 1),
        (if j < n then B j else 0)) =
      ∑ j ∈ Finset.range n, B j := by
    rw [Finset.sum_range_succ]
    have htail :
        (∑ j ∈ Finset.range n,
          (if j < n then B j else 0)) =
        ∑ j ∈ Finset.range n, B j := by
      apply Finset.sum_congr rfl
      intro j hj
      have hjn : j < n := Finset.mem_range.mp hj
      simp [hjn]
    rw [htail]
    simp

  have hsumCombine :
      (∑ j ∈ Finset.range n, (A (j + 1) + B j)) =
      ∑ j ∈ Finset.range n,
        leibTailTerm Q s n (k + 1) (j + 1) x := by
    apply Finset.sum_congr rfl
    intro j hj
    have hjn : j < n := Finset.mem_range.mp hj
    exact (hcombine j hjn).symm

  -- Replace the min-truncated old function by the fixed-range version so
  -- cauchyQDiff_finset_sum applies directly.
  have hfull_fun :
      leibTailSum Q s n k =
        (fun y =>
          ∑ j ∈ Finset.range (n + 1),
            leibTailTerm Q s n k j y) := by
    funext y
    exact leibTailSum_eq_fullRange Q s n k y

  rw [hfull_fun]
  rw [cauchyQDiff_finset_sum
    Q (Finset.range (n + 1))
    (fun j y => leibTailTerm Q s n k j y)
    x hx_nz]
  rw [leibTailSum_eq_fullRange Q s n (k + 1) x]

  calc
    (∑ j ∈ Finset.range (n + 1),
        cauchyQDiff Q
          (fun y => leibTailTerm Q s n k j y) x)
        =
      ∑ j ∈ Finset.range (n + 1),
        (A j + (if j < n then B j else 0)) := by
          apply Finset.sum_congr rfl
          intro j hj
          have hjn_le : j ≤ n := by
            have hj' : j < n + 1 := Finset.mem_range.mp hj
            omega
          exact hdiff j hjn_le

    _ =
      (∑ j ∈ Finset.range (n + 1), A j) +
        ∑ j ∈ Finset.range n, B j := by
          rw [Finset.sum_add_distrib, hif]

    _ =
      A 0 +
        ((∑ j ∈ Finset.range n, A (j + 1)) +
          ∑ j ∈ Finset.range n, B j) := by
          rw [Finset.sum_range_succ'] <;>
            ring

    _ =
      A 0 +
        ∑ j ∈ Finset.range n, (A (j + 1) + B j) := by
          rw [Finset.sum_add_distrib]

    _ =
      leibTailTerm Q s n (k + 1) 0 x +
        ∑ j ∈ Finset.range n,
          leibTailTerm Q s n (k + 1) (j + 1) x := by
          rw [hsumCombine, hhead]

    _ =
      ∑ j ∈ Finset.range (n + 1),
        leibTailTerm Q s n (k + 1) j x := by
          rw [Finset.sum_range_succ']
          rw [add_comm]

/--
The LEIB identity (Q8245 §12, equation LEIB).

For H_n(x) = x^n / P(x*s), the k-th q-difference is:

D_Q^k H_n(x) = 1/P(x*s) * sum_{j=0}^{min(k,n)}
  [k choose j]_Q * (Q)_n/(Q)_(n-j) *
  x^(n-j) * s^(k-j) * (x*s)_j.
-/
theorem cauchyLeibniz
    (Q : ℂ) (hQ : ‖Q‖ < 1) (hQ0 : Q ≠ 0)
    (s x : ℂ) (hx_nz : x ≠ 0) (hs_nz : s ≠ 0)
    (hP_nz : qPochhammerInfinity (x * s) Q ≠ 0)
    (n k : ℕ)
    (hQ_nz : ∀ m, finiteQPoch Q Q m ≠ 0) :
    cauchyQDiffIter Q (fun y => H_n n s y Q) k x =
      (1 / qPochhammerInfinity (x * s) Q) *
      Finset.sum (Finset.range (min k n + 1)) fun j =>
        qBinomialCoeff Q k j *
        finiteQPoch Q Q n / finiteQPoch Q Q (n - j) *
        x ^ (n - j) * s ^ (k - j) *
        finiteQPoch (x * s) Q j := by
  -- Generalize x before induction.  This is the essential point:
  -- the succ step needs the induction hypothesis at both y and Q*y.
  have hiter :
      ∀ r : ℕ, ∀ y : ℂ,
        y ≠ 0 →
        qPochhammerInfinity (y * s) Q ≠ 0 →
        cauchyQDiffIter Q
            (fun z => H_n n s z Q) r y =
          leibTailSum Q s n r y := by
    intro r
    induction r with
    | zero =>
        intro y hy hPy
        simp [cauchyQDiffIter, H_n,
          leibTailSum, leibTailTerm,
          qBinomialCoeff]
        have h1 : RNotesQseries.qPochhammer Q n ≠ 0 := by
          have h2 : RNotesQseries.qPoch Q Q n ≠ 0 := by
            simp [finiteQPoch] at hQ_nz ⊢
            exact hQ_nz n
          simp [RNotesQseries.qPoch_q_eq_qPochhammer] at h2 ⊢
          exact h2
        field_simp [h1]

    | succ r ih =>
        intro y hy hPy
        change
          cauchyQDiff Q
              (cauchyQDiffIter Q
                (fun z => H_n n s z Q) r) y =
            leibTailSum Q s n (r + 1) y

        have hQy : Q * y ≠ 0 :=
          mul_ne_zero hQ0 hy

        have hPQy :
            qPochhammerInfinity ((Q * y) * s) Q ≠ 0 := by
          have hz :=
            shiftedP_ne_zero (y * s) Q hQ hPy 1
          simpa [pow_one, mul_assoc, mul_left_comm, mul_comm] using hz

        unfold cauchyQDiff
        rw [ih y hy hPy, ih (Q * y) hQy hPQy]

        change
          cauchyQDiff Q (leibTailSum Q s n r) y =
            leibTailSum Q s n (r + 1) y
        exact
          leibTailSum_succ
            Q hQ s y hy hs_nz hPy n r hQ_nz

  calc
    cauchyQDiffIter Q
        (fun y => H_n n s y Q) k x =
      leibTailSum Q s n k x :=
        hiter k x hx_nz hP_nz

    _ =
      (1 / qPochhammerInfinity (x * s) Q) *
        Finset.sum (Finset.range (min k n + 1)) (fun j =>
          qBinomialCoeff Q k j *
            finiteQPoch Q Q n /
              finiteQPoch Q Q (n - j) *
            x ^ (n - j) * s ^ (k - j) *
            finiteQPoch (x * s) Q j) :=
        (leibRhs_eq_tailSum
          Q hQ s x hP_nz n k).symm

/-! ## Section 14: Simple tail on each right branch (Q8366)

The augmentation of 1/P(x*s) is particularly simple:
D_Q^k [1/P(x*s)] at x=a = s^k / P(a*s).
-/

/--
Iterated q-difference of reciprocal infinite product.

D_Q^k [1/P(x*s)] at x = s^k / P(x*s).

This is the n=0 case of cauchyLeibniz, where H_0(x) = 1/P(x*s).
-/
lemma iter_reciprocal_product
    (Q s x : ℂ) (hQ : ‖Q‖ < 1) (hQ0 : Q ≠ 0)
    (hx : x ≠ 0) (hs : s ≠ 0)
    (hP : qPochhammerInfinity (x * s) Q ≠ 0) (k : ℕ) :
    cauchyQDiffIter Q
        (fun y => 1 / qPochhammerInfinity (y * s) Q) k x =
      s ^ k / qPochhammerInfinity (x * s) Q := by
  -- MASTER 2026-09-28: from ChatGPT Q8420 (VERIFIED)
  have hE : ∀ m : ℕ, finiteQPoch Q Q m ≠ 0 :=
    finiteEulerPochhammer_ne_zero Q hQ
  have h :=
    cauchyLeibniz Q hQ hQ0 s x hx hs hP 0 k hE
  -- Simplify: H_n 0 s y Q = 1 / P(y*s)
  -- qBinomialCoeff Q k 0 = 1
  -- finiteQPoch Q Q 0 = 1
  simp [H_n, qBinomialCoeff] at h ⊢
  simp_all [div_eq_mul_inv]
  field_simp [hE k, hP]

end RNotes.PartII.Chapter06.Entry_6_3_7_SearsAugmentation


