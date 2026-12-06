-- Prove2me | Definitions.hex_ea.hex_86.Def_RNotes_PartIII_Chapter02_Entry_2_1_2_Appell
-- name    : RNotes_PartIII_Chapter02_Entry_2_1_2_Appell
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T00:15:30.892767+00:00
-- url     : https://prove2.me/theorems/ea86d8d8-2d5f-5f4a-a78a-459308e3d698
-- title:
--   Lost Notebook formalization support module PartIII.Chapter02.Entry_2_1_2_Appell
-- statement:
--   Support module `RNotes.PartIII.Chapter02.Entry_2_1_2_Appell` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 30 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartIII.Chapter02.Entry_2_1_2_Appell of the rnote repository at 10f18208.

import Definitions.hex_a1.hex_ef.Def_RNotes_PartIII_Chapter02_Entry_2_1_2_Core
import Definitions.hex_f5.hex_ae.Def_RNotes_PartIII_Chapter02_Entry_2_1_2_Rank245
import Definitions.hex_6a.hex_f0.Def_RNotes_PartIII_Basic_QSeries
import Definitions.hex_85.hex_e6.Def_RNotes_Upstream_QSeries
import Definitions.hex_33.hex_a8.Def_RNotes_Foundation_AnalyticQBinomial
import Mathlib.Analysis.Normed.Field.Basic

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Entry 2.1.2: Appell/Lambert series infrastructure

This file contains the Appell/Lambert series infrastructure for the
five-dissection proof, following §2.3 of Andrews-Berndt Part III.

Key definitions:
- Sigma(u,v,Q): bilateral Appell/Lambert sum
- S5(q,b): specialized bilateral sum for the five-dissection
- g(z,q): Appell function
- P5(a): quintic period products
- Sigma5(a,b): specialized Sigma sums
-/

namespace RNotes.PartIII.Chapter02.Entry_2_1_2

open scoped BigOperators
open RNotes.PartIII.Basic.QSeries
open RNotes.Upstream

/-! ## The bilateral Appell/Lambert sum Sigma(u,v,Q) -/

/-- The term of the bilateral Appell/Lambert sum Sigma(u,v,Q).

Sigma(u,v,Q) = Σ_{n∈ℤ} (-1)^n v^n Q^(3n(n+1)/2) / (1-uQ^n)
-/
noncomputable def SigmaTerm (u v Q : ℂ) (n : ℤ) : ℂ :=
  (-1 : ℂ) ^ n * v ^ n * Q ^ (3 * n * (n + 1) / 2) /
    (1 - u * Q ^ n)

/-- The bilateral Appell/Lambert sum Sigma(u,v,Q).

Sigma(u,v,Q) = Σ_{n∈ℤ} (-1)^n v^n Q^(3n(n+1)/2) / (1-uQ^n)

This is the key bilateral series used in the five-dissection proof.
-/
noncomputable def Sigma (u v Q : ℂ) : ℂ :=
  ∑' n : ℤ, SigmaTerm u v Q n

/-! ## The specialized bilateral sum S5(q,b) -/

/-- The term of the specialized bilateral sum S5(q,b).

S5(q,b) = Σ_{n∈ℤ, n≠0} (-1)^n q^(b*n + n(3n+1)/2) / (1-q^(5n))
-/
noncomputable def S5Term (q : ℂ) (b n : ℤ) : ℂ :=
  if n = 0 then 0 else
    (-1 : ℂ) ^ n *
      q ^ (b * n + n * (3 * n + 1) / 2) /
      (1 - q ^ (5 * n))

/-- The specialized bilateral sum S5(q,b).

S5(q,b) = Σ_{n∈ℤ, n≠0} (-1)^n q^(b*n + n(3n+1)/2) / (1-q^(5n))

This sum appears in the decomposition of the Lambert series f5.
-/
noncomputable def S5 (q : ℂ) (b : ℤ) : ℂ :=
  ∑' n : ℤ, S5Term q b n

/-! ## Reflection and vanishing properties of S5 -/

/-- The exponent identity for S5 reflection.

Under n ↦ -n, we have:
b*(-n) + (-n)*(3*(-n)+1)/2 + 5n = (4-b)*n + n*(3n+1)/2
-/
private theorem S5_exponent_reflect (b n : ℤ) :
    b * (-n) + (-n) * (3 * (-n) + 1) / 2 + 5 * n =
      (4 - b) * n + n * (3 * n + 1) / 2 := by
  have hplusDiv : (2 : ℤ) ∣ n * (3 * n + 1) := by
    have h1 := Int.two_dvd_mul_add_one n
    have h2 : (2 : ℤ) ∣ 2 * n ^ 2 := dvd_mul_right 2 (n ^ 2)
    convert dvd_add h1 h2 using 1 <;> (try rfl) <;> ring

  have hminusBase : (2 : ℤ) ∣ n * (n - 1) := by
    have h := Int.two_dvd_mul_add_one (n - 1)
    convert h using 1 <;> (try rfl) <;> ring

  have hminusDiv : (2 : ℤ) ∣ n * (3 * n - 1) := by
    have h2 : (2 : ℤ) ∣ 2 * n ^ 2 := dvd_mul_right 2 (n ^ 2)
    convert dvd_add hminusBase h2 using 1 <;> (try rfl) <;> ring

  have hplusClear :
      2 * (n * (3 * n + 1) / 2) = n * (3 * n + 1) := by
    rw [mul_comm]
    exact Int.ediv_mul_cancel hplusDiv

  have hminusClear :
      2 * (n * (3 * n - 1) / 2) = n * (3 * n - 1) := by
    rw [mul_comm]
    exact Int.ediv_mul_cancel hminusDiv

  have htri :
      n * (3 * n - 1) / 2 + n =
        n * (3 * n + 1) / 2 := by
    apply mul_left_cancel₀ (by norm_num : (2 : ℤ) ≠ 0)
    calc
      2 * (n * (3 * n - 1) / 2 + n) =
          2 * (n * (3 * n - 1) / 2) + 2 * n := by ring
      _ = n * (3 * n - 1) + 2 * n := by
        rw [hminusClear]
      _ = n * (3 * n + 1) := by ring
      _ = 2 * (n * (3 * n + 1) / 2) := by
        rw [hplusClear]

  rw [show (-n) * (3 * (-n) + 1) = n * (3 * n - 1) by ring]
  calc
    b * (-n) + n * (3 * n - 1) / 2 + 5 * n =
        (4 - b) * n + (n * (3 * n - 1) / 2 + n) := by
      ring
    _ = (4 - b) * n + n * (3 * n + 1) / 2 := by
      rw [htri]

/-- The term-wise reflection identity for S5.

S5Term(q,b)(-n) = -S5Term(q,4-b)(n)
-/
private theorem S5Term_reflect
    (q : ℂ) (hq0 : q ≠ 0) (b n : ℤ) :
    S5Term q b (-n) = -S5Term q (4 - b) n := by
  by_cases hn : n = 0
  · subst n
    simp [S5Term]

  have hneg : -n ≠ 0 := neg_ne_zero.mpr hn

  simp only [S5Term, if_neg hneg, if_neg hn]

  have hsign :
      (-1 : ℂ) ^ (-n) = (-1 : ℂ) ^ n := by
    rw [zpow_neg, ← inv_zpow]
    norm_num

  have hpow0 : q ^ (5 * n) ≠ 0 :=
    zpow_ne_zero _ hq0

  have hden :
      (1 : ℂ) - q ^ (5 * (-n)) =
        (q ^ (5 * n) - 1) / q ^ (5 * n) := by
    rw [show 5 * (-n) = -(5 * n) by ring, zpow_neg]
    field_simp [hpow0]

  have hexp := S5_exponent_reflect b n

  rw [hsign, hden, div_div_eq_mul_div]

  -- First combine the powers: q^a * q^b = q^(a+b)
  have hcomb :
      q ^ (b * (-n) + (-n) * (3 * (-n) + 1) / 2) * q ^ (5 * n) =
        q ^ (b * (-n) + (-n) * (3 * (-n) + 1) / 2 + 5 * n) := by
    rw [← zpow_add₀ hq0]

  calc
    (-1 : ℂ) ^ n *
          q ^ (b * (-n) + (-n) * (3 * (-n) + 1) / 2) *
          q ^ (5 * n) /
          (q ^ (5 * n) - 1)
        =
      (-1 : ℂ) ^ n *
          (q ^ (b * (-n) + (-n) * (3 * (-n) + 1) / 2) *
            q ^ (5 * n)) /
          (q ^ (5 * n) - 1) := by
      simp [mul_assoc]

    _ =
      (-1 : ℂ) ^ n *
          q ^ (b * (-n) + (-n) * (3 * (-n) + 1) / 2 + 5 * n) /
          (q ^ (5 * n) - 1) := by
      rw [hcomb]

    _ =
      (-1 : ℂ) ^ n *
          q ^ ((4 - b) * n + n * (3 * n + 1) / 2) /
          (q ^ (5 * n) - 1) := by
      rw [hexp]

    _ =
      -((-1 : ℂ) ^ n *
          q ^ ((4 - b) * n + n * (3 * n + 1) / 2) /
          (1 - q ^ (5 * n))) := by
      rw [show q ^ (5 * n) - 1 = -(1 - q ^ (5 * n)) by ring, div_neg]

/-- S5(q,b) = -S5(q, 4-b). -/
theorem S5_reflect
    (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (b : ℤ) :
    S5 q b = -S5 q (4 - b) := by
  clear hq
  unfold S5
  calc
    (∑' n : ℤ, S5Term q b n) =
        ∑' n : ℤ, S5Term q b (-n) := by
      exact ((Equiv.neg ℤ).tsum_eq (S5Term q b)).symm

    _ = ∑' n : ℤ, -S5Term q (4 - b) n := by
      apply tsum_congr
      intro n
      exact S5Term_reflect q hq0 b n

    _ = -(∑' n : ℤ, S5Term q (4 - b) n) := by
      rw [tsum_neg]

/-- S5(q,2) = 0. -/
theorem S5_two
    (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    S5 q 2 = 0 := by
  have h := S5_reflect q hq hq0 2
  -- S5(q,2) = -S5(q,4-2) = -S5(q,2)
  have h2 : S5 q 2 = -S5 q 2 := by
    simpa using h
  -- S5(q,2) = -S5(q,2) implies 2*S5(q,2) = 0, hence S5(q,2) = 0
  have h3 : S5 q 2 + S5 q 2 = 0 := by
    calc
      S5 q 2 + S5 q 2 = S5 q 2 + (-S5 q 2) := by rw [← h2]
      _ = 0 := by ring
  have h4 : 2 * S5 q 2 = 0 := by
    calc
      2 * S5 q 2 = S5 q 2 + S5 q 2 := by ring
      _ = 0 := by rw [h3]
  -- Since 2 ≠ 0 in ℂ, S5(q,2) = 0
  have h5 : (2 : ℂ) ≠ 0 := by norm_num
  -- Use the fact that x = -x implies x = 0
  have h6 : S5 q 2 = 0 := by
    calc
      S5 q 2 = (2 : ℂ)⁻¹ * (2 * S5 q 2) := by
        field_simp [h5]
        <;> ring
      _ = (2 : ℂ)⁻¹ * 0 := by rw [h4]
      _ = 0 := by simp
  exact h6

/-! ## Quintic period products P5(a) -/

/-- The quintic period product P5(a).

P5(a) = (q^(5a), q^(25-5a); q^25)_∞ for a ≠ 0
P5(0) = (q^25; q^25)_∞
-/
noncomputable def P5 (q : ℂ) (a : ℤ) : ℂ :=
  if a = 0 then
    qPochhammerInf (q ^ 25) (q ^ 25)
  else
    qPochhammerInf (q ^ (5 * a)) (q ^ 25) *
    qPochhammerInf (q ^ (25 - 5 * a)) (q ^ 25)

/-- P0(q) = P5(q, 0) = (q^25; q^25)_∞. -/
noncomputable def P0 (q : ℂ) : ℂ := P5 q 0

/-- P1(q) = P5(q, 1) = (q^5, q^20; q^25)_∞. -/
noncomputable def P1 (q : ℂ) : ℂ := P5 q 1

/-- P2(q) = P5(q, 2) = (q^10, q^15; q^25)_∞. -/
noncomputable def P2 (q : ℂ) : ℂ := P5 q 2

/-! ## Specialized Sigma sums Sigma5(a,b) -/

/-- The specialized Sigma sum Sigma5(a,b).

Sigma5(a,b) = Sigma(q^(5a), q^(5b), q^25) for a ≠ 0
Sigma5(0,b) = special bilateral sum (n ≠ 0)
-/
noncomputable def Sigma5 (q : ℂ) (a b : ℤ) : ℂ :=
  if a = 0 then
    ∑' n : ℤ, if n = 0 then 0 else
      (-1 : ℂ) ^ n * q ^ (5 * b * n + 25 * 3 * n * (n + 1) / 2) /
      (1 - q ^ (25 * n))
  else
    Sigma (q ^ (5 * a)) (q ^ (5 * b)) (q ^ 25)

/-- Sigma10(q) = Sigma5(q, 1, 0). -/
noncomputable def Sigma10 (q : ℂ) : ℂ := Sigma5 q 1 0

/-- Sigma20(q) = Sigma5(q, 2, 0). -/
noncomputable def Sigma20 (q : ℂ) : ℂ := Sigma5 q 2 0

/-! ## Relations between P5 and G, H -/

/-- P1(q) * G(q^5) = 1. -/
theorem P1_mul_G_eq_one (q : ℂ) (hq : ‖q‖ < 1) :
    P1 q * G (q ^ 5) = 1 := by
  have hq5 : ‖q ^ 5‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)

  have hq20 : ‖q ^ 20‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)

  have hq25 : ‖q ^ 25‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)

  have hA :
      qPochhammerInf (q ^ 5) (q ^ 25) ≠ 0 := by
    exact
      qPochhammerInfinity_ne_zero_of_norm_lt_one
        (q ^ 5) (q ^ 25) hq5 hq25

  have hB :
      qPochhammerInf (q ^ 20) (q ^ 25) ≠ 0 := by
    exact
      qPochhammerInfinity_ne_zero_of_norm_lt_one
        (q ^ 20) (q ^ 25) hq20 hq25

  have hP1 :
      P1 q =
        qPochhammerInf (q ^ 5) (q ^ 25) *
        qPochhammerInf (q ^ 20) (q ^ 25) := by
    unfold P1 P5
    rfl

  have hG :
      G (q ^ 5) =
        (qPochhammerInf (q ^ 5) (q ^ 25) *
          qPochhammerInf (q ^ 20) (q ^ 25))⁻¹ := by
    unfold G
    simp
    <;> ring_nf

  rw [hP1, hG]
  exact mul_inv_cancel₀ (mul_ne_zero hA hB)

/-- P2(q) * H(q^5) = 1. -/
theorem P2_mul_H_eq_one (q : ℂ) (hq : ‖q‖ < 1) :
    P2 q * H (q ^ 5) = 1 := by
  have hq5 : ‖q ^ 5‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)

  have hq10 : ‖q ^ 10‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)

  have hq15 : ‖q ^ 15‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)

  have hq25 : ‖q ^ 25‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)

  have hA :
      qPochhammerInf (q ^ 10) (q ^ 25) ≠ 0 := by
    exact
      qPochhammerInfinity_ne_zero_of_norm_lt_one
        (q ^ 10) (q ^ 25) hq10 hq25

  have hB :
      qPochhammerInf (q ^ 15) (q ^ 25) ≠ 0 := by
    exact
      qPochhammerInfinity_ne_zero_of_norm_lt_one
        (q ^ 15) (q ^ 25) hq15 hq25

  have hP2 :
      P2 q =
        qPochhammerInf (q ^ 10) (q ^ 25) *
        qPochhammerInf (q ^ 15) (q ^ 25) := by
    unfold P2 P5
    rfl

  have hH :
      H (q ^ 5) =
        (qPochhammerInf (q ^ 10) (q ^ 25) *
          qPochhammerInf (q ^ 15) (q ^ 25))⁻¹ := by
    unfold H
    simp
    <;> ring_nf

  rw [hP2, hH]
  exact mul_inv_cancel₀ (mul_ne_zero hA hB)

/-! ## Bridge between Appell.Sigma and Rank245.Sigma -/

/-- The SigmaTerm definitions in Appell and Rank245 are identical. -/
private theorem SigmaTerm_eq_Rank245_SigmaTerm (u v Q : ℂ) (n : ℤ) :
    SigmaTerm u v Q n = RNotes.PartIII.Chapter02.Entry_2_1_2.Rank245.SigmaTerm u v Q n := by
  rfl

/-- The Sigma definitions in Appell and Rank245 are identical. -/
private theorem Sigma_eq_Rank245_Sigma (u v Q : ℂ) :
    Sigma u v Q = RNotes.PartIII.Chapter02.Entry_2_1_2.Rank245.Sigma u v Q := by
  rw [Sigma, RNotes.PartIII.Chapter02.Entry_2_1_2.Rank245.Sigma]
  apply tsum_congr
  intro n
  rw [SigmaTerm_eq_Rank245_SigmaTerm]

/-- qPochhammerInf and qPochhammerInfinity are the same. -/
private theorem qPochhammerInf_eq_qPochhammerInfinity (a q : ℂ) :
    qPochhammerInf a q = RNotes.qPochhammerInfinity a q := by
  rfl

/-! ## Helper lemmas for Sigma5 -/

/-- Sigma5 q 1 0 = Sigma (q^5) 1 (q^25). -/
private theorem Sigma10_eq_Sigma (q : ℂ) :
    Sigma5 q 1 0 = Sigma (q ^ 5) 1 (q ^ 25) := by
  unfold Sigma5
  rfl

/-- Sigma5 q 2 0 = Sigma (q^10) 1 (q^25). -/
private theorem Sigma20_eq_Sigma (q : ℂ) :
    Sigma5 q 2 0 = Sigma (q ^ 10) 1 (q ^ 25) := by
  unfold Sigma5
  rfl

/-- P0 q = qPochhammerInf (q^25) (q^25). -/
private theorem P0_eq_qPoch (q : ℂ) :
    P0 q = qPochhammerInf (q ^ 25) (q ^ 25) := by
  unfold P0 P5
  simp

/-! ## Relations between phi, psi and Sigma5 -/

/-- phi(q^5) = q^5 / P0(q) * Sigma10(q). -/
theorem phi_fifth_eq_sigma10
    (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    phi (q ^ 5) = q ^ 5 / P0 q * Sigma10 q := by
  have hq5 : ‖q ^ 5‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hq5_0 : q ^ 5 ≠ 0 := pow_ne_zero _ hq0
  -- Use Rank245.phi_eq_sigma at q^5
  have hphi := RNotes.PartIII.Chapter02.Entry_2_1_2.Rank245.phi_eq_sigma (q ^ 5) hq5 hq5_0
  -- Unfold definitions
  unfold Sigma10 at *
  rw [Sigma10_eq_Sigma q, P0_eq_qPoch q]
  -- Match with hphi, using bridges
  rw [hphi]
  simp only [Sigma_eq_Rank245_Sigma, qPochhammerInf_eq_qPochhammerInfinity]
  ring_nf

/-- psi_over_q(q^5) = q^5 / P0(q) * Sigma20(q). -/
theorem psi_over_q_fifth_eq_sigma20
    (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    psi_over_q (q ^ 5) = q ^ 5 / P0 q * Sigma20 q := by
  have hq5 : ‖q ^ 5‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hq5_0 : q ^ 5 ≠ 0 := pow_ne_zero _ hq0
  -- Use Rank245.psi_eq_sigma at q^5
  have hpsi := RNotes.PartIII.Chapter02.Entry_2_1_2.Rank245.psi_eq_sigma (q ^ 5) hq5 hq5_0
  -- Unfold definitions
  unfold Sigma20 at *
  rw [Sigma20_eq_Sigma q, P0_eq_qPoch q]
  -- Match with hpsi, using bridges
  rw [hpsi]
  simp only [Sigma_eq_Rank245_Sigma, qPochhammerInf_eq_qPochhammerInfinity]
  ring_nf


/-! ## Lemma 2.4.2 (master, 2026-09-25) -/

private theorem two_dvd_pent (k : ℤ) : (2 : ℤ) ∣ k * (3 * k + 1) := by
  rcases Int.even_or_odd k with ⟨r, hr⟩ | ⟨r, hr⟩
  · exact ⟨r * (3 * (r + r) + 1), by rw [hr]; ring⟩
  · exact ⟨(2 * r + 1) * (3 * r + 2), by rw [hr]; ring⟩

private theorem S5Term_nat_summable (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (b : ℤ) :
    Summable (fun k : ℕ => S5Term q b (k : ℤ)) := by
  have hr0 : 0 < ‖q‖ := norm_pos_iff.mpr hq0
  have hgeo : Summable (fun k : ℕ => ‖q‖ ^ k) :=
    summable_geometric_of_lt_one (norm_nonneg _) hq
  have hpow0 : Filter.Tendsto (fun k : ℕ => ‖q‖ ^ k) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hq
  apply Summable.of_norm_bounded_eventually (hgeo.mul_left 2)
  rw [Nat.cofinite_eq_atTop]
  have hev1 : ∀ᶠ k : ℕ in Filter.atTop, ‖q‖ ^ k ≤ 1 / 2 :=
    hpow0.eventually (ge_mem_nhds (by norm_num))
  have hev2 : ∀ᶠ k : ℕ in Filter.atTop, b.natAbs + 1 ≤ k := Filter.eventually_ge_atTop _
  filter_upwards [hev1, hev2] with k hk1 hk2
  have hk0 : (k : ℤ) ≠ 0 := by omega
  simp only [S5Term, if_neg hk0]
  -- the exponent is at least k
  have hdiv := Int.ediv_mul_cancel (two_dvd_pent (k : ℤ))
  have hexp : (k : ℤ) ≤ b * k + (k : ℤ) * (3 * k + 1) / 2 := by
    have hb : -(b.natAbs : ℤ) ≤ b := by omega
    have hkb : (b.natAbs : ℤ) + 1 ≤ k := by exact_mod_cast hk2
    nlinarith
  have hnum : ‖q ^ (b * k + (k : ℤ) * (3 * k + 1) / 2)‖ ≤ ‖q‖ ^ k := by
    rw [norm_zpow, ← zpow_natCast]
    exact zpow_le_zpow_right_of_le_one₀ hr0 hq.le hexp
  have hden : 1 / 2 ≤ ‖1 - q ^ (5 * (k : ℤ))‖ := by
    have h5 : ‖q ^ (5 * (k : ℤ))‖ ≤ 1 / 2 := by
      rw [show (5 * (k : ℤ)) = ((5 * k : ℕ) : ℤ) by push_cast; ring, zpow_natCast, norm_pow]
      calc ‖q‖ ^ (5 * k) ≤ ‖q‖ ^ k :=
            pow_le_pow_of_le_one (norm_nonneg _) hq.le (by omega)
        _ ≤ 1 / 2 := hk1
    have := norm_sub_norm_le (1 : ℂ) (q ^ (5 * (k : ℤ)))
    rw [norm_one] at this
    linarith
  rw [norm_div, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul]
  rw [div_le_iff₀ (by linarith)]
  nlinarith [pow_nonneg (norm_nonneg q) k]

theorem S5Term_summable (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (b : ℤ) :
    Summable (S5Term q b) := by
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨S5Term_nat_summable q hq hq0 b, ?_⟩
  have h := (S5Term_nat_summable q hq hq0 (4 - b)).neg
  refine h.congr fun k => ?_
  simp only [S5Term_reflect q hq0 b (k : ℤ)]

private theorem rank_S5_term (q z : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (hz5 : z ^ 5 = 1) (hz1 : z ≠ 1) (hz : ‖z‖ = 1) (n : ℤ) :
    (1 - z) * RNotes.PartIII.Chapter02.Entry_2_1_2.Rank245.rankTerm z q n =
      (if n = 0 then 1 else 0) +
        (1 - z) * ∑ j ∈ Finset.range 5, z ^ j * S5Term q (j : ℤ) n := by
  have hz1' : 1 - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz1)
  unfold RNotes.PartIII.Chapter02.Entry_2_1_2.Rank245.rankTerm
  by_cases hn : n = 0
  · subst hn
    simp [S5Term]
    field_simp
  · rw [if_neg hn, zero_add]
    have hr0 : 0 < ‖q‖ := norm_pos_iff.mpr hq0
    have hx1 : ‖q ^ n‖ ≠ 1 := by
      rw [norm_zpow]
      rcases lt_or_gt_of_ne hn with h | h
      · exact ne_of_gt (one_lt_zpow_of_neg₀ hr0 hq h)
      · exact ne_of_lt (zpow_lt_one₀ hr0 hq h)
    set x := q ^ n with hx
    have hzx : 1 - z * x ≠ 0 := by
      intro h
      have : ‖z * x‖ = 1 := by rw [show z * x = 1 by linear_combination -h, norm_one]
      rw [norm_mul, hz, one_mul] at this
      exact hx1 this
    have hx5 : 1 - x ^ 5 ≠ 0 := by
      intro h
      have : ‖x‖ ^ 5 = 1 := by
        rw [← norm_pow, show x ^ 5 = 1 by linear_combination -h, norm_one]
      exact hx1 ((pow_eq_one_iff_of_nonneg (norm_nonneg _) (by norm_num)).mp this)
    have hterm : ∀ j : ℕ, S5Term q (j : ℤ) n =
        (-1 : ℂ) ^ n * q ^ (n * (3 * n + 1) / 2) * (z * x) ^ j / (1 - x ^ 5) / z ^ j := by
      intro j
      have hzj : z ^ j ≠ 0 := pow_ne_zero _ (by intro h; rw [h] at hz; norm_num at hz)
      simp only [S5Term, if_neg hn]
      have e1 : q ^ ((j : ℤ) * n) = x ^ j := by
        rw [hx, ← zpow_natCast, ← zpow_mul, mul_comm]
      have e2 : q ^ (5 * n) = x ^ 5 := by
        rw [hx, ← zpow_natCast, ← zpow_mul, mul_comm]; norm_cast
      rw [zpow_add₀ hq0, e1, e2, mul_pow]
      field_simp
    simp only [hterm]
    have hgeom : (1 - z * x) * ∑ j ∈ Finset.range 5, (z * x) ^ j = 1 - x ^ 5 := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero]
      linear_combination (-x ^ 5) * hz5
    have hsum : ∑ j ∈ Finset.range 5, z ^ j *
        ((-1 : ℂ) ^ n * q ^ (n * (3 * n + 1) / 2) * (z * x) ^ j / (1 - x ^ 5) / z ^ j) =
        (-1 : ℂ) ^ n * q ^ (n * (3 * n + 1) / 2) / (1 - x ^ 5) *
          ∑ j ∈ Finset.range 5, (z * x) ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hzj : z ^ j ≠ 0 := pow_ne_zero _ (by intro h; rw [h] at hz; norm_num at hz)
      field_simp
    rw [hsum]
    have hS : ∑ j ∈ Finset.range 5, (z * x) ^ j = (1 - x ^ 5) / (1 - z * x) := by
      rw [eq_div_iff hzx, mul_comm]; exact hgeom
    rw [hS]
    field_simp

/-- **Lemma 2.4.2** (Andrews–Berndt Part III, printed p. 26). -/
theorem lemma_2_4_2 (q z : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0)
    (hz5 : z ^ 5 = 1) (hz1 : z ≠ 1) :
    qPochhammerInf q q * f5 q z =
      1 + (S5 q 1 - 2 * S5 q 4) + (z + z⁻¹) * (2 * S5 q 1 + S5 q 4) := by
  have hz : ‖z‖ = 1 := by
    have := congrArg norm hz5
    rw [norm_pow, norm_one] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg z) (by norm_num)).mp this
  have hz0 : z ≠ 0 := by intro h; rw [h] at hz; norm_num at hz
  have hz1' : 1 - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz1)
  have hR := RNotes.PartIII.Chapter02.Entry_2_1_2.Rank245.rank_identity_unit z q hz hz1 hq hq0
  have hf5 : f5 q z = RNotes.PartIII.Chapter02.Entry_2_1_2.Rank245.rankUnilateral z q := by
    unfold f5 RNotes.PartIII.Chapter02.Entry_2_1_2.Rank245.rankUnilateral
    refine tsum_congr fun n => ?_
    rw [show z⁻¹ * q = q / z by ring]
  rw [hf5, qPochhammerInf_eq_qPochhammerInfinity, hR]
  unfold RNotes.PartIII.Chapter02.Entry_2_1_2.Rank245.rankSeries
  rw [← tsum_mul_left, tsum_congr (rank_S5_term q z hq hq0 hz5 hz1 hz)]
  have hsj : ∀ j ∈ Finset.range 5, Summable fun n : ℤ => z ^ j * S5Term q (j : ℤ) n :=
    fun j _ => (S5Term_summable q hq hq0 j).mul_left _
  have hs2 : Summable fun n : ℤ => (1 - z) * ∑ j ∈ Finset.range 5, z ^ j * S5Term q (j : ℤ) n :=
    (summable_sum hsj).mul_left _
  have hs1 : Summable fun n : ℤ => (if n = 0 then (1 : ℂ) else 0) :=
    summable_of_ne_finset_zero (s := {0}) (by intro n hn; simp at hn; simp [hn])
  rw [hs1.tsum_add hs2, tsum_ite_eq, tsum_mul_left, Summable.tsum_finsetSum hsj]
  simp only [tsum_mul_left]
  have h0 := S5_reflect q hq hq0 0
  have h3 := S5_reflect q hq hq0 3
  have h2 := S5_two q hq hq0
  norm_num at h0 h3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero]
  unfold S5 at h0 h3 h2 ⊢
  push_cast
  rw [h0, h3, h2]
  have hcyc : 1 + z + z ^ 2 + z ^ 3 + z ^ 4 = 0 := by
    have : (z - 1) * (1 + z + z ^ 2 + z ^ 3 + z ^ 4) = 0 := by linear_combination hz5
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr hz1)
  have hinv : z⁻¹ = z ^ 4 := by
    field_simp; linear_combination -hz5
  rw [hinv]
  linear_combination (-(∑' n : ℤ, S5Term q 1 n)) * hcyc + (-(∑' n : ℤ, S5Term q 4 n)) * hz5

end RNotes.PartIII.Chapter02.Entry_2_1_2


