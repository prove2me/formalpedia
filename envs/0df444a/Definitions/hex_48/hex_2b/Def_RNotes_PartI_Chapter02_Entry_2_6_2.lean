-- Prove2me | Definitions.hex_48.hex_2b.Def_RNotes_PartI_Chapter02_Entry_2_6_2
-- name    : RNotes_PartI_Chapter02_Entry_2_6_2
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T03:36:06.018674+00:00
-- url     : https://prove2.me/theorems/482b7248-5bc0-526e-9bae-c213e2c13b21
-- title:
--   Lost Notebook formalization support module PartI.Chapter02.Entry_2_6_2
-- statement:
--   Support module `RNotes.PartI.Chapter02.Entry_2_6_2` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 41 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter02.Entry_2_6_2 of the rnote repository at 10f18208.

import Definitions.hex_f9.hex_9d.Def_RNotes_PartI_Chapter02_Entry_2_5_1
import Definitions.hex_a0.hex_91.Def_RNotes_PartI_Chapter02_T1RRAlgebra
import Definitions.hex_91.hex_03.Def_RNotes_PartI_Chapter02_T1RRRadicals
import Definitions.hex_9d.hex_08.Def_RNotes_PartI_Chapter02_T1RRAnalytic
import Definitions.hex_4a.hex_68.Def_RNotes_PartI_Chapter02_T2ProductBounds
import Definitions.hex_a1.hex_f0.Def_RNotes_PartI_Chapter02_RRSmallBounds

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 2.6.2

Source: Andrews--Berndt, *Ramanujan's Lost Notebook, Part I*, printed page 81
(one-based PDF page 91); lost notebook p. 208.
Candidates: `AB-LN-P1-C02-ENTRY-02.06.02-P01` ... `-P04`.

Verbatim (rendered page read by eye):

    k = R(q) R^2(q^2).   (2.6.15)

    Entry 2.6.2 (p. 208). Let t₁ be given in Entry 2.5.1, and let k be defined by
    (2.6.15). Then
      R(q) = k^{1/5} ((1-k)/(1+k))^{2/5}   and   R(q^2) = k^{2/5} ((1+k)/(1-k))^{1/5}.   (2.6.16)
    Furthermore,
      k = 1/(4t₁^6) (√(1-t₁^6) - √(1 - t₁^6((√5+1)/2)^6))
                    × (√(1 - t₁^6((√5-1)/2)^6) - √(1-t₁^6))                        (2.6.17)
    and
      (1-k)/(1+k) = 1/4 (√(((√5+1)/2)^6 - t₁^6) - √(1-t₁^6))
                        × (√(((√5-1)/2)^6 - t₁^6) + √(1-t₁^6)).                    (2.6.18)

No domain is printed; the real interval `0 < q < 1` is used.

## Numerical check (mpmath, 30--40 digits)

* (2.6.16): residuals ≤ 1e-31 at q = 0.1, 0.37, 0.6, 0.8 (continued fraction to
  depth 3000).  Verdict: TRUE.
* (2.6.17), (2.6.18): residuals ≤ 6e-29 at q = 1e-8, ..., 0.1, 0.12, 0.13, 0.137;
  but 0.0040 / -0.0064 at q = 0.14, 0.077 / -0.124 at q = 0.2, 0.198 / -0.320 at
  q = 0.37.  Verdict for the literal statement on `0 < q < 1`: FALSE.

Diagnosis.  Same branch defect as Entry 2.5.1(iv) (on which the formulas rest):
`t₁` reaches its maximum `(√5-1)/2` at `q* = exp(-π√(2/5)) ≈ 0.1371174`
(bisection 0.13711741819), where `1 - t₁^6((√5+1)/2)^6 = 0`; beyond it the
printed choice of signs is wrong.  (2.6.17)--(2.6.18) hold on `0 < q ≤ q*`.

## Refutation proof (Q16946)

At q = 1/5:
- T = t₁(1/5)^6 < 1/18 (via T2ProductBounds)
- rhs17(t) < 2/17 for T < 1/18 (via T1RRRadicals)
- k(1/5) > 2/17 (via RRSmallBounds.R_lower)

Thus k(1/5) ≠ rhs17(t₁(1/5)), contradicting the literal statement.
-/

namespace RNotes.PartI.Chapter02.Entry_2_6_2

open Filter RNotes.PartI.Chapter02 RNotes.PartI.Chapter02.Entry_2_5_1
open RNotes.PartI.Chapter02.T1RRAlgebra
open RNotes.PartI.Chapter02.T1RRRadicals
open RNotes.PartI.Chapter02.T2ProductBounds

/-- `k = R(q) R^2(q^2)`, (2.6.15). -/
noncomputable def k (q : ℝ) : ℝ :=
  R q * R (q ^ 2) ^ 2

/-- Entry 2.6.2, (2.6.16), first equation. -/
theorem part01 (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    R q = k q ^ ((1 : ℝ) / 5) * ((1 - k q) / (1 + k q)) ^ ((2 : ℝ) / 5) := by
  unfold k
  exact T1RRAnalytic.part01 q hq0 hq1

/-- Entry 2.6.2, (2.6.16), second equation. -/
theorem part02 (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    R (q ^ 2) = k q ^ ((2 : ℝ) / 5) * ((1 + k q) / (1 - k q)) ^ ((1 : ℝ) / 5) := by
  unfold k
  exact T1RRAnalytic.part02 q hq0 hq1

/-- Right-hand side of (2.6.17) as a function of `t = t₁`. -/
noncomputable def rhs17 (t : ℝ) : ℝ :=
  1 / (4 * t ^ 6) *
    (Real.sqrt (1 - t ^ 6) - Real.sqrt (1 - t ^ 6 * ((Real.sqrt 5 + 1) / 2) ^ 6)) *
    (Real.sqrt (1 - t ^ 6 * ((Real.sqrt 5 - 1) / 2) ^ 6) - Real.sqrt (1 - t ^ 6))

/-- Right-hand side of (2.6.18) as a function of `t = t₁`. -/
noncomputable def rhs18 (t : ℝ) : ℝ :=
  1 / 4 *
    (Real.sqrt (((Real.sqrt 5 + 1) / 2) ^ 6 - t ^ 6) - Real.sqrt (1 - t ^ 6)) *
    (Real.sqrt (((Real.sqrt 5 - 1) / 2) ^ 6 - t ^ 6) + Real.sqrt (1 - t ^ 6))

/-- (2.6.17) and (2.6.18), verbatim, on the whole interval `0 < q < 1`. -/
def literalStatement : Prop :=
  ∀ q : ℝ, 0 < q → q < 1 →
    k q = rhs17 (t1 q) ∧ (1 - k q) / (1 + k q) = rhs18 (t1 q)

/-- Bridge between Entry_2_6_2.rhs17 and T1RRRadicals.r17. -/
private theorem rhs17_eq_core (t : ℝ) :
    rhs17 t = r17 (t^6) := by
  unfold rhs17 r17 A B
  ring

/-- Bridge between Entry_2_6_2.rhs18 and T1RRRadicals.r18. -/
private theorem rhs18_eq_core (t : ℝ) :
    rhs18 t = r18 (t^6) := by
  unfold rhs18 r18 A B
  ring

/-! ## Connection between t₁ and k -/

/-- The P and Q values for the reduced theorem. -/
noncomputable def P_val (q : ℝ) : ℝ := s1 q / t1 q
noncomputable def Q_val (q : ℝ) : ℝ := s1 q / t1 q ^ 2

/-- The U and V values for the reduced theorem. -/
noncomputable def U_val (q : ℝ) : ℝ := k q * ((1 - k q) / (1 + k q)) ^ 2
noncomputable def V_val (q : ℝ) : ℝ := k q ^ 2 / ((1 - k q) / (1 + k q))

/-- U_val satisfies the parameterization from part01. -/
private theorem U_val_eq (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    U_val q = R q ^ 5 := by
  obtain ⟨_, _, hU, _⟩ := T1RRAnalytic.k_parameterization q hq0 hq1
  exact hU.symm

/-- V_val satisfies the parameterization from part02. -/
private theorem V_val_eq (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    V_val q = R (q ^ 2) ^ 5 := by
  obtain ⟨_, _, _, hV⟩ := T1RRAnalytic.k_parameterization q hq0 hq1
  exact hV.symm

/-- P_val^6 = 1/U_val - U_val - 11. -/
private theorem P_val_eq (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    P_val q ^ 6 = 1 / U_val q - U_val q - 11 := by
  have hP : P_val q =
      E251 q / (q ^ ((1 : ℝ) / 6) * E251 (q^5)) := by
    simpa only [P_val, f, neg_neg, E251] using
      (Entry_2_5_1.part01 q hq0 hq1).symm
  have hr : (q ^ ((1 : ℝ) / 6)) ^ (6 : ℕ) = q := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le]
    norm_num
  rw [hP, div_pow, mul_pow, hr, U_val_eq q hq0 hq1]
  simpa only [E251, T1RRAnalytic.E] using
    (T1RRAnalytic.rr_fifth_real q hq0 hq1).symm

/-- Q_val^6 = 1/V_val - V_val - 11. -/
private theorem Q_val_eq (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    Q_val q ^ 6 = 1 / V_val q - V_val q - 11 := by
  have hQ : Q_val q =
      E251 (q^2) / (q ^ ((1 : ℝ) / 3) * E251 (q^10)) := by
    simpa only [Q_val, f, neg_neg, E251] using
      (Entry_2_5_1.part02 q hq0 hq1).symm
  have hr : (q ^ ((1 : ℝ) / 6)) ^ (6 : ℕ) = q := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le]
    norm_num
  have hr2 : (q ^ ((1 : ℝ) / 6)) ^ (2 : ℕ) =
      q ^ ((1 : ℝ) / 3) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le]
    norm_num
  have hr6 : (q ^ ((1 : ℝ) / 3)) ^ (6 : ℕ) = q^2 := by
    rw [← hr2]
    calc
      ((q ^ ((1 : ℝ) / 6)) ^ (2 : ℕ)) ^ (6 : ℕ) =
          ((q ^ ((1 : ℝ) / 6)) ^ (6 : ℕ)) ^ (2 : ℕ) := by ring
      _ = q^2 := by rw [hr]
  have hq20 : 0 < q^2 := pow_pos hq0 2
  have hq21 : q^2 < 1 :=
    pow_lt_one₀ hq0.le hq1 (by decide)
  rw [hQ, div_pow, mul_pow, hr6, V_val_eq q hq0 hq1]
  have hp : (q ^ 2) ^ 5 = q ^ 10 := by ring
  simpa only [E251, T1RRAnalytic.E, hp] using
    (T1RRAnalytic.rr_fifth_real (q^2) hq20 hq21).symm

/-- P_val is positive. -/
private theorem P_val_pos (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    0 < P_val q := by
  unfold P_val
  exact div_pos (s1_pos251 q hq0 hq1) (t1_pos251 q hq0 hq1)

/-- Q_val is positive. -/
private theorem Q_val_pos (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    0 < Q_val q := by
  unfold Q_val
  exact div_pos (s1_pos251 q hq0 hq1) (pow_pos (t1_pos251 q hq0 hq1) 2)

/-- The main connection theorem using reduced. -/
private theorem t1_s1_k_connection (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    let k := k q
    let t := t1 q
    let s := s1 q
    let U := U_val q
    let V := V_val q
    let P := P_val q
    let Q := Q_val q
    0 < T1RRAlgebra.W k ∧ T1RRAlgebra.W k < 1/4 ∧
      t ^ 6 = T1RRAlgebra.W k * (1 - 4 * T1RRAlgebra.W k) / (1 + T1RRAlgebra.W k) ∧
      s ^ 2 = 1 - 4 * T1RRAlgebra.W k := by
  dsimp only
  have hk0 : 0 < k q := T1RRAnalytic.k_pos q hq0 hq1
  have hk1 : k q < 1 := T1RRAnalytic.k_lt_one q hq0 hq1
  have ht0 : 0 < t1 q := t1_pos251 q hq0 hq1
  have hs0 : 0 < s1 q := s1_pos251 q hq0 hq1
  have hP0 : 0 < P_val q := P_val_pos q hq0 hq1
  have hQ0 : 0 < Q_val q := Q_val_pos q hq0 hq1
  have hU : U_val q = k q * ((1 - k q) / (1 + k q)) ^ 2 := by rfl
  have hV : V_val q = k q ^ 2 / ((1 - k q) / (1 + k q)) := by rfl
  have hP : P_val q ^ 6 = 1 / U_val q - U_val q - 11 := P_val_eq q hq0 hq1
  have hQ : Q_val q ^ 6 = 1 / V_val q - V_val q - 11 := Q_val_eq q hq0 hq1
  have hPt : P_val q = s1 q / t1 q := by rfl
  have hQt : Q_val q = s1 q / t1 q ^ 2 := by rfl
  exact T1RRAlgebra.reduced (k q) (t1 q) (s1 q) (U_val q) (V_val q) (P_val q) (Q_val q)
    hk0 hk1 ht0 hs0 hP0 hQ0 hU hV hP hQ hPt hQt

/-- W(k(q)) is bounded by 1/4 on the restricted range. -/
private theorem W_k_bound (q : ℝ) (hq0 : 0 < q)
    (hq : q ≤ Real.exp (-Real.pi * Real.sqrt (2/5))) :
    T1RRAlgebra.W (k q) < 1/4 := by
  have hq1 : q < 1 :=
    lt_of_le_of_lt hq Entry_2_5_1.cutoff251_lt_one
  obtain ⟨_, hw4, _, _⟩ := t1_s1_k_connection q hq0 hq1
  exact hw4

/-- The key relation: t₁(q)^6 = W(k(q))*(1-4*W(k(q)))/(1+W(k(q))). -/
private theorem t1_W_relation (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    (t1 q)^6 = T1RRAlgebra.W (k q) * (1 - 4 * T1RRAlgebra.W (k q)) / (1 + T1RRAlgebra.W (k q)) := by
  obtain ⟨_, _, ht, _⟩ := t1_s1_k_connection q hq0 hq1
  exact ht

/-- The key relation: s₁(q)^2 = 1 - 4*W(k(q)). -/
private theorem s1_W_relation (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    (s1 q)^2 = 1 - 4 * T1RRAlgebra.W (k q) := by
  obtain ⟨_, _, _, hs⟩ := t1_s1_k_connection q hq0 hq1
  exact hs

/-- The PQ bound for branch selection. -/
private theorem PQ_bound (q : ℝ) (hq0 : 0 < q)
    (hq : q ≤ Real.exp (-Real.pi * Real.sqrt (2/5))) :
    let T := (t1 q)^6
    let S := (s1 q)^2
    5 * T ≤ S^2 := by
  have hq1 : q < 1 :=
    lt_of_le_of_lt hq Entry_2_5_1.cutoff251_lt_one
  have hquartic := Entry_2_5_1.part04_quartic q hq0 hq1
  have hsign := Entry_2_5_1.part04_sign251 eulerIdentity251 q hq0 hq
  have hsgn : 0 ≤ 2 * s1 q ^ 2 - 1 - t1 q ^ 6 := by
    linarith only [hsign]
  have he : s1 q ^ 2 * (2 * s1 q ^ 2 - 1 - t1 q ^ 6) =
      s1 q ^ 4 - 5 * t1 q ^ 6 := by
    linear_combination hquartic
  have hnonneg := mul_nonneg (sq_nonneg (s1 q)) hsgn
  rw [he] at hnonneg
  dsimp only
  nlinarith only [hnonneg]

/-! Local copies of the private odd-product estimates in T2ProductBounds.
The argument of X_lower must be at most 1/2000. -/

private noncomputable def X (r : ℝ) : ℝ := chi (-r)

/-- X(r) > 0 for 0 < r < 1. -/
private theorem X_pos (r : ℝ) (h0 : 0 < r) (h1 : r < 1) : 0 < X r := by
  simp only [X, chi_neg]
  have h_r : |r| < 1 := by rw [abs_of_pos h0]; exact h1
  have h_r2 : |r ^ 2| < 1 := by
    rw [abs_pow]
    exact pow_lt_one₀ (abs_nonneg r) h_r (by norm_num)
  exact qPochR_pos r (r ^ 2) h_r h_r2

/-- The prefix product ∏_{i=0}^{n-1} (1 - r^{2i+1}). -/
private noncomputable def xp (r : ℝ) (n : ℕ) : ℝ :=
  ∏ i ∈ Finset.range n, (1 - r ^ (2 * i + 1))

/-- xp r n > 0 for 0 < r < 1. -/
private theorem xp_pos (r : ℝ) (h0 : 0 < r) (h1 : r < 1) (n : ℕ) : 0 < xp r n := by
  unfold xp
  exact Finset.prod_pos fun i _ => sub_pos.mpr (pow_lt_one₀ h0.le h1 (by omega))

/-- xp r n ≤ 1 for 0 < r < 1. -/
private theorem xp_le_one (r : ℝ) (h0 : 0 < r) (h1 : r < 1) (n : ℕ) : xp r n ≤ 1 := by
  induction n with
  | zero => simp [xp]
  | succ n ih =>
    rw [xp, Finset.prod_range_succ]
    change xp r n * (1 - r ^ (2 * n + 1)) ≤ 1
    have hp := xp_pos r h0 h1 n
    calc
      _ ≤ xp r n * 1 := mul_le_mul_of_nonneg_left
        (sub_le_self _ (pow_nonneg h0.le _)) hp.le
      _ ≤ _ := by simpa using ih

/-- xp r is antitone in n for 0 < r < 1. -/
private theorem xp_anti_nat (r : ℝ) (h0 : 0 < r) (h1 : r < 1) :
    Antitone (xp r) := by
  apply antitone_nat_of_succ_le
  intro n
  rw [xp, Finset.prod_range_succ]
  change xp r n * (1 - r ^ (2 * n + 1)) ≤ xp r n
  simpa using mul_le_mul_of_nonneg_left
    (sub_le_self (1 : ℝ) (pow_nonneg h0.le (2 * n + 1)))
    (xp_pos r h0 h1 n).le

/-- xp r n → X r as n → ∞. -/
private theorem xp_limit (r : ℝ) (h0 : 0 < r) (h1 : r < 1) :
    Tendsto (xp r) atTop (nhds (X r)) := by
  have hpow (i : ℕ) : r ^ (2 * i + 1) = r * (r ^ 2) ^ i := by
    calc
      _ = r ^ (2 * i) * r := pow_succ _ _
      _ = _ := by rw [pow_mul]; ring
  have h := (qPochR_multipliable r (r ^ 2) (by
    rw [abs_of_pos (pow_pos h0 2)]
    exact pow_lt_one₀ h0.le h1 (by norm_num))).hasProd.tendsto_prod_nat
  have hseq : xp r = (fun n : ℕ =>
      ∏ i ∈ Finset.range n, (1 - r * (r ^ 2) ^ i)) := by
    funext n
    unfold xp
    apply Finset.prod_congr rfl
    intro i hi
    rw [hpow i]
  rw [hseq]
  simpa only [X, chi_neg, qPochR] using h

/-- 1 - ∑_{i=0}^{n-1} r^{2i+1} ≤ xp r n for 0 < r < 1. -/
private theorem xp_lower_sum (r : ℝ) (h0 : 0 < r) (h1 : r < 1) (n : ℕ) :
    1 - (∑ i ∈ Finset.range n, r ^ (2 * i + 1)) ≤ xp r n := by
  induction n with
  | zero => simp [xp]
  | succ n ih =>
    rw [Finset.sum_range_succ, xp, Finset.prod_range_succ]
    change 1 - ((∑ i ∈ Finset.range n, r ^ (2 * i + 1)) + r ^ (2 * n + 1)) ≤
      xp r n * (1 - r ^ (2 * n + 1))
    have hh := mul_le_mul_of_nonneg_right (xp_le_one r h0 h1 n)
      (pow_nonneg h0.le (2 * n + 1))
    nlinarith

/-- Lower bound for X(r) using geometric series. -/
private theorem X_lower_gen (r : ℝ) (h0 : 0 < r) (h1 : r < 1) :
    1 - r / (1 - r ^ 2) ≤ X r := by
  have hr2 : r ^ 2 < 1 := pow_lt_one₀ h0.le h1 (by norm_num)
  have hgeom := summable_geometric_of_lt_one (pow_nonneg h0.le 2) hr2
  have hs : Summable (fun i : ℕ => r ^ (2 * i + 1)) := by
    refine (hgeom.mul_left r).congr ?_
    intro i
    calc
      r * (r ^ 2) ^ i = (r ^ 2) ^ i * r := mul_comm _ _
      _ = r ^ (2 * i) * r := by rw [pow_mul]
      _ = r ^ (2 * i + 1) := (pow_succ _ _).symm
  have hsum : (∑' i : ℕ, r ^ (2 * i + 1)) = r / (1 - r ^ 2) := by
    calc
      _ = ∑' i : ℕ, r * (r ^ 2) ^ i := by
        apply tsum_congr
        intro i
        rw [pow_add, pow_mul]
        ring
      _ = r * (∑' i : ℕ, (r ^ 2) ^ i) := by rw [tsum_mul_left]
      _ = _ := by rw [tsum_geometric_of_lt_one (pow_nonneg h0.le 2) hr2]; ring
  apply le_of_tendsto_of_tendsto tendsto_const_nhds (xp_limit r h0 h1)
  apply Eventually.of_forall
  intro n
  have hle := hs.sum_le_tsum (Finset.range n) (fun i _ => pow_nonneg h0.le _)
  rw [hsum] at hle
  exact (sub_le_sub_left hle 1).trans (xp_lower_sum r h0 h1 n)

/-- Lower bound for X(s) = (s; s²)_∞ when s is small: X(s) ≥ 1 - s/(1 - s²) > 999/1000 for s ≤ 1/2000.
(Until 2026-12-03 this was stated for every 0 < q < 1 about X(q^5), which is false at q = 1/2.) -/
private theorem X_lower (s : ℝ) (h0 : 0 < s) (h1 : s ≤ 1/2000) :
    999/1000 < X s := by
  have hs1 : s < 1 := by linarith only [h1]
  have hs2 : s ^ 2 ≤ s := by
    calc
      s ^ 2 = s * s := by ring
      _ ≤ s * 1 := mul_le_mul_of_nonneg_left hs1.le h0.le
      _ = s := mul_one _
  have hs2' : s ^ 2 ≤ (1 : ℝ) / 2000 := hs2.trans h1
  have hd : 0 < 1 - s ^ 2 := by linarith only [hs2']
  have hfrac : s / (1 - s ^ 2) ≤ (1 : ℝ) / 1500 := by
    apply (div_le_iff₀ hd).2
    linarith only [h1, hs2']
  have hbound := X_lower_gen s h0 hs1
  linarith only [hbound, hfrac]

/-- X(x) ≤ 1-x for 0 < x < 1. -/
private theorem X_upper_one (x : ℝ) (hx : 0 < x) (hx1 : x < 1) :
    X x ≤ 1 - x := by
  have h : X x ≤ xp x 1 :=
    le_of_tendsto (xp_limit x hx hx1)
      ((eventually_ge_atTop 1).mono fun n hn => xp_anti_nat x hx hx1 hn)
  simpa [xp] using h

/-- Witness: 0 < t₁(1/5)^6 < 1/18. -/
private theorem witness_T :
    0 < (t1 (1/5))^6 ∧ (t1 (1/5))^6 < 1/18 := by
  let q : ℝ := 1/5
  have hq0 : 0 < q := by norm_num [q]
  have hq1 : q < 1 := by norm_num [q]
  have hq5 : q^5 = (1 : ℝ) / 3125 := by norm_num [q]
  have hx0 := X_pos q hq0 hq1
  have hx5 := X_pos (q^5) (pow_pos hq0 _) (pow_lt_one₀ hq0.le hq1 (by norm_num))
  have hhi : X q ≤ 4/5 := by
    calc
      X q ≤ 1 - q := X_upper_one q hq0 hq1
      _ = 4/5 := by norm_num [q]
  have hlo : (999 : ℝ) / 1000 < X (q^5) := by
    exact X_lower (q^5) (pow_pos hq0 5) (by rw [hq5]; norm_num)
  have hr : (q^((1:ℝ)/6))^6 = q := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le]
    norm_num
  have hT : (t1 q)^6 = q * (X q / X (q^5))^6 := by
    change (q^((1:ℝ)/6) * X q / X (q^5))^6 = _
    rw [show q^((1:ℝ)/6) * X q / X (q^5) =
      q^((1:ℝ)/6) * (X q / X (q^5)) by ring, mul_pow, hr]
  have hratio : X q / X (q^5) < 800/999 := by
    apply (div_lt_iff₀ hx5).2
    have hmul := mul_lt_mul_of_pos_left hlo (by norm_num : (0 : ℝ) < 800/999)
    linarith
  change 0 < (t1 q)^6 ∧ (t1 q)^6 < 1/18
  rw [hT]
  refine ⟨mul_pos hq0 (pow_pos (div_pos hx0 hx5) 6), ?_⟩
  calc
    _ ≤ q * ((800 : ℝ) / 999)^6 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (div_nonneg hx0.le hx5.le) hratio.le 6) hq0.le
    _ < 1/18 := by norm_num [q]

/-- Witness: rhs17(t₁(1/5)) < 2/17. -/
private theorem witness_rhs17 : rhs17 (t1 (1/5)) < 2/17 := by
  let T := (t1 (1/5))^6
  have ht : 0 < T := witness_T.1
  have ht18 : T < 1/18 := witness_T.2
  have hd : 0 < D T := by
    unfold D
    nlinarith [sq_nonneg T]
  obtain ⟨hp, _, hi, _⟩ := radical_data T ht (by linarith) hd.le
  have hbig : (17 : ℝ) / 2 < (1 - T + Real.sqrt (D T)) / (2 * T) := by
    apply (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * T)).2
    linarith [Real.sqrt_nonneg (D T)]
  rw [rhs17_eq_core]
  change r17 T < 2/17
  by_contra! hn
  have hsmall : 1 / r17 T ≤ 17/2 :=
    (div_le_iff₀ hp).2 (by linarith only [hn])
  linarith only [hsmall, hi, hbig, hp]

/-- Witness: k(1/5) > 2/17. -/
private theorem witness_k : (2 : ℝ) / 17 < k (1/5) := by
  let q : ℝ := 1/5
  let r := q^((1:ℝ)/5)
  have hq0 : 0 < q := by norm_num [q]
  have hq1 : q < 1 := by norm_num [q]
  have hr : 0 < r := Real.rpow_pos_of_pos hq0 _
  have hr5 : r^5 = q := by
    dsimp [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le]
    norm_num
  have hr2 : (q^2)^((1:ℝ)/5) = r^2 := by
    dsimp [r]
    calc
      (q^2)^((1:ℝ)/5) = q^((2:ℝ)*(1/5)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le]
        norm_num
      _ = (q^((1:ℝ)/5))^2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le]
        norm_num
  have hu : r / (1 + q) ≤ R q := RRSmallBounds.R_lower q hq0 hq1
  have hv := RRSmallBounds.R_lower (q^2) (pow_pos hq0 _)
    (pow_lt_one₀ hq0.le hq1 (by norm_num))
  rw [hr2] at hv
  have hu0 : 0 < r / (1 + q) := by positivity
  have hv0 : 0 < r^2 / (1 + q^2) := by positivity
  have hvr : 0 < R (q^2) := hv0.trans_le hv
  have hv2 := pow_le_pow_left₀ hv0.le hv 2
  have hk : (r / (1 + q)) * (r^2 / (1 + q^2))^2 ≤ k q := by
    unfold k
    exact mul_le_mul hu hv2 (sq_nonneg _) (hu0.trans_le hu).le
  have he : (r / (1 + q)) * (r^2 / (1 + q^2))^2 = q / ((1 + q) * (1 + q^2)^2) := by
    calc
      _ = r^5 / ((1 + q) * (1 + q^2)^2) := by ring
      _ = _ := by rw [hr5]
  rw [he] at hk
  change (2 : ℝ) / 17 < k q
  exact (show (2 : ℝ) / 17 < q / ((1 + q) * (1 + q^2)^2) by norm_num [q]).trans_le hk

/-- The literal (2.6.17)--(2.6.18) fail, e.g. at `q = 1/5`: numerically
`k = 0.155098` while `rhs17(t₁) = 0.078110`, and `(1-k)/(1+k) = 0.731454` while
`rhs18(t₁) = 0.855099`. -/
theorem not_literalStatement : ¬ literalStatement := by
  intro h
  have hEq := (h (1/5) (by norm_num) (by norm_num)).1
  have hK := witness_k
  have hR := witness_rhs17
  linarith

/-- (2.6.17) on its numerically determined exact range `0 < q ≤ exp(-π√(2/5))`. -/
theorem part03_of_le (q : ℝ) (hq0 : 0 < q)
    (hq : q ≤ Real.exp (-Real.pi * Real.sqrt (2 / 5))) :
    k q = rhs17 (t1 q) := by
  have hq1 : q < 1 :=
    lt_of_le_of_lt hq Entry_2_5_1.cutoff251_lt_one
  have hk0 : 0 < k q := T1RRAnalytic.k_pos q hq0 hq1
  have hk1 : k q < 1 := T1RRAnalytic.k_lt_one q hq0 hq1
  have hW4 : T1RRAlgebra.W (k q) < 1/4 := W_k_bound q hq0 hq
  let T := (t1 q)^6
  let S := (s1 q)^2
  have hT : T = T1RRAlgebra.W (k q) * (1 - 4 * T1RRAlgebra.W (k q)) / (1 + T1RRAlgebra.W (k q)) :=
    t1_W_relation q hq0 hq1
  have hS : S = 1 - 4 * T1RRAlgebra.W (k q) := s1_W_relation q hq0 hq1
  have hb : 5 * T ≤ S^2 := PQ_bound q hq0 hq
  obtain ⟨hk_eq, _⟩ := T1RRRadicals.match_radicals (k q) T S hk0 hk1 hW4 hT hS hb
  rw [rhs17_eq_core]
  exact hk_eq

/-- (2.6.18) on its numerically determined exact range `0 < q ≤ exp(-π√(2/5))`. -/
theorem part04_of_le (q : ℝ) (hq0 : 0 < q)
    (hq : q ≤ Real.exp (-Real.pi * Real.sqrt (2 / 5))) :
    (1 - k q) / (1 + k q) = rhs18 (t1 q) := by
  have hq1 : q < 1 :=
    lt_of_le_of_lt hq Entry_2_5_1.cutoff251_lt_one
  have hk0 : 0 < k q := T1RRAnalytic.k_pos q hq0 hq1
  have hk1 : k q < 1 := T1RRAnalytic.k_lt_one q hq0 hq1
  have hW4 : T1RRAlgebra.W (k q) < 1/4 := W_k_bound q hq0 hq
  let T := (t1 q)^6
  let S := (s1 q)^2
  have hT : T = T1RRAlgebra.W (k q) * (1 - 4 * T1RRAlgebra.W (k q)) / (1 + T1RRAlgebra.W (k q)) :=
    t1_W_relation q hq0 hq1
  have hS : S = 1 - 4 * T1RRAlgebra.W (k q) := s1_W_relation q hq0 hq1
  have hb : 5 * T ≤ S^2 := PQ_bound q hq0 hq
  obtain ⟨_, hk_eq⟩ := T1RRRadicals.match_radicals (k q) T S hk0 hk1 hW4 hT hS hb
  rw [rhs18_eq_core]
  exact hk_eq

/-- (2.6.17) and (2.6.18) for all sufficiently small `q > 0`. -/
theorem eventually :
    ∀ᶠ q in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      k q = rhs17 (t1 q) ∧ (1 - k q) / (1 + k q) = rhs18 (t1 q) := by
  filter_upwards [Ioo_mem_nhdsGT (Real.exp_pos (-Real.pi * Real.sqrt (2 / 5)))] with q hq
  exact ⟨part03_of_le q hq.1 hq.2.le, part04_of_le q hq.1 hq.2.le⟩

end RNotes.PartI.Chapter02.Entry_2_6_2


