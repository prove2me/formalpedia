-- Prove2me | Definitions.hex_c0.hex_bd.Def_RNotes_PartI_Chapter12_Entry_12_3_6
-- name    : RNotes_PartI_Chapter12_Entry_12_3_6
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T00:18:04.516557+00:00
-- url     : https://prove2.me/theorems/c0bdf633-bd57-5303-9649-bf53676478dc
-- title:
--   Lost Notebook formalization support module PartI.Chapter12.Entry_12_3_6
-- statement:
--   Support module `RNotes.PartI.Chapter12.Entry_12_3_6` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 24 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter12.Entry_12_3_6 of the rnote repository at 10f18208.

import Definitions.hex_89.hex_9b.Def_RNotes_PartI_Chapter12_PFNotation
import Definitions.hex_9f.hex_d8.Def_RNotes_PartI_Chapter12_Entry_12_2_2
import Definitions.hex_17.hex_2d.Def_RNotes_PartI_Chapter12_Entry_12_3_7
import Definitions.hex_f5.hex_ae.Def_RNotes_PartIII_Chapter02_Entry_2_1_2_Rank245
import Definitions.hex_64.hex_42.Def_RNotes_PartII_Chapter01_Entry_1_4_9

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 12.3.6 (lost notebook p. 39)

Printed page 269, one-based PDF page 272, display (12.3.12).

Verbatim: *We have*
~~~text
 ∑_{n=0}^{∞} q^{3n^2} / (-q^3;q^3)_n^2
   = 4 ∑_{n=0}^{∞} q^{3n^2+3n+1} / ((-q;q^3)_{n+1} (-q^2;q^3)_{n+1}) + φ^2(-q)/(q^3;q^3)_∞.
~~~
Hypothesis: `|q| < 1`.

Numerical check (mpmath, 40 digits, 3 points): residuals `< 3e-40`.
Verdict: TRUE.
-/

namespace RNotes.PartI.Chapter12.Entry_12_3_6

open RNotes RNotes.PartI.Chapter12.PF

open Filter
open scoped Topology BigOperators

noncomputable section

private abbrev rTerm := RNotes.PartIII.Chapter02.Entry_2_1_2.Rank245.rankTerm
private abbrev rSeries := RNotes.PartIII.Chapter02.Entry_2_1_2.Rank245.rankSeries
private abbrev rUnilateral := RNotes.PartIII.Chapter02.Entry_2_1_2.Rank245.rankUnilateral
private abbrev eTerm := RNotes.PartIII.Chapter02.Entry_2_1_2.Rank245.eulerTerm
private abbrev eSeries := RNotes.PartIII.Chapter02.Entry_2_1_2.Rank245.eulerSeries
private abbrev fTerm := RNotes.PartI.Chapter12.Entry_12_2_2.term
private abbrev fSeries := RNotes.PartI.Chapter12.Entry_12_2_2.series

private theorem pow_disk (q : ℂ) (hq : ‖q‖ < 1) (k : ℕ) (hk : k ≠ 0) :
    ‖q ^ k‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq hk

private theorem plus_ne (q : ℂ) (hq : ‖q‖ < 1) (k : ℕ) (hk : k ≠ 0) :
    1 + q ^ k ≠ 0 := by
  intro h
  have he : q ^ k = -1 := by linear_combination h
  have hh := pow_disk q hq k hk
  rw [he] at hh
  norm_num at hh

private theorem head_shift (x Q : ℂ) (n : ℕ) :
    poch x Q (n + 1) = (1 - x) * poch (x * Q) Q n := by
  induction n with
  | zero => simp [poch, Upstream.finiteQPoch_succ, Upstream.finiteQPoch_zero]
  | succ n ih =>
    change Upstream.finiteQPoch x Q (n + 1) =
      (1 - x) * Upstream.finiteQPoch (x * Q) Q n at ih
    change Upstream.finiteQPoch x Q (n + 1 + 1) =
      (1 - x) * Upstream.finiteQPoch (x * Q) Q (n + 1)
    rw [Upstream.finiteQPoch_succ, ih, Upstream.finiteQPoch_succ, pow_succ] <;> ring

private noncomputable def B (q : ℂ) : ℂ :=
  ∑' n : ℕ, q ^ (3 * n ^ 2 + 3 * n + 1) /
    (poch (-q) (q ^ 3) (n + 1) * poch (-(q ^ 2)) (q ^ 3) (n + 1))

/-- The previously proved telescoping identity (12.3.13) at a square
    root of q, with its parameter equal to that root. -/
private theorem B_eq_rank (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    1 - B q = rUnilateral (-q) (q ^ 3) / (1 + q) := by
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq q (by norm_num : 0 < 2)
  have hr0 : r ≠ 0 := by
    intro h
    apply hq0
    simpa [h] using hr.symm
  have hrnorm : ‖r‖ < 1 := by
    have hh : ‖r‖ ^ 2 < 1 := by rw [← norm_pow, hr]; exact hq
    nlinarith [norm_nonneg r]
  have hr6 : r ^ 6 = q ^ 3 := by rw [show 6 = 2 * 3 by norm_num, pow_mul, hr]
  have hr4 : r ^ 5 / r = q ^ 2 := by
    rw [← hr]
    field_simp [hr0] <;> ring
  have hA : ∀ n : ℕ, 1 + r * r * (r ^ 6) ^ n ≠ 0 := by
    intro n
    rw [← pow_two, hr, hr6, ← pow_mul, ← pow_succ']
    exact plus_ne q hq _ (by omega)
  have hB : ∀ n : ℕ, 1 + r ^ 5 / r * (r ^ 6) ^ n ≠ 0 := by
    intro n
    rw [hr4, hr6, ← pow_mul, ← pow_add]
    exact plus_ne q hq _ (by omega)
  have h := RNotes.PartI.Chapter12.Entry_12_3_7.aux_12_3_13
    r r hrnorm hr0 hA hB
  rw [← tsum_mul_left] at h
  have hfirst : (fun n : ℕ => r * (r ^ (6 * n ^ 2 + 6 * n + 1) /
      (poch (-(r * r)) (r ^ 6) (n + 1) *
        poch (-(r ^ 5 / r)) (r ^ 6) (n + 1)))) =
      fun n : ℕ => q ^ (3 * n ^ 2 + 3 * n + 1) /
        (poch (-q) (q ^ 3) (n + 1) * poch (-(q ^ 2)) (q ^ 3) (n + 1)) := by
    funext n
    rw [← pow_two, hr, hr4, hr6, ← mul_div_assoc]
    congr 1
    calc
      r * r ^ (6 * n ^ 2 + 6 * n + 1) =
          r ^ (2 * (3*n^2+3*n+1)) := by
        rw [← pow_succ']
        congr 1
        ring
      _ = q ^ (3*n^2+3*n+1) := by rw [pow_mul, hr]
  have hsecond : (∑' n : ℕ, r ^ (6 * n ^ 2) /
      (poch (-(r * r)) (r ^ 6) (n + 1) * poch (-(r ^ 5 / r)) (r ^ 6) n)) =
      rUnilateral (-q) (q ^ 3) / (1 + q) := by
    unfold rUnilateral RNotes.PartIII.Chapter02.Entry_2_1_2.Rank245.rankUnilateral
    rw [← tsum_div_const]
    apply tsum_congr
    intro n
    rw [← pow_two, hr, hr4, hr6, head_shift]
    have he : r ^ (6 * n ^ 2) = (q ^ 3) ^ (n ^ 2) := by
      rw [← hr6, ← pow_mul]
    rw [he, show q ^ 3 / (-q) = -(q ^ 2) by field_simp [hq0] <;> ring]
    simp only [sub_neg_eq_add]
    simp [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm]
  rw [hfirst, hsecond] at h
  exact h

private def modThree : Fin 3 × ℤ ≃ ℤ :=
  Equiv.ofBijective (fun p => 3 * p.2 + (p.1 : ℤ)) (by
    constructor
    · rintro ⟨i, m⟩ ⟨j, n⟩ h
      change 3 * m + (i : ℤ) = 3 * n + (j : ℤ) at h
      have hi : (i : ℤ) < 3 := by exact_mod_cast i.isLt
      have hj : (j : ℤ) < 3 := by exact_mod_cast j.isLt
      have he : (i : ℤ) = (j : ℤ) := by omega
      apply Prod.ext
      · apply Fin.ext
        exact_mod_cast he
      · omega
    · intro z
      have hz0 : 0 ≤ z % 3 := Int.emod_nonneg z (by norm_num)
      have hz3 : z % 3 < 3 := Int.emod_lt_of_pos z (by norm_num)
      refine ⟨(⟨(z % 3).toNat, (Int.toNat_lt hz0).2 hz3⟩, z / 3), ?_⟩
      change 3 * (z / 3) + ((z % 3).toNat : ℤ) = z
      rw [Int.toNat_of_nonneg hz0]
      exact Int.mul_ediv_add_emod z 3)

private theorem tri_double (n : ℤ) :
    2 * (n * (n + 1) / 2) = n * (n + 1) := by
  obtain ⟨k, hk⟩ := Int.two_dvd_mul_add_one n
  rw [hk]
  omega

private theorem pent_double (n : ℤ) :
    2 * (n * (3*n+1) / 2) = n * (3*n+1) := by
  obtain ⟨k, hk⟩ := Int.two_dvd_mul_add_one n
  have he : n * (3*n+1) = 2 * (3*k-n) := by
    linear_combination 3*hk
  rw [he]
  omega

private theorem f_zpow (q : ℂ) (n : ℤ) :
    fTerm q (-1) n =
      (-1 : ℂ)^n * q^(n*(n+1)/2) / (1+q^n) := by
  unfold fTerm RNotes.PartI.Chapter12.Entry_12_2_2.term
  rw [← zpow_natCast, thetaForwardExponent_cast]
  simp [thetaForwardInteger]

private theorem f_reflect (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (n : ℤ) :
    fTerm q (-1) (-n) = fTerm q (-1) n := by
  rw [f_zpow, f_zpow]
  have htri : (-n)*(-n+1)/2 + n = n*(n+1)/2 := by
    have h1 := tri_double n
    have h2 := tri_double (-n)
    have hh : (-n)*(-n+1) + 2*n = n*(n+1) := by ring
    omega
  have hsign : (-1 : ℂ)^(-n) = (-1 : ℂ)^n := by
    rw [zpow_neg, ← inv_zpow]
    norm_num
  have hn := zpow_ne_zero n hq0
  have hd := RNotes.PartI.Chapter12.Entry_12_2_2.one_add_zpow_ne_zero q hq hq0 n
  rw [hsign, zpow_neg]
  have hi : 1 + (q^n)⁻¹ ≠ 0 := by
    simpa [zpow_neg] using
      RNotes.PartI.Chapter12.Entry_12_2_2.one_add_zpow_ne_zero q hq hq0 (-n)
  have hp : q^((-n)*(-n+1)/2) * q^n = q^(n*(n+1)/2) := by
    rw [← zpow_add₀ hq0, htri]
  rw [← hp]
  generalize q ^ ((-n)*(-n+1)/2) = W
  generalize q ^ n = X at hn hd hi ⊢
  generalize (-1 : ℂ) ^ n = S
  field_simp [hn, hd, hi] <;> ring <;> field_simp [hd] <;> ring

private theorem f_res_zero (q : ℂ) (n : ℤ) :
    fTerm q (-1) (3*n) = rTerm (-1) (q^3) n := by
  rw [f_zpow]
  unfold rTerm RNotes.PartIII.Chapter02.Entry_2_1_2.Rank245.rankTerm
  have h1 := tri_double (3*n)
  have h2 := pent_double n
  have hh : (3*n)*(3*n+1) = 3*(n*(3*n+1)) := by ring
  have he : (3*n)*(3*n+1)/2 = 3*(n*(3*n+1)/2) := by omega
  rw [he, zpow_mul (-1 : ℂ) 3 n,
    zpow_mul q 3 (n*(3*n+1)/2), zpow_mul q 3 n]
  norm_num [zpow_ofNat]

private theorem f_res_one (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (n : ℤ) :
    fTerm q (-1) (3*n+1) = rTerm (-q) (q^3) n - eTerm (q^3) n := by
  rw [f_zpow]
  unfold rTerm eTerm RNotes.PartIII.Chapter02.Entry_2_1_2.Rank245.rankTerm
    RNotes.PartIII.Chapter02.Entry_2_1_2.Rank245.eulerTerm
  have h1 := tri_double (3*n+1)
  have h2 := pent_double n
  have hh : (3*n+1)*(3*n+1+1) = 3*(n*(3*n+1)) + 2*(3*n+1) := by ring
  have he : (3*n+1)*(3*n+1+1)/2 =
      3*(n*(3*n+1)/2) + (3*n+1) := by omega
  have hp : q^(3*n+1) = q*(q^3)^n := by
    rw [zpow_add₀ hq0, zpow_mul, zpow_one]
    norm_num [zpow_ofNat, mul_comm]
  have hd : 1 + q*(q^3)^n ≠ 0 := by
    rw [← hp]
    exact RNotes.PartI.Chapter12.Entry_12_2_2.one_add_zpow_ne_zero q hq hq0 _
  rw [he, zpow_add₀ hq0, zpow_mul, hp, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0),
    zpow_mul (-1 : ℂ) 3 n]
  norm_num [zpow_ofNat]
  generalize q * (q^3)^n = X at hd ⊢
  field_simp [hd] <;> ring

private theorem euler_sum (Q : ℂ) (hQ : ‖Q‖ < 1) :
    eSeries Q = pinf Q Q := by
  have he : pinf Q Q = RNotesQseries.PartI.Ch04.eulerPentagonalInfiniteProduct Q := by
    unfold pinf qPochhammerInfinity RNotesQseries.PartI.Ch04.eulerPentagonalInfiniteProduct
      RNotesQseries.PartI.Ch04.eulerPentagonalProductFactor qPochhammerFactor
    congr 1
    funext n
    ring
  rw [he, RNotesQseries.PartI.Ch04.eulerPentagonalInfiniteProduct_eq_tsum' Q hQ]
  rfl

private theorem euler_summable (Q : ℂ) (hQ : ‖Q‖ < 1) (hQ0 : Q ≠ 0) :
    Summable (eTerm Q) := by
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · apply (summable_geometric_of_lt_one (norm_nonneg Q) hQ).of_norm_bounded
    intro n
    unfold eTerm RNotes.PartIII.Chapter02.Entry_2_1_2.Rank245.eulerTerm
    have hp := pent_double (n : ℤ)
    have hh : (n : ℤ) ≤ (n : ℤ)*(3*(n : ℤ)+1)/2 := by
      cases n with
      | zero => norm_num
      | succ n =>
        push_cast at hp ⊢
        nlinarith [sq_nonneg (n : ℤ)]
    have hnon : 0 ≤ (n : ℤ)*(3*(n : ℤ)+1)/2 := le_trans (by positivity) hh
    rw [norm_mul, norm_zpow, norm_zpow, norm_neg, norm_one, one_zpow, one_mul]
    have hpw : ‖Q‖ ^ ((n : ℤ)*(3*(n : ℤ)+1)/2) =
        ‖Q‖ ^ (((n : ℤ)*(3*(n : ℤ)+1)/2).toNat) := by
      rw [← zpow_natCast, Int.toNat_of_nonneg hnon]
    rw [hpw]
    exact pow_le_pow_of_le_one (norm_nonneg Q) hQ.le (by omega)
  · apply (summable_geometric_of_lt_one (norm_nonneg Q) hQ).of_norm_bounded
    intro n
    unfold eTerm RNotes.PartIII.Chapter02.Entry_2_1_2.Rank245.eulerTerm
    have hp := pent_double (-(n : ℤ))
    have hh : (n : ℤ) ≤ (-(n : ℤ))*(3*(-(n : ℤ))+1)/2 := by
      cases n with
      | zero => norm_num
      | succ n =>
        push_cast at hp ⊢
        nlinarith [sq_nonneg (n : ℤ)]
    have hnon : 0 ≤ (-(n : ℤ))*(3*(-(n : ℤ))+1)/2 := le_trans (by positivity) hh
    rw [norm_mul, norm_zpow, norm_zpow, norm_neg, norm_one, one_zpow, one_mul]
    have hpw : ‖Q‖ ^ ((-(n : ℤ))*(3*(-(n : ℤ))+1)/2) =
        ‖Q‖ ^ (((-(n : ℤ))*(3*(-(n : ℤ))+1)/2).toNat) := by
      rw [← zpow_natCast, Int.toNat_of_nonneg hnon]
    rw [hpw]
    exact pow_le_pow_of_le_one (norm_nonneg Q) hQ.le (by omega)

private theorem f_dissection (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    fSeries q (-1) =
      rSeries (-1) (q^3) + 2 * (rSeries (-q) (q^3) - pinf (q^3) (q^3)) := by
  have hf := RNotes.PartI.Chapter12.Entry_12_2_2.term_summable
    q (-1) hq hq0 (by norm_num)
  have hp : Summable (fun p : Fin 3 × ℤ => fTerm q (-1) (modThree p)) :=
    hf.comp_injective modThree.injective
  have he := euler_summable (q^3) (pow_disk q hq 3 (by decide)) (pow_ne_zero 3 hq0)
  have hinj : Function.Injective (fun n : ℤ => 3*n+1) := by
    intro x y h
    change 3*x+1 = 3*y+1 at h
    omega
  have hrow : Summable (fun n : ℤ => fTerm q (-1) (3*n+1)) :=
    hf.comp_injective hinj
  have hr : Summable (rTerm (-q) (q^3)) := by
    apply (hrow.add he).congr
    intro n
    rw [f_res_one q hq hq0]
    ring
  have hsum1 : (∑' n : ℤ, fTerm q (-1) (3*n+1)) =
      rSeries (-q) (q^3) - pinf (q^3) (q^3) := by
    rw [← euler_sum (q^3) (pow_disk q hq 3 (by decide))]
    unfold rSeries eSeries RNotes.PartIII.Chapter02.Entry_2_1_2.Rank245.rankSeries
      RNotes.PartIII.Chapter02.Entry_2_1_2.Rank245.eulerSeries
    rw [← hr.tsum_sub he]
    exact tsum_congr (f_res_one q hq hq0)
  let e : ℤ ≃ ℤ :=
    ⟨fun n => -n-1, fun n => -n-1,
      by intro n; change -(-n-1)-1 = n; omega,
      by intro n; change -(-n-1)-1 = n; omega⟩
  have hsum2 : (∑' n : ℤ, fTerm q (-1) (3*n+2)) =
      ∑' n : ℤ, fTerm q (-1) (3*n+1) := by
    calc
      _ = ∑' n : ℤ, fTerm q (-1) (3*(e n)+1) := by
        apply tsum_congr
        intro n
        change fTerm q (-1) (3*n+2) = fTerm q (-1) (3*(-n-1)+1)
        rw [show 3*(-n-1)+1 = -(3*n+2) by ring, f_reflect q hq hq0]
      _ = _ := e.tsum_eq (fun n : ℤ => fTerm q (-1) (3*n+1))
  unfold fSeries RNotes.PartI.Chapter12.Entry_12_2_2.series
  rw [← modThree.tsum_eq (fTerm q (-1)), hp.tsum_prod, tsum_fintype, Fin.sum_univ_three]
  change (∑' n : ℤ, fTerm q (-1) (3*n+0)) +
      (∑' n : ℤ, fTerm q (-1) (3*n+1)) +
      (∑' n : ℤ, fTerm q (-1) (3*n+2)) = _
  simp only [add_zero]
  rw [tsum_congr (f_res_zero q), hsum2, hsum1]
  change rSeries (-1) (q^3) + (rSeries (-q) (q^3) - pinf (q^3) (q^3)) +
    (rSeries (-q) (q^3) - pinf (q^3) (q^3)) = _
  ring

private theorem phi_product (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    ramPhi (-q)^2 = pinf q q ^ 2 / pinf (-q) q ^ 2 := by
  have hn : -q ≠ 0 := neg_ne_zero.mpr hq0
  have htheta : ramPhi (-q) = ramanujanTheta (-q) (-q) := by
    unfold ramPhi ramanujanTheta
    apply tsum_congr
    intro n
    rw [thetaTerm_eq_jacobiTerm_of_sq (-q) (-q) (-q) hn hn (by ring)]
    rw [div_self hn, one_zpow, one_mul]
    cases n with
    | ofNat n =>
      change (-q) ^ (n ^ 2) = (-q) ^ ((n : ℤ) ^ 2)
      rw [show (n : ℤ)^2 = ((n^2 : ℕ) : ℤ) by push_cast <;> rfl, zpow_natCast] <;> rfl
    | negSucc n =>
      rw [show Int.negSucc n = -((n+1 : ℕ) : ℤ) by omega, neg_sq]
      norm_cast
  have h := RNotes.PartII.Chapter01.Entry_1_4_9.phiNeg_mul_neg_product q hq
  change ramanujanTheta (-q) (-q) * pinf (-q) q = pinf q q at h
  rw [← htheta] at h
  have hd := qPochhammerInfinity_ne_zero_of_norm_lt_one (-q) q (by simpa using hq) hq
  have hh := (eq_div_iff hd).2 h
  rw [hh, div_pow]

/-- Entry 12.3.6, (12.3.12). -/
theorem entry_12_3_6 (q : ℂ) (hq : ‖q‖ < 1) :
    (∑' n : ℕ, q ^ (3 * n ^ 2) / poch (-(q ^ 3)) (q ^ 3) n ^ 2) =
      4 * (∑' n : ℕ, q ^ (3 * n ^ 2 + 3 * n + 1) /
          (poch (-q) (q ^ 3) (n + 1) * poch (-(q ^ 2)) (q ^ 3) (n + 1))) +
        ramPhi (-q) ^ 2 / pinf (q ^ 3) (q ^ 3) := by
  by_cases hq0 : q = 0
  · subst q
    have hA : (∑' n : ℕ, (0 : ℂ) ^ (3*n^2) /
        poch (-(0 ^ 3)) (0 ^ 3) n ^ 2) = 1 := by
      rw [tsum_eq_single 0]
      · norm_num [poch, Upstream.finiteQPoch_zero]
      · intro n hn
        rw [zero_pow (by positivity : 3*n^2 ≠ 0)]
        simp
    have hB : (∑' n : ℕ, (0 : ℂ) ^ (3*n^2+3*n+1) /
        (poch (-0) (0^3) (n+1) * poch (-(0^2)) (0^3) (n+1))) = 0 := by
      calc
        _ = ∑' _ : ℕ, (0 : ℂ) := by
          apply tsum_congr
          intro n
          rw [zero_pow (by omega : 3*n^2+3*n+1 ≠ 0), zero_div]
        _ = 0 := by simp
    have hphi : ramPhi (0 : ℂ) = 1 := by
      unfold ramPhi
      rw [tsum_eq_single 0]
      · norm_num
      · intro n hn
        exact zero_pow (pow_ne_zero 2 (by simpa using hn))
    rw [hA, hB]
    norm_num [hphi, qPochhammerInfinity, qPochhammerFactor]
  · have hQ := pow_disk q hq 3 (by decide)
    have hQ0 := pow_ne_zero 3 hq0
    have hq1 : -q ≠ 1 := by
      intro he
      have hn := congrArg norm he
      simp at hn
      linarith
    have hqdiv : q^3 / (-q) = -(q^2) := by field_simp [hq0] <;> ring
    have hden (n : ℤ) : 1 - (-q)*(q^3)^n ≠ 0 := by
      have hp : q^(3*n+1) = q*(q^3)^n := by
        rw [zpow_add₀ hq0, zpow_mul, zpow_one]
        norm_num [zpow_ofNat, mul_comm]
      rw [show 1 - (-q)*(q^3)^n = 1+q*(q^3)^n by ring, ← hp]
      exact RNotes.PartI.Chapter12.Entry_12_2_2.one_add_zpow_ne_zero q hq hq0 _
    have hR1 := RNotes.PartIII.Chapter02.Entry_2_1_2.Rank245.rank_identity_unit
      (-1) (q^3) (by norm_num) (by norm_num) hQ hQ0
    have hRq := RNotes.PartIII.Chapter02.Entry_2_1_2.Rank245.rank_identity_gen
      (-q) (q^3) hq1 (neg_ne_zero.mpr hq0) hQ hQ0
      (by rw [show -q*q^3 = -(q^4) by ring, norm_neg]; exact pow_disk q hq 4 (by decide))
      (by rw [hqdiv, norm_neg]; exact pow_disk q hq 2 (by decide)) hden
    have hA : rUnilateral (-1) (q^3) =
        ∑' n : ℕ, q^(3*n^2) / poch (-(q^3)) (q^3) n ^ 2 := by
      unfold rUnilateral RNotes.PartIII.Chapter02.Entry_2_1_2.Rank245.rankUnilateral
      apply tsum_congr
      intro n
      rw [← pow_mul]
      simp [pow_two, neg_one_mul, div_neg, div_one]
    have hB := B_eq_rank q hq hq0
    have hplus := plus_ne q hq 1 (by decide)
    simp only [pow_one] at hplus
    have hB' := (eq_div_iff hplus).1 hB
    have hF := f_dissection q hq hq0
    have hP := RNotes.PartI.Chapter12.Entry_12_2_2.series_neg_one_product q hq hq0
    have hN := qPochhammerInfinity_ne_zero_of_norm_lt_one (-q) q (by simpa using hq) hq
    have hphi := phi_product q hq hq0
    have hD := eulerPochhammerInfinity_ne_zero (q^3) hQ
    change fSeries q (-1) = pinf q q ^ 2 / (2 * pinf (-q) q ^ 2) at hP
    change pinf (-q) q ≠ 0 at hN
    have hP2 : 2 * fSeries q (-1) = pinf q q ^ 2 / pinf (-q) q ^ 2 := by
      rw [hP]
      field_simp [hN] <;> ring
    rw [hF] at hP2
    rw [hphi]
    change _ = 4 * B q + (pinf q q ^ 2 / pinf (-q) q ^ 2) / pinf (q^3) (q^3)
    rw [← hA]
    -- Multiply the target by the nonzero Euler product before combining the
    -- two rank evaluations; no divergent endpoint series is involved.
    have he : pinf (q^3) (q^3) * rUnilateral (-1) (q^3) =
        4 * pinf (q^3) (q^3) * B q + pinf q q ^ 2 / pinf (-q) q ^ 2 := by
      have hR1' : pinf (q^3) (q^3) * rUnilateral (-1) (q^3) =
          2 * rSeries (-1) (q^3) := by
        have htwo : (1 : ℂ) - (-1) = 2 := by norm_num
        simpa only [htwo] using hR1
      have hRq' : pinf (q^3) (q^3) * rUnilateral (-q) (q^3) =
          (1+q) * rSeries (-q) (q^3) := by simpa [sub_neg_eq_add] using hRq
      have hbRank : pinf (q^3) (q^3) * (1-B q) = rSeries (-q) (q^3) := by
        apply mul_left_cancel₀ hplus
        linear_combination pinf (q^3) (q^3) * hB' + hRq'
      linear_combination hR1' + 4*hbRank + hP2
    apply mul_left_cancel₀ hD
    calc
      _ = 4 * pinf (q^3) (q^3) * B q + pinf q q ^ 2 / pinf (-q) q ^ 2 := by
        exact he
      _ = _ := by field_simp [hD, hN] <;> ring

end

end RNotes.PartI.Chapter12.Entry_12_3_6


