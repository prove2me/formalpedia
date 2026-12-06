-- Prove2me | Definitions.hex_81.hex_fc.Def_RNotes_PartIII_Chapter04_Entry_4_2_2
-- name    : RNotes_PartIII_Chapter04_Entry_4_2_2
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T19:44:43.348514+00:00
-- url     : https://prove2.me/theorems/81fc2974-be3b-550f-8690-c7ef3826bbdc
-- title:
--   Lost Notebook formalization support module PartIII.Chapter04.Entry_4_2_2
-- statement:
--   Support module `RNotes.PartIII.Chapter04.Entry_4_2_2` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 20 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartIII.Chapter04.Entry_4_2_2 of the rnote repository at 10f18208.

import Definitions.hex_46.hex_03.Def_RNotes_PartIII_Chapter04_Entry_4_2_1
import Definitions.hex_55.hex_e8.Def_RNotes_PartII_Chapter03_RamanujanOnePsiOne
import Definitions.hex_6b.hex_ad.Def_RNotes_Foundation_CircleCoefficient
import Definitions.hex_78.hex_3c.Def_RNotesQseries_Chapter03
import Definitions.hex_ee.hex_df.Def_RNotes_Foundation_RamanujanTheta
import Definitions.hex_73.hex_f5.Def_RNotes_Foundation_RamanujanThetaProduct
import Definitions.hex_77.hex_97.Def_RNotes_Upstream_JacobiTripleProduct

set_option autoImplicit true
set_option relaxedAutoImplicit true

namespace RNotes.PartIII.Chapter04.Entry_4_2_2

open scoped BigOperators
open RNotes
open RNotes.PartIII.Chapter04.Entry_4_2_1
open Filter Topology

/-- Algebraic identity for L3: (1-a)(a^n - a^(-(n+1))) = aCoeff a n - aCoeff a (n+1).

This is the key algebraic step that makes L3 a term-wise equality (no summability issues). -/
private lemma aCoeff_identity (a : ℂ) (n : ℕ) (ha : a ≠ 0) :
    (1 - a) * (a ^ n - a ^ (-(n + 1 : ℤ))) = aCoeff a n - aCoeff a (n + 1) := by
  simp only [aCoeff]
  rw [zpow_neg, show ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast, inv_pow, inv_pow]
  field_simp
  ring

/-- ρ_k = (-1)^k q^(k(k+1)/2). -/
noncomputable def rho (q : ℂ) (k : ℤ) : ℂ :=
  (-1 : ℂ)^k * q ^ (k*(k+1)/2)

/-- Lambert series side of Entry 4.2.2. -/
noncomputable def entry422RHS (a q : ℂ) : ℂ :=
  ∑' k : ℤ,
    rho q k * (1-a) / (1-a*q^k)

/-! ### Geometric series expansions for the partial fractions

We expand (1-a)/(1-a*q^k) as geometric series in different regimes:
- k ≥ 1: use 1/(1-a*q^k) = Σ_n (a*q^k)^n, valid when ‖a*q^k‖ < 1
- k ≤ -1: rewrite (1-a)/(1-a*q^k) = -(1-a)*a⁻¹*q^(-k)/(1-a⁻¹*q^(-k)) and expand
- k = 0: the term is 1 (since (1-a)/(1-a) = 1 for a ≠ 1)
-/

/-! VERIFIED BY THE MASTER 2026-09-24: lake env lean 编过，0 error 0 sorry。原样粘贴，不要改写。-/

private lemma geometric_series (z : ℂ) (hz : ‖z‖ < 1) :
    (1 - z)⁻¹ = ∑' n : ℕ, z ^ n :=
  (tsum_geometric_of_norm_lt_one hz).symm

private lemma norm_aq_pow_lt_one (a q : ℂ) (k : ℤ) (hk : 1 ≤ k) (hq : ‖q‖ < 1)
    (haq : ‖a * q‖ < 1) : ‖a * q ^ k‖ < 1 := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = (m : ℤ) + 1 := ⟨(k - 1).toNat, by omega⟩
  have h : a * q ^ ((m : ℤ) + 1) = (a * q) * q ^ m := by
    rw [show ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast, pow_succ]
    ring
  rw [h, norm_mul, norm_pow]
  calc ‖a * q‖ * ‖q‖ ^ m ≤ ‖a * q‖ * 1 := by
        gcongr; exact pow_le_one₀ (norm_nonneg _) hq.le
    _ < 1 := by simpa using haq

private lemma partial_fraction_pos (a q : ℂ) (k : ℤ) (hk : 1 ≤ k) (hq : ‖q‖ < 1)
    (haq : ‖a * q‖ < 1) :
    (1 - a) / (1 - a * q ^ k) = (1 - a) * ∑' n : ℕ, (a * q ^ k) ^ n := by
  rw [div_eq_mul_inv, geometric_series _ (norm_aq_pow_lt_one a q k hk hq haq)]

/-! ### Negative k case: k ≤ -1

For k ≤ -1, we rewrite:
(1-a)/(1-a*q^k) = -(1-a)*a⁻¹*q^(-k)/(1-a⁻¹*q^(-k))

Let j = -k ≥ 1. Then:
(1-a)/(1-a*q^(-j)) = -(1-a)*a⁻¹*q^j/(1-a⁻¹*q^j)

Since ‖q/a‖ < 1 and j ≥ 1, we have ‖a⁻¹*q^j‖ < 1, so we can expand
1/(1-a⁻¹*q^j) = Σ_n (a⁻¹*q^j)^n.
-/

/-! VERIFIED BY THE MASTER 2026-09-24: lake env lean 编过，0 error 0 sorry。原样粘贴，不要改写。-/

private lemma norm_a_inv_q_pow_lt_one (a q : ℂ) (k : ℤ) (hk : k ≤ -1)
    (hq : ‖q‖ < 1) (hqa : ‖q / a‖ < 1) : ‖a⁻¹ * q ^ (-k)‖ < 1 := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, -k = (m : ℤ) + 1 := ⟨(-k - 1).toNat, by omega⟩
  have h : a⁻¹ * q ^ (-k) = (q / a) * q ^ m := by
    rw [hm, show ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast, pow_succ]
    ring
  rw [h, norm_mul, norm_pow]
  calc ‖q / a‖ * ‖q‖ ^ m ≤ ‖q / a‖ * 1 := by
        gcongr; exact pow_le_one₀ (norm_nonneg _) hq.le
    _ < 1 := by simpa using hqa

private lemma partial_fraction_neg (a q : ℂ) (k : ℤ) (hk : k ≤ -1) (ha : a ≠ 0) (hq0 : q ≠ 0)
    (hq : ‖q‖ < 1) (hqa : ‖q / a‖ < 1) :
    (1 - a) / (1 - a * q ^ k) =
      -(1 - a) * a⁻¹ * q ^ (-k) * ∑' n : ℕ, (a⁻¹ * q ^ (-k)) ^ n := by
  have hz := norm_a_inv_q_pow_lt_one a q k hk hq hqa
  rw [← geometric_series _ hz]
  have hw : q ^ (-k) ≠ 0 := zpow_ne_zero _ hq0
  have hqk : q ^ k = (q ^ (-k))⁻¹ := by rw [zpow_neg, inv_inv]
  have h1 : 1 - a⁻¹ * q ^ (-k) ≠ 0 := by
    intro h
    have : ‖a⁻¹ * q ^ (-k)‖ = 1 := by
      rw [show a⁻¹ * q ^ (-k) = 1 by linear_combination -h]; simp
    linarith
  have h2 : 1 - a * q ^ k ≠ 0 := by
    rw [hqk]
    intro h
    apply h1
    field_simp at h ⊢
    linear_combination -h
  rw [hqk] at h2 ⊢
  field_simp
  rw [show q ^ (-k) - a = -(a - q ^ (-k)) by ring, div_neg]

/-! ### L3: k=m+1 term + k=-(m+1) term equals the double sum

For fixed m, we show:
rho(q, m+1) * (1-a)/(1-a*q^(m+1)) + rho(q, -(m+1)) * (1-a)/(1-a*q^(-(m+1)))
= -Σ_n (-1)^(m+1) * q^((m+1)(m+2)/2 + (m+1)*n) * (aCoeff a (n+1) - aCoeff a n)
-/

private lemma L3_termwise (a q : ℂ) (m : ℕ) (ha : a ≠ 0) (hq0 : q ≠ 0)
    (hq : ‖q‖ < 1) (haq : ‖a * q‖ < 1) (hqa : ‖q / a‖ < 1) :
    rho q ((m : ℤ) + 1) * (1 - a) / (1 - a * q ^ ((m : ℤ) + 1)) +
    rho q (-(m + 1 : ℤ)) * (1 - a) / (1 - a * q ^ (-(m + 1 : ℤ))) =
    -∑' n : ℕ, ((-1 : ℂ) ^ (m + 1)) * q ^ (((m + 1) * (m + 2)) / 2 + (m + 1) * n) *
      (aCoeff a (n + 1) - aCoeff a n) := by
  have hpos : (1 : ℤ) ≤ (m : ℤ) + 1 := by omega
  have hneg : (-(m + 1 : ℤ)) ≤ -1 := by omega
  have hqj : q ^ ((m : ℤ) + 1) = q ^ (m + 1) := by
    rw [show ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
  have hqnj : q ^ (-(-(m + 1 : ℤ))) = q ^ (m + 1) := by rw [neg_neg]; exact hqj
  have hsgn : (-1 : ℂ) ^ ((m : ℤ) + 1) = (-1) ^ (m + 1) := by
    rw [show ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
  have hsgn' : (-1 : ℂ) ^ (-(m + 1 : ℤ)) = (-1) ^ (m + 1) := by
    rw [zpow_neg, ← inv_zpow, inv_neg, inv_one, hsgn]
  have hT : ((m : ℤ) + 1) * ((m : ℤ) + 1 + 1) / 2 = (((m + 1) * (m + 2) / 2 : ℕ) : ℤ) := by
    rw [Int.natCast_div]; push_cast; ring_nf
  have hT' : (-(m + 1 : ℤ)) * (-(m + 1 : ℤ) + 1) / 2 = ((m * (m + 1) / 2 : ℕ) : ℤ) := by
    rw [Int.natCast_div]; push_cast; ring_nf
  have hρ : rho q ((m : ℤ) + 1) = (-1) ^ (m + 1) * q ^ ((m + 1) * (m + 2) / 2) := by
    rw [rho, hsgn, hT, zpow_natCast]
  have hρ' : rho q (-(m + 1 : ℤ)) = (-1) ^ (m + 1) * q ^ (m * (m + 1) / 2) := by
    rw [rho, hsgn', hT', zpow_natCast]
  have hexp : m * (m + 1) / 2 + (m + 1) = (m + 1) * (m + 2) / 2 := by
    have h1 : (m + 1) * (m + 2) = m * (m + 1) + 2 * (m + 1) := by ring
    rw [h1, Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]
  have hz1 : ‖a * q ^ (m + 1)‖ < 1 := by
    rw [← hqj]; exact norm_aq_pow_lt_one a q _ hpos hq haq
  have hz2 : ‖a⁻¹ * q ^ (m + 1)‖ < 1 := by
    rw [← hqnj]; exact norm_a_inv_q_pow_lt_one a q _ hneg hq hqa
  rw [mul_div_assoc, mul_div_assoc, partial_fraction_pos a q _ hpos hq haq,
    partial_fraction_neg a q _ hneg ha hq0 hq hqa, hqj, hqnj, hρ, hρ']
  have hs1 := (summable_geometric_of_norm_lt_one hz1)
  have hs2 := (summable_geometric_of_norm_lt_one hz2)
  rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left,
    ← Summable.tsum_add (hs1.mul_left _ |>.mul_left _) (hs2.mul_left _ |>.mul_left _),
    ← tsum_neg]
  refine tsum_congr fun n => ?_
  rw [← hexp, pow_add, pow_add, mul_pow, mul_pow, ← pow_mul, inv_pow]
  have hid := aCoeff_identity a n ha
  rw [zpow_neg, show ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast] at hid
  have hid' : aCoeff a (n + 1) - aCoeff a n = -((1 - a) * (a ^ n - (a ^ (n + 1))⁻¹)) := by
    rw [hid]; ring
  rw [hid']
  field_simp
  ring

/-! ### L1: Summability over ℤ

We need to show that the Lambert series is summable over ℤ.
-/

private lemma L1_summable_pos (a q : ℂ) (ha : a ≠ 0) (hq : ‖q‖ < 1) (haq : ‖a * q‖ < 1) :
    Summable (fun m : ℕ => rho q ((m : ℤ) + 1) * (1 - a) / (1 - a * q ^ ((m : ℤ) + 1))) := by
  have hq0 : 0 ≤ ‖q‖ := norm_nonneg q
  have hδ : 0 < 1 - ‖a * q‖ := by linarith
  refine Summable.of_norm_bounded (g := fun m : ℕ => ‖1 - a‖ / (1 - ‖a * q‖) * ‖q‖ ^ m)
    ((summable_geometric_of_lt_one hq0 hq).mul_left _) (fun m => ?_)
  have hexp : ((m : ℤ) + 1) * ((m : ℤ) + 1 + 1) / 2 = (((m + 1) * (m + 2) / 2 : ℕ) : ℤ) := by
    rw [Int.natCast_div]; push_cast; ring_nf
  have hpow : q ^ ((m : ℤ) + 1) = q ^ (m + 1) := by
    rw [show ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
  have hsgn : ‖(-1 : ℂ) ^ ((m : ℤ) + 1)‖ = 1 := by simp
  have hm : m ≤ (m + 1) * (m + 2) / 2 := by
    have : 2 * m ≤ (m + 1) * (m + 2) := by nlinarith
    omega
  have hnum : ‖rho q ((m : ℤ) + 1)‖ ≤ ‖q‖ ^ m := by
    rw [rho, norm_mul, hsgn, one_mul, hexp, zpow_natCast, norm_pow]
    exact pow_le_pow_of_le_one hq0 hq.le hm
  have hden : 1 - ‖a * q‖ ≤ ‖1 - a * q ^ ((m : ℤ) + 1)‖ := by
    rw [hpow]
    have h1 : ‖a * q ^ (m + 1)‖ ≤ ‖a * q‖ := by
      rw [pow_succ, ← mul_assoc, norm_mul (a * q ^ m), norm_mul a, norm_mul a, norm_pow]
      calc ‖a‖ * ‖q‖ ^ m * ‖q‖ ≤ ‖a‖ * 1 * ‖q‖ := by
            gcongr; exact pow_le_one₀ hq0 hq.le
        _ = ‖a‖ * ‖q‖ := by ring
    have h2 := norm_sub_norm_le (1 : ℂ) (a * q ^ (m + 1))
    simp only [norm_one] at h2
    linarith
  rw [norm_div, norm_mul]
  calc ‖rho q ((m : ℤ) + 1)‖ * ‖1 - a‖ / ‖1 - a * q ^ ((m : ℤ) + 1)‖
      ≤ ‖q‖ ^ m * ‖1 - a‖ / (1 - ‖a * q‖) := by
        gcongr
    _ = ‖1 - a‖ / (1 - ‖a * q‖) * ‖q‖ ^ m := by ring

private lemma L1_summable_neg (a q : ℂ) (ha : a ≠ 0) (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (hqa : ‖q / a‖ < 1) :
    Summable (fun m : ℕ => rho q (-(m + 1 : ℤ)) * (1 - a) / (1 - a * q ^ (-(m + 1 : ℤ)))) := by
  have hn0 : 0 ≤ ‖q‖ := norm_nonneg q
  have hqa' : ‖q‖ < ‖a‖ := by
    rw [norm_div, div_lt_one (norm_pos_iff.mpr ha)] at hqa; exact hqa
  have hδ : 0 < ‖a‖ - ‖q‖ := by linarith
  refine Summable.of_norm_bounded (g := fun m : ℕ => ‖1 - a‖ / (‖a‖ - ‖q‖) * ‖q‖ ^ m)
    ((summable_geometric_of_lt_one hn0 hq).mul_left _) (fun m => ?_)
  have hexp : (-(m + 1 : ℤ)) * (-(m + 1 : ℤ) + 1) / 2 = ((m * (m + 1) / 2 : ℕ) : ℤ) := by
    rw [Int.natCast_div]; push_cast; ring_nf
  have hsgn : ‖(-1 : ℂ) ^ (-(m + 1 : ℤ))‖ = 1 := by simp
  have hqj : q ^ (-(m + 1 : ℤ)) = (q ^ (m + 1))⁻¹ := by
    rw [zpow_neg, show ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) by push_cast; ring, zpow_natCast]
  have hpj : q ^ (m + 1) ≠ 0 := pow_ne_zero _ hq0
  have hj : ‖q ^ (m + 1)‖ ≤ ‖q‖ := by
    rw [norm_pow, pow_succ]
    calc ‖q‖ ^ m * ‖q‖ ≤ 1 * ‖q‖ := by gcongr; exact pow_le_one₀ hn0 hq.le
      _ = ‖q‖ := one_mul _
  have hden : ‖a‖ - ‖q‖ ≤ ‖q ^ (m + 1) - a‖ := by
    have h2 := norm_sub_norm_le a (q ^ (m + 1))
    rw [norm_sub_rev] at h2
    linarith
  have hterm : rho q (-(m + 1 : ℤ)) * (1 - a) / (1 - a * q ^ (-(m + 1 : ℤ))) =
      rho q (-(m + 1 : ℤ)) * (1 - a) * q ^ (m + 1) / (q ^ (m + 1) - a) := by
    rw [hqj]
    have hne : q ^ (m + 1) - a ≠ 0 := by
      intro h; have := hden; rw [h, norm_zero] at this; linarith
    field_simp
  have hnum : ‖rho q (-(m + 1 : ℤ))‖ ≤ 1 := by
    rw [rho, norm_mul, hsgn, one_mul, hexp, zpow_natCast, norm_pow]
    exact pow_le_one₀ hn0 hq.le
  have hm : ‖q ^ (m + 1)‖ ≤ ‖q‖ ^ m := by
    rw [norm_pow]; exact pow_le_pow_of_le_one hn0 hq.le (by omega)
  rw [hterm, norm_div, norm_mul, norm_mul]
  calc ‖rho q (-(m + 1 : ℤ))‖ * ‖1 - a‖ * ‖q ^ (m + 1)‖ / ‖q ^ (m + 1) - a‖
      ≤ 1 * ‖1 - a‖ * ‖q‖ ^ m / (‖a‖ - ‖q‖) := by gcongr
    _ = ‖1 - a‖ / (‖a‖ - ‖q‖) * ‖q‖ ^ m := by ring

private lemma L1_summable (a q : ℂ) (ha : a ≠ 0) (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (haq : ‖a * q‖ < 1) (hqa : ‖q / a‖ < 1) :
    Summable (fun k : ℤ => rho q k * (1 - a) / (1 - a * q ^ k)) := by
  have hpos := L1_summable_pos a q ha hq haq
  have hneg := L1_summable_neg a q ha hq0 hq hqa
  exact Summable.of_add_one_of_neg_add_one hpos hneg

/-! ### L2: Split ℤ sum into k=0 + Σ_m [k=m+1, k=-(m+1)]

We use tsum_of_add_one_of_neg_add_one from Mathlib.
-/

private lemma L2_split (a q : ℂ) (ha : a ≠ 0) (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (haq : ‖a * q‖ < 1) (hqa : ‖q / a‖ < 1) :
    entry422RHS a q =
      (rho q 0 * (1 - a) / (1 - a * q ^ 0)) +
      ∑' m : ℕ, (rho q ((m : ℤ) + 1) * (1 - a) / (1 - a * q ^ ((m : ℤ) + 1)) +
                 rho q (-(m + 1 : ℤ)) * (1 - a) / (1 - a * q ^ (-(m + 1 : ℤ)))) := by
  have hp := L1_summable_pos a q ha hq haq
  have hn := L1_summable_neg a q ha hq0 hq hqa
  unfold entry422RHS
  rw [tsum_of_add_one_of_neg_add_one (f := fun k : ℤ => rho q k * (1 - a) / (1 - a * q ^ k))
    (by exact_mod_cast hp) (by exact_mod_cast hn), hp.tsum_add hn]
  simp only [Int.cast_natCast, zpow_zero, pow_zero]
  push_cast
  ring

/-/ ### L4: Assemble all pieces

Using L2_split and L3_termwise, we can now prove entry_4_2_2_to_4_2_1.
-/

private lemma L4_k0_term (a q : ℂ) (ha1 : a ≠ 1) :
    rho q 0 * (1 - a) / (1 - a * q ^ 0) = 1 := by
  simp only [rho, zpow_zero, pow_zero]
  have : 1 - a ≠ 0 := by
    intro h
    apply ha1
    rw [sub_eq_zero] at h
    exact Eq.symm h
  field_simp [this]
  norm_num

/-! ## Proof of Entry 4.2.2 (MASTER 2026-09-25)

Kronecker's identity (Ramanujan's 1ψ1, `RamanujanOnePsiOne.onePsiOne`, at A = a,
B = a q) gives K(a, z) = Σ_n c_n z^n with c_n = (1 - a)/(1 - a q^n) on |q| < |z| < 1.
Multiplying by θ(z) = (q)(q/z)(z) = Σ_k ρ_k z^(-k) (Jacobi triple product,
`Entry_4_2_1.qPoch_ratio_expansion`) gives C · (q)(az)(q/(az)), C = (q)^2/((aq)(q/a)).
The z^0 coefficients are read off by the circle integral
(`Foundation.CircleCoefficient.circle_coeff_gen`): Σ_k ρ_k c_k = C.
-/

section Proof422
open RNotes.PartII.Chapter03.RamanujanOnePsiOne RNotes.PartIII.Basic.QSeries
open Complex Real

lemma fq_shift' (x q : ℂ) (n : ℕ) :
    Upstream.finiteQPoch x q n * (1 - x * q ^ n) = (1 - x) * Upstream.finiteQPoch (x * q) q n := by
  induction n with
  | zero => simp [Upstream.finiteQPoch_zero]
  | succ n ih =>
    rw [Upstream.finiteQPoch_succ, Upstream.finiteQPoch_succ, ← mul_assoc, ← ih]
    ring

/-- Kronecker's identity (1ψ1 at A = a, B = a q) as a bilateral HasSum. -/
theorem kronecker_hasSum (a q z : ℂ) (ha : a ≠ 0) (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (haq : ‖a * q‖ < 1) (hqa : ‖q / a‖ < 1) (hz0 : z ≠ 0) (hz : ‖z‖ < 1) (hqz : ‖q / z‖ < 1) (ha1 : a ≠ 1) :
    HasSum (fun n : ℤ => (1 - a) / (1 - a * q ^ n) * z ^ n)
      (productValue a (a * q) q z) := by
  have hD : Domain a (a * q) q z := by
    refine ⟨hq, hz, ?_, ha, mul_ne_zero ha hq0, hq0, hz0⟩
    rw [show a * q / (a * z) = q / z by field_simp]; exact hqz
  have hden : DenominatorAdmissible a (a * q) q :=
    ⟨fun n => finiteQPoch_ne_zero_of_norm_lt_one _ q haq hq n,
     fun n => finiteQPoch_ne_zero_of_norm_lt_one _ q hqa hq n⟩
  have hpos := (positiveTerm_summable hD hden).hasSum
  have hneg := (negativeTerm_summable hD hden).hasSum
  have hsum := onePsiOne hD hden
  have hqa' : ‖q‖ < ‖a‖ := by
    rw [norm_div, div_lt_one (norm_pos_iff.mpr ha)] at hqa; exact hqa
  have e1 : ∀ n : ℕ, positiveTerm a (a * q) q z n = (1 - a) / (1 - a * q ^ (n : ℤ)) * z ^ (n : ℤ) := by
    intro n
    unfold positiveTerm
    rw [zpow_natCast, zpow_natCast]
    have hB : Upstream.finiteQPoch (a * q) q n ≠ 0 := finiteQPoch_ne_zero_of_norm_lt_one _ q haq hq n
    have h1 : 1 - a * q ^ n ≠ 0 := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp only [pow_zero, mul_one]; exact sub_ne_zero.mpr (Ne.symm ha1)
      · intro h
        have : ‖a * q ^ n‖ < 1 := by
          rw [norm_mul, norm_pow]
          calc ‖a‖ * ‖q‖ ^ n ≤ ‖a‖ * ‖q‖ := by
                gcongr; exact pow_le_of_le_one (norm_nonneg _) hq.le (by omega)
            _ < 1 := by rw [← norm_mul]; exact haq
        rw [show a * q ^ n = 1 by linear_combination -h] at this; simp at this
    have hs := fq_shift' a q n
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_div_iff hB h1]
    linear_combination z ^ n * hs
  have e2 : ∀ m : ℕ, negativeTerm a (a * q) q z m =
      (1 - a) / (1 - a * q ^ (-((m : ℤ) + 1))) * z ^ (-((m : ℤ) + 1)) := by
    intro m
    unfold negativeTerm
    rw [show -((m : ℤ) + 1) = -((m + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_neg,
      zpow_natCast, zpow_natCast, show q / (a * q) = a⁻¹ by field_simp,
      show a * q / (a * z) = q / z by field_simp]
    have hA : Upstream.finiteQPoch (q / a) q m ≠ 0 := finiteQPoch_ne_zero_of_norm_lt_one _ q hqa hq m
    have hfront : Upstream.finiteQPoch a⁻¹ q (m + 1) = (1 - a⁻¹) * Upstream.finiteQPoch (q / a) q m := by
      rw [Upstream.finiteQPoch_succ, fq_shift', show a⁻¹ * q = q / a by ring]
    have hlast : Upstream.finiteQPoch (q / a) q (m + 1) =
        Upstream.finiteQPoch (q / a) q m * (1 - q / a * q ^ m) := Upstream.finiteQPoch_succ _ _ _
    have hqm : ‖q ^ (m + 1)‖ < ‖a‖ := by
      rw [norm_pow]
      calc ‖q‖ ^ (m + 1) ≤ ‖q‖ := pow_le_of_le_one (norm_nonneg _) hq.le (by omega)
        _ < ‖a‖ := hqa'
    have hne1 : q ^ (m + 1) - a ≠ 0 := by
      intro h; rw [sub_eq_zero.mp h] at hqm; exact lt_irrefl _ hqm
    have hne2 : 1 - q / a * q ^ m ≠ 0 := by
      intro h; apply hne1; field_simp at h; linear_combination -h
    have hqp : q ^ (m + 1) ≠ 0 := pow_ne_zero _ hq0
    have hne3 : a - q * q ^ m ≠ 0 := by
      intro h; apply hne1; linear_combination -h
    rw [hfront, hlast]
    have hzm : z ^ (m + 1) ≠ 0 := pow_ne_zero _ hz0
    rw [div_pow]
    field_simp
    ring
  rw [← hsum]
  refine HasSum.of_nat_of_neg_add_one ?_ ?_
  · convert hpos using 1 <;> (try rfl)
    funext n; exact (e1 n).symm
  · convert hneg using 1 <;> (try rfl)
    funext m; rw [e2 m]

lemma int_tri_even' (n : ℤ) : n * (n + 1) = 2 * (n * (n + 1) / 2) := by
  obtain ⟨k, hk⟩ := Int.even_mul_succ_self n
  rw [hk, show k + k = 2 * k by ring, Int.mul_ediv_cancel_left _ (by norm_num)]

/-- Summability of the theta series. -/
theorem summable_theta (w q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    Summable (fun n : ℤ => (-1 : ℂ) ^ n * w ^ n * q ^ (n * (n + 1) / 2)) := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq q (by norm_num : 0 < 2)
  have hs0 : s ≠ 0 := by rintro rfl; apply hq0; simpa using hs.symm
  have hsn : ‖s‖ < 1 := by
    have h1 : ‖s‖ ^ 2 = ‖q‖ := by rw [← norm_pow, hs]
    nlinarith [norm_nonneg s]
  refine (RNotesQseries.PartI.Ch02.summable_jacobiInfiniteSeries_terms s (-w * s) hsn).congr ?_
  intro n
  have he := int_tri_even' n
  rw [← hs, ← zpow_natCast s 2, ← zpow_mul, show (((2 : ℕ) : ℤ)) * (n * (n + 1) / 2) = n ^ 2 + n by
    push_cast; rw [← he]; ring, zpow_add₀ hs0, mul_zpow, neg_eq_neg_one_mul w, mul_zpow]
  ring

end Proof422

open RNotes.PartII.Chapter03.RamanujanOnePsiOne RNotes.PartIII.Basic.QSeries Complex Real in
/-- Entry 4.2.2: partial fraction decomposition.

MASTER 2026-09-24: `ha1 : a ≠ 1` added. The printed (4.2.6), page 72, has
no hypothesis; its k = 0 term ρ₀(1-a)/(1-a) is 1 as a rational function, but in
Lean it is 0/0 = 0, so at a = 1 the Lean sides are 1 and 0 (q = 0.3). This is
the denominator non-degeneracy implicit in the printed notation.

This is the partial fraction form of the double Lambert series.
The proof uses Jacobi triple product and residue calculus.

MASTER 2026-09-24: hq0 added; at q = 0 Lean evaluates 0^(-1) = 0 so the k = -1
term is -(1-a) and entry422RHS 0 = a ≠ 1. -/
theorem entry_4_2_2
    (a q : ℂ)
    (ha : a ≠ 0)
    (ha1 : a ≠ 1)
    (hq : ‖q‖ < 1)
    (hq0 : q ≠ 0)
    (haq : ‖a * q‖ < 1)
    (hqa : ‖q / a‖ < 1) :
    entry421LHS a q = entry422RHS a q := by
  set r : ℝ := (1 + ‖q‖) / 2 with hr
  have hr0 : 0 < r := by rw [hr]; positivity
  have hr1 : r < 1 := by rw [hr]; linarith
  have hqr : ‖q‖ < r := by rw [hr]; linarith
  set c : ℤ → ℂ := fun n => (1 - a) / (1 - a * q ^ n) with hc
  set C : ℂ := qPochhammerInf q q ^ 2 / (qPochhammerInf (a * q) q * qPochhammerInf (q / a) q) with hC
  -- the z^0 coefficient identity
  have key : ∑' k : ℤ, rho q k * c k = C := by
    -- theta and Phi as products
    have hθ : ∀ z : ℂ, z ≠ 0 → (∑' k : ℤ, rho q k * z ^ (-k)) =
        qPochhammerInf q q * qPochhammerInf (z⁻¹ * q) q * qPochhammerInf z q := by
      intro z hz0
      have h := qPoch_ratio_expansion z⁻¹ q (inv_ne_zero hz0) hq
      rw [inv_inv] at h
      rw [h]
      refine tsum_congr fun k => ?_
      simp only [rho, zpow_neg, inv_zpow]
      ring
    have hΦ : ∀ z : ℂ, z ≠ 0 → (∑' j : ℤ, (-1 : ℂ) ^ j * a⁻¹ ^ j * q ^ (j * (j + 1) / 2) * z ^ (-j)) =
        qPochhammerInf q q * qPochhammerInf ((a * z)⁻¹ * q) q * qPochhammerInf (a * z) q := by
      intro z hz0
      have h := qPoch_ratio_expansion (a * z)⁻¹ q (inv_ne_zero (mul_ne_zero ha hz0)) hq
      rw [inv_inv] at h
      rw [h]
      refine tsum_congr fun j => ?_
      simp only [zpow_neg, inv_zpow, mul_inv, mul_zpow]
      ring
    have hK : ∀ z : ℂ, z ≠ 0 → ‖z‖ < 1 → ‖q / z‖ < 1 →
        (∑' n : ℤ, c n * z ^ n) = productValue a (a * q) q z := fun z hz0 hz hqz =>
      (kronecker_hasSum a q z ha hq0 hq haq hqa hz0 hz hqz ha1).tsum_eq
    have hprod : ∀ z : ℂ, z ≠ 0 → ‖z‖ < 1 → ‖q / z‖ < 1 →
        (∑' k : ℤ, rho q k * z ^ (-k)) * (∑' n : ℤ, c n * z ^ n) =
          C * ∑' j : ℤ, (-1 : ℂ) ^ j * a⁻¹ ^ j * q ^ (j * (j + 1) / 2) * z ^ (-j) := by
      intro z hz0 hz hqz
      rw [hθ z hz0, hK z hz0 hz hqz, hΦ z hz0]
      have e : ∀ x y : ℂ, qPochhammerInf x y = RNotes.qPochhammerInfinity x y := fun _ _ => rfl
      simp only [e, productValue, hC]
      rw [show a * q / a = q by field_simp, show q / (a * z) = (a * z)⁻¹ * q by field_simp,
        show a * q / (a * z) = z⁻¹ * q by field_simp]
      have n1 := RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one (a * q) q haq hq
      have n2 := RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one (q / a) q hqa hq
      have n3 := RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one z q hz hq
      have n4 := RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one (z⁻¹ * q) q
        (by rw [show z⁻¹ * q = q / z by ring]; exact hqz) hq
      have n5 : RNotes.qPochhammerInfinity (q * z⁻¹) q ≠ 0 := by rw [mul_comm]; exact n4
      have n6 : RNotes.qPochhammerInfinity (q * a) q ≠ 0 := by rw [mul_comm]; exact n1
      have n7 : RNotes.qPochhammerInfinity (q / z) q ≠ 0 :=
        RNotes.qPochhammerInfinity_ne_zero_of_norm_lt_one _ q hqz hq
      field_simp
    have hrC : ((r : ℂ)) ≠ 0 := by exact_mod_cast hr0.ne'
    have hsθ : Summable (fun k : ℤ => ‖rho q k‖ * r ^ (-k)) := by
      have h := summable_theta ((r : ℂ))⁻¹ q hq hq0
      have hn := (summable_norm_iff (E := ℂ)).mpr h
      refine hn.congr fun k => ?_
      simp only [rho, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, norm_inv,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0, zpow_neg, inv_zpow]
      ring
    have hqr' : ‖q / (r : ℂ)‖ < 1 := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0, div_lt_one hr0]; exact hqr
    have hrn : ‖(r : ℂ)‖ < 1 := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]; exact hr1
    have hsc : Summable (fun n : ℤ => ‖c n‖ * r ^ n) := by
      have h := (kronecker_hasSum a q (r : ℂ) ha hq0 hq haq hqa hrC hrn hqr' ha1).summable
      have hn := (summable_norm_iff (E := ℂ)).mpr h
      refine hn.congr fun n => ?_
      simp only [norm_mul, norm_zpow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0]
      rfl
    have hsΦ : Summable (fun j : ℤ =>
        ‖C * ((-1 : ℂ) ^ j * a⁻¹ ^ j * q ^ (j * (j + 1) / 2))‖ * r ^ (-j)) := by
      have h := summable_theta (a * (r : ℂ))⁻¹ q hq hq0
      have hn := ((summable_norm_iff (E := ℂ)).mpr h).mul_left ‖C‖
      refine hn.congr fun j => ?_
      simp only [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, norm_inv,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0, zpow_neg, inv_zpow, mul_inv, mul_zpow]
      ring
    have hsP : Summable (fun p : ℤ × ℤ => ‖rho q p.1 * c p.2‖ * r ^ (p.2 - p.1)) := by
      have h := Summable.mul_of_nonneg hsθ hsc (fun k => by positivity) (fun n => by positivity)
      refine h.congr fun p => ?_
      rw [norm_mul, zpow_sub₀ hr0.ne', div_eq_mul_inv, ← zpow_neg]
      ring
    -- the two circle integrals
    have hzon : ∀ z ∈ Metric.sphere (0 : ℂ) r, z ≠ 0 ∧ ‖z‖ < 1 ∧ ‖q / z‖ < 1 := by
      intro z hz
      have hzr : ‖z‖ = r := by simpa using hz
      have hz0 : z ≠ 0 := by rintro rfl; simp at hzr; linarith
      refine ⟨hz0, by rw [hzr]; exact hr1, ?_⟩
      rw [norm_div, hzr, div_lt_one hr0]; exact hqr
    have hL : (∮ z in C(0, r), ((∑' k : ℤ, rho q k * z ^ (-k)) * (∑' n : ℤ, c n * z ^ n)) * z⁻¹) =
        2 * π * I * ∑' p : ℤ × ℤ, if p.2 - p.1 = 0 then rho q p.1 * c p.2 else 0 := by
      rw [← RNotes.Foundation.CircleCoefficient.circle_coeff_gen (fun p : ℤ × ℤ => rho q p.1 * c p.2)
        (fun p => p.2 - p.1) hr0 hsP]
      apply circleIntegral.integral_congr hr0.le
      intro z hz
      obtain ⟨hz0, -, -⟩ := hzon z hz
      have hzr : ‖z‖ = r := by simpa using hz
      have hf : Summable fun k : ℤ => ‖rho q k * z ^ (-k)‖ :=
        hsθ.congr fun k => by rw [norm_mul, norm_zpow, hzr]
      have hg : Summable fun n : ℤ => ‖c n * z ^ n‖ :=
        hsc.congr fun n => by rw [norm_mul, norm_zpow, hzr]
      simp only
      rw [tsum_mul_tsum_of_summable_norm hf hg]
      congr 1
      refine tsum_congr fun p => ?_
      rw [zpow_sub₀ hz0, zpow_neg]
      field_simp
    have hR : (∮ z in C(0, r), (C * ∑' j : ℤ, (-1 : ℂ) ^ j * a⁻¹ ^ j * q ^ (j * (j + 1) / 2) *
        z ^ (-j)) * z⁻¹) = 2 * π * I * C := by
      have h := RNotes.Foundation.CircleCoefficient.circle_coeff_gen
        (fun j : ℤ => C * ((-1 : ℂ) ^ j * a⁻¹ ^ j * q ^ (j * (j + 1) / 2))) (fun j => -j) hr0 hsΦ
      rw [tsum_eq_single 0 (fun j hj => by rw [if_neg (neg_ne_zero.mpr hj)])] at h
      norm_num at h
      rw [← h]
      apply circleIntegral.integral_congr hr0.le
      intro z hz
      simp only
      rw [← tsum_mul_left]
      congr 1
      refine tsum_congr fun j => ?_
      rw [zpow_neg, inv_zpow]
      ring
    have hLR := hL.symm.trans ((circleIntegral.integral_congr hr0.le fun z hz => by
      obtain ⟨hz0, hz1, hqz⟩ := hzon z hz
      rw [hprod z hz0 hz1 hqz]).trans hR)
    have hdiag : (∑' p : ℤ × ℤ, if p.2 - p.1 = 0 then rho q p.1 * c p.2 else 0) =
        ∑' k : ℤ, rho q k * c k := by
      have hgs : Summable fun p : ℤ × ℤ => if p.2 - p.1 = 0 then rho q p.1 * c p.2 else 0 := by
        refine Summable.of_norm_bounded hsP fun p => ?_
        split_ifs with h
        · rw [h, zpow_zero, mul_one]
        · rw [norm_zero]; positivity
      rw [hgs.tsum_prod]
      refine tsum_congr fun k => ?_
      rw [tsum_eq_single k (fun n hn => if_neg (by omega))]
      simp
    have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, Complex.I_ne_zero]
    rw [← hdiag]
    exact mul_left_cancel₀ h2pi hLR
  unfold entry421LHS entry422RHS
  rw [← hC, ← key]
  refine tsum_congr fun k => ?_
  simp only [hc]; ring

/-- Entry 4.2.2 implies Entry 4.2.1 after expanding the partial fractions.

MASTER 2026-09-24: added `ha1`, `haq`, `hqa`. Without the range hypothesis the
statement is FALSE (a = 3, q = 0.5: -2.2716533 vs 0.1283467; a = 10, q = 0.3:
-3.0255524 vs -1.3972019), and at a = 1 the sides are 0 vs 1.

MASTER 2026-09-24: hq0 added; at q = 0 Lean evaluates 0^(-1) = 0 so the k = -1
term is -(1-a) and entry422RHS 0 = a ≠ 1. -/
theorem entry_4_2_2_to_4_2_1
    (a q : ℂ)
    (ha : a ≠ 0)
    (ha1 : a ≠ 1)
    (hq : ‖q‖ < 1)
    (hq0 : q ≠ 0)
    (haq : ‖a * q‖ < 1)
    (hqa : ‖q / a‖ < 1) :
    entry422RHS a q = entry421RHS a q := by
  -- Step 1: Split ℤ sum into k=0 + Σ_m [k=m+1, k=-(m+1)]
  rw [L2_split a q ha hq0 hq haq hqa]
  -- Step 2: k=0 term equals 1
  rw [L4_k0_term a q ha1]
  -- Step 3: Apply L3_termwise to each m
  rw [tsum_congr fun m => by
    rw [L3_termwise a q m ha hq0 hq haq hqa]]
  -- Step 4: Rearrange: 1 + Σ_m (-Σ_n ...) = 1 - Σ_m Σ_n ...
  have h1 : (∑' m : ℕ, -∑' n : ℕ, (-1 : ℂ) ^ (m + 1) * q ^ ((m + 1) * (m + 2) / 2 + (m + 1) * n) * (aCoeff a (n + 1) - aCoeff a n)) =
      -(∑' m : ℕ, ∑' n : ℕ, (-1 : ℂ) ^ (m + 1) * q ^ ((m + 1) * (m + 2) / 2 + (m + 1) * n) * (aCoeff a (n + 1) - aCoeff a n)) := by
    rw [tsum_neg]
  rw [h1]
  -- Step 5: Unfold entry421RHS to match
  unfold entry421RHS
  rfl

end RNotes.PartIII.Chapter04.Entry_4_2_2


