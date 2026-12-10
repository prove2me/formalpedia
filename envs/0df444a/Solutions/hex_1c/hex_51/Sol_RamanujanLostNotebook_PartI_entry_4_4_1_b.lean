-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_4_4_1_b
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-10T19:22:38.140005+00:00
-- url     : https://prove2.me/submissions/2c9a3db1-589e-4251-89a6-4249853b9f6f

import Definitions.hex_1a.hex_48.Def_RamanujanLostNotebook_PartI_ch04_ch04C
import Definitions.hex_2c.hex_c9.Def_RamanujanLostNotebook_PartI_ch04_ch04QuadraticLambertTerm
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Theorems.hex_69.hex_25.Thm_RamanujanLostNotebook_PartI_entry_4_4_1_a
import Definitions.hex_81.hex_fc.Def_RNotes_PartIII_Chapter04_Entry_4_2_2
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_4_4_1_b`

Title: Cubic reciprocal as a Lambert quotient.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 4, Entry 4.4.1, p. 117, eq. (4.4.2).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI
open scoped BigOperators
open Filter Topology

noncomputable section

set_option maxHeartbeats 1000000

/-- Two-variable kernel `q^(j(n+m)+5nm)`. -/
private def e441bF (j : ℕ) (q : ℂ) (p : ℕ × ℕ) : ℂ :=
  q ^ (j * (p.1 + p.2) + 5 * (p.1 * p.2))

private lemma e441b_norm_pow_lt (q : ℂ) (hq : ‖q‖ < 1) {N : ℕ} (hN : N ≠ 0) :
    ‖q ^ N‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq hN

private lemma e441b_one_sub_ne (x : ℂ) (hx : ‖x‖ < 1) : 1 - x ≠ 0 := by
  intro h
  have hx1 : x = 1 := (sub_eq_zero.mp h).symm
  rw [hx1, norm_one] at hx
  exact lt_irrefl _ hx

private lemma e441b_summable (q : ℂ) (hq : ‖q‖ < 1) (j : ℕ) (hj : 0 < j) :
    Summable (e441bF j q) := by
  have hg : Summable (fun n : ℕ => ‖q‖ ^ n) :=
    summable_geometric_of_lt_one (norm_nonneg _) hq
  refine Summable.of_norm_bounded
    (Summable.mul_of_nonneg hg hg (fun n => pow_nonneg (norm_nonneg q) n)
      (fun n => pow_nonneg (norm_nonneg q) n)) ?_
  rintro ⟨n, m⟩
  simp only [e441bF, norm_pow]
  rw [← pow_add]
  apply pow_le_pow_of_le_one (norm_nonneg _) hq.le
  have hj1 : 1 ≤ j := by omega
  have h1 : n ≤ j * n := le_mul_of_one_le_left (Nat.zero_le n) hj1
  have h2 : m ≤ j * m := le_mul_of_one_le_left (Nat.zero_le m) hj1
  calc n + m ≤ j * n + j * m := Nat.add_le_add h1 h2
    _ = j * (n + m) := (Nat.mul_add j n m).symm
    _ ≤ j * (n + m) + 5 * (n * m) := Nat.le_add_right _ _

/-- Row sums: geometric series in `m`. -/
private lemma e441b_row (q : ℂ) (hq : ‖q‖ < 1) (j : ℕ) (hj : 0 < j) (n : ℕ) :
    HasSum (fun m : ℕ => e441bF j q (n, m)) (q ^ (j * n) / (1 - q ^ (5 * n + j))) := by
  have hx : ‖q ^ (5 * n + j)‖ < 1 := e441b_norm_pow_lt q hq (by omega)
  have hfun : (fun m : ℕ => e441bF j q (n, m)) =
      fun m : ℕ => q ^ (j * n) * (q ^ (5 * n + j)) ^ m := by
    funext m
    simp only [e441bF]
    rw [← pow_mul, ← pow_add]
    congr 1
    ring
  rw [hfun, div_eq_mul_inv]
  exact (hasSum_geometric_of_norm_lt_one hx).mul_left _

/-- `(k, a) ↦ (k + a⁺, k + a⁻)`, inverse `(n, m) ↦ (min n m, n - m)`. -/
private def e441bE : ℕ × ℤ ≃ ℕ × ℕ where
  toFun p := (p.1 + p.2.toNat, p.1 + (-p.2).toNat)
  invFun p := (min p.1 p.2, (p.1 : ℤ) - p.2)
  left_inv := by
    rintro ⟨k, a⟩
    refine Prod.ext ?_ ?_ <;> dsimp only <;> omega
  right_inv := by
    rintro ⟨n, m⟩
    refine Prod.ext ?_ ?_ <;> dsimp only <;> omega

private lemma e441b_exp (j k u v : ℕ) (h : u * v = 0) :
    j * ((k + u) + (k + v)) + 5 * ((k + u) * (k + v)) =
      (5 * k ^ 2 + 2 * j * k) + (5 * k + j) * (u + v) := by
  rcases Nat.mul_eq_zero.mp h with rfl | rfl <;> ring

private lemma e441b_diag_val (j : ℕ) (q : ℂ) (k : ℕ) (a : ℤ) :
    e441bF j q (e441bE (k, a)) =
      q ^ (5 * k ^ 2 + 2 * j * k) * (q ^ (5 * k + j)) ^ a.natAbs := by
  have h0 : a.toNat * (-a).toNat = 0 := by
    rcases le_total 0 a with h | h
    · have h' : (-a).toNat = 0 := by omega
      rw [h', Nat.mul_zero]
    · have h' : a.toNat = 0 := by omega
      rw [h', Nat.zero_mul]
  have h1 : a.natAbs = a.toNat + (-a).toNat := by omega
  show q ^ (j * ((k + a.toNat) + (k + (-a).toNat)) +
      5 * ((k + a.toNat) * (k + (-a).toNat))) = _
  rw [e441b_exp j k _ _ h0, h1, pow_add, pow_mul]

/-- `∑_{a∈ℤ} x^|a| = (1+x)/(1-x)`. -/
private lemma e441b_int_geom (x : ℂ) (hx : ‖x‖ < 1) :
    HasSum (fun a : ℤ => x ^ a.natAbs) ((1 + x) / (1 - x)) := by
  have h1 : HasSum (fun n : ℕ => x ^ ((n : ℤ).natAbs)) (1 - x)⁻¹ := by
    simpa using hasSum_geometric_of_norm_lt_one hx
  have h2 : HasSum (fun n : ℕ => x ^ ((-((n : ℤ) + 1)).natAbs)) (x * (1 - x)⁻¹) := by
    have hn : ∀ n : ℕ, (-((n : ℤ) + 1)).natAbs = n + 1 := fun n => by omega
    simp only [hn, pow_succ']
    exact (hasSum_geometric_of_norm_lt_one hx).mul_left x
  convert HasSum.of_nat_of_neg_add_one (f := fun a : ℤ => x ^ a.natAbs) h1 h2 using 1
  rw [div_eq_mul_inv, add_mul, one_mul]

private lemma e441b_quad_eq (j : ℕ) (q : ℂ) (k : ℕ) :
    ch04QuadraticLambertTerm j q (k : ℤ) =
      q ^ (5 * k ^ 2 + 2 * j * k) * ((1 + q ^ (5 * k + j)) / (1 - q ^ (5 * k + j))) := by
  have h1 : (5 * (k : ℤ) ^ 2 + 2 * (j : ℤ) * (k : ℤ)) =
      ((5 * k ^ 2 + 2 * j * k : ℕ) : ℤ) := by norm_cast
  have h2 : (5 * (k : ℤ) + (j : ℤ)) = ((5 * k + j : ℕ) : ℤ) := by norm_cast
  rw [ch04QuadraticLambertTerm, h1, h2, zpow_natCast, zpow_natCast, mul_div_assoc]

/-- Diagonal-level sums: fibre over `k = min n m`. -/
private lemma e441b_diag (q : ℂ) (hq : ‖q‖ < 1) (j : ℕ) (hj : 0 < j) (k : ℕ) :
    HasSum (fun a : ℤ => e441bF j q (e441bE (k, a)))
      (ch04QuadraticLambertTerm j q (k : ℤ)) := by
  have hx : ‖q ^ (5 * k + j)‖ < 1 := e441b_norm_pow_lt q hq (by omega)
  rw [e441b_quad_eq]
  simp only [e441b_diag_val]
  exact (e441b_int_geom _ hx).mul_left _

/-- The Lambert transformation (Lemma 4.4.1, eq. 4.4.3), unilateral form. -/
private theorem e441b_lambert (q : ℂ) (hq : ‖q‖ < 1) (j : ℕ) (hj : 0 < j) :
    HasSum (fun n : ℕ => q ^ (j * n) / (1 - q ^ (5 * n + j)))
      (∑' n : ℕ, ch04QuadraticLambertTerm j q (n : ℤ)) := by
  have hF := (e441b_summable q hq j hj).hasSum
  have hrow := hF.prod_fiberwise (e441b_row q hq j hj)
  have hdiag : HasSum (fun k : ℕ => ch04QuadraticLambertTerm j q (k : ℤ))
      (∑' p, e441bF j q p) :=
    (e441bE.hasSum_iff.mpr hF).prod_fiberwise (fun k => e441b_diag q hq j hj k)
  rw [hdiag.tsum_eq]
  exact hrow

private lemma e441b_neg_term1 (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (k : ℕ) :
    ch04LambertTerm 5 1 1 q (-(k+1)) = -q^3 * (q^(4*k) / (1 - q^(5*k+4))) := by
  have hx : ‖q ^ (5*k+4)‖ < 1 := e441b_norm_pow_lt q hq (by omega)
  have hden : 1 - q ^ (5*k+4) ≠ 0 := e441b_one_sub_ne _ hx
  have hqpow : q ^ (5*k+4) ≠ 0 := pow_ne_zero _ hq0
  unfold ch04LambertTerm
  rw [show (((1:ℕ):ℤ) * (-(k+1) : ℤ)) = -((k+1 : ℕ) : ℤ) by push_cast; ring,
      show (((5:ℕ):ℤ) * (-(k+1) : ℤ) + ((1:ℕ):ℤ)) = -((5*k+4 : ℕ) : ℤ) by push_cast; ring]
  rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
  field_simp [hq0, hden, hqpow]
  have hx : q^(5*k+4) - 1 ≠ 0 := by
    intro h; exact hden (by rw [sub_eq_zero]; exact (sub_eq_zero.mp h).symm)
  rw [div_eq_iff hx]
  ring

/-- The bilateral Lambert sum for `j=1` equals `S1 - q^3 S4`. -/
private theorem e441b_B1 (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    (∑' n : ℤ, ch04LambertTerm 5 1 1 q n) =
      (∑' n : ℕ, ch04QuadraticLambertTerm 1 q (n : ℤ)) -
        q ^ 3 * (∑' n : ℕ, ch04QuadraticLambertTerm 4 q (n : ℤ)) := by
  have hsum : Summable (ch04LambertTerm 5 1 1 q) := (entry_4_4_1_a q hq hq0).2.2.1
  have hsum1 : Summable (fun n : ℕ => ch04LambertTerm 5 1 1 q n) :=
    hsum.comp_injective (fun a b h => Nat.cast_injective h)
  have hsum2 : Summable (fun n : ℕ => ch04LambertTerm 5 1 1 q (-(n+1))) :=
    hsum.comp_injective (fun a b h => by omega)
  rw [tsum_of_nat_of_neg_add_one hsum1 hsum2]
  have hneg : (∑' n : ℕ, ch04LambertTerm 5 1 1 q (-(n+1))) =
      -q^3 * (∑' n : ℕ, ch04QuadraticLambertTerm 4 q (n : ℤ)) := by
    have hcongr : (∑' n : ℕ, ch04LambertTerm 5 1 1 q (-(n+1))) =
        ∑' n : ℕ, -q^3 * (q^(4*n) / (1 - q^(5*n+4))) := by
      exact tsum_congr (fun n => e441b_neg_term1 q hq hq0 n)
    rw [hcongr, tsum_mul_left]
    congr 1
    exact (e441b_lambert q hq 4 (by decide)).tsum_eq
  have hpos : (∑' n : ℕ, ch04LambertTerm 5 1 1 q n) =
      ∑' n : ℕ, ch04QuadraticLambertTerm 1 q (n : ℤ) := by
    have hfun : (fun n : ℕ => ch04LambertTerm 5 1 1 q n) =
        fun n : ℕ => q ^ (1 * n) / (1 - q ^ (5 * n + 1)) := by
      funext n
      simp only [ch04LambertTerm]
      rw [show (((1:ℕ):ℤ) * (n:ℤ)) = ((1*n:ℕ):ℤ) by push_cast; ring,
          show (((5:ℕ):ℤ) * (n:ℤ) + ((1:ℕ):ℤ)) = ((5*n+1:ℕ):ℤ) by push_cast; ring]
      rw [zpow_natCast, zpow_natCast]
    rw [hfun]
    exact (e441b_lambert q hq 1 (by decide)).tsum_eq
  rw [hpos, hneg]
  ring

private lemma e441b_neg_term2 (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (k : ℕ) :
    ch04LambertTerm 5 2 2 q (-(k+1)) = -q * (q^(3*k) / (1 - q^(5*k+3))) := by
  have hx : ‖q ^ (5*k+3)‖ < 1 := e441b_norm_pow_lt q hq (by omega)
  have hden : 1 - q ^ (5*k+3) ≠ 0 := e441b_one_sub_ne _ hx
  have hqpow : q ^ (5*k+3) ≠ 0 := pow_ne_zero _ hq0
  unfold ch04LambertTerm
  rw [show (((2:ℕ):ℤ) * (-(k+1) : ℤ)) = -((2*k+2 : ℕ) : ℤ) by push_cast; ring,
      show (((5:ℕ):ℤ) * (-(k+1) : ℤ) + ((2:ℕ):ℤ)) = -((5*k+3 : ℕ) : ℤ) by push_cast; ring]
  rw [zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
  field_simp [hq0, hden, hqpow]
  have hx : q^(5*k+3) - 1 ≠ 0 := by
    intro h; exact hden (by rw [sub_eq_zero]; exact (sub_eq_zero.mp h).symm)
  rw [div_eq_iff hx]
  ring

/-- The bilateral Lambert sum for `j=2` equals `S2 - q S3`. -/
private theorem e441b_B2 (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    (∑' n : ℤ, ch04LambertTerm 5 2 2 q n) =
      (∑' n : ℕ, ch04QuadraticLambertTerm 2 q (n : ℤ)) -
        q * (∑' n : ℕ, ch04QuadraticLambertTerm 3 q (n : ℤ)) := by
  have hsum : Summable (ch04LambertTerm 5 2 2 q) := (entry_4_4_1_a q hq hq0).2.1
  have hsum1 : Summable (fun n : ℕ => ch04LambertTerm 5 2 2 q n) :=
    hsum.comp_injective (fun a b h => Nat.cast_injective h)
  have hsum2 : Summable (fun n : ℕ => ch04LambertTerm 5 2 2 q (-(n+1))) :=
    hsum.comp_injective (fun a b h => by omega)
  rw [tsum_of_nat_of_neg_add_one hsum1 hsum2]
  have hneg : (∑' n : ℕ, ch04LambertTerm 5 2 2 q (-(n+1))) =
      -q * (∑' n : ℕ, ch04QuadraticLambertTerm 3 q (n : ℤ)) := by
    have hcongr : (∑' n : ℕ, ch04LambertTerm 5 2 2 q (-(n+1))) =
        ∑' n : ℕ, -q * (q^(3*n) / (1 - q^(5*n+3))) := by
      exact tsum_congr (fun n => e441b_neg_term2 q hq hq0 n)
    rw [hcongr, tsum_mul_left]
    congr 1
    exact (e441b_lambert q hq 3 (by decide)).tsum_eq
  have hpos : (∑' n : ℕ, ch04LambertTerm 5 2 2 q n) =
      ∑' n : ℕ, ch04QuadraticLambertTerm 2 q (n : ℤ) := by
    have hfun : (fun n : ℕ => ch04LambertTerm 5 2 2 q n) =
        fun n : ℕ => q ^ (2 * n) / (1 - q ^ (5 * n + 2)) := by
      funext n
      simp only [ch04LambertTerm]
      rw [show (((2:ℕ):ℤ) * (n:ℤ)) = ((2*n:ℕ):ℤ) by push_cast; ring,
          show (((5:ℕ):ℤ) * (n:ℤ) + ((2:ℕ):ℤ)) = ((5*n+2:ℕ):ℤ) by push_cast; ring]
      rw [zpow_natCast, zpow_natCast]
    rw [hfun]
    exact (e441b_lambert q hq 2 (by decide)).tsum_eq
  rw [hpos, hneg]
  ring

private lemma e441b_quad_summable (q : ℂ) (hq : ‖q‖ < 1) (j : ℕ) (hj : 0 < j) :
    Summable (fun n : ℕ => ch04QuadraticLambertTerm j q (n : ℤ)) := by
  have hF := (e441b_summable q hq j hj).hasSum
  exact ((e441bE.hasSum_iff.mpr hF).prod_fiberwise (fun k => e441b_diag q hq j hj k)).summable

end
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open scoped BigOperators
open Filter Topology
set_option maxHeartbeats 1000000
theorem solution (q : ℂ) (hq : ‖q‖ < 1) :
    ch04C q ≠ 0 ∧ Summable (fun n : ℕ => ch04QuadraticLambertTerm 1 q (n : ℤ)) ∧
    Summable (fun n : ℕ => ch04QuadraticLambertTerm 2 q (n : ℤ)) ∧
    Summable (fun n : ℕ => ch04QuadraticLambertTerm 3 q (n : ℤ)) ∧
    Summable (fun n : ℕ => ch04QuadraticLambertTerm 4 q (n : ℤ)) ∧
    ((∑' n : ℕ, ch04QuadraticLambertTerm 1 q (n : ℤ)) - q ^ 3 * (∑' n : ℕ, ch04QuadraticLambertTerm 4 q (n : ℤ))) ≠ 0 ∧ 1 / ch04C q ^ 3 = ((∑' n : ℕ, ch04QuadraticLambertTerm 2 q (n : ℤ)) - q * (∑' n : ℕ, ch04QuadraticLambertTerm 3 q (n : ℤ))) / ((∑' n : ℕ, ch04QuadraticLambertTerm 1 q (n : ℤ)) - q ^ 3 * (∑' n : ℕ, ch04QuadraticLambertTerm 4 q (n : ℤ))) := by
  by_cases hq0 : q = 0
  · subst hq0
    have hterm (j : ℕ) (b : ℕ) (hb : b ≠ 0) : ch04QuadraticLambertTerm j 0 (b : ℤ) = 0 := by
      have hpos : (5 * (b:ℤ)^2 + 2 * (j:ℤ) * b) ≠ 0 := by
        have hb1 : (1:ℤ) ≤ b := by omega
        nlinarith [sq_nonneg (b:ℤ)]
      simp [ch04QuadraticLambertTerm, zero_zpow _ hpos]
    have hS (j : ℕ) (hj : 0 < j) : (∑' n : ℕ, ch04QuadraticLambertTerm j 0 (n : ℤ)) = 1 := by
      rw [tsum_eq_single 0 (fun b hb => hterm j b hb)]
      simp [ch04QuadraticLambertTerm, hj.ne']
    have hs (j : ℕ) (hj : 0 < j) : Summable (fun n : ℕ => ch04QuadraticLambertTerm j 0 (n : ℤ)) := by
      apply summable_of_ne_finset_zero (s := {0})
      intro b hb
      exact hterm j b (by simpa using hb)
    have hC0 : ch04C 0 = 1 := by
      simp [ch04C, qPochInf]
    have hC : ch04C 0 ≠ 0 := by rw [hC0]; norm_num
    refine ⟨hC, hs 1 (by decide), hs 2 (by decide), hs 3 (by decide), hs 4 (by decide), ?_, ?_⟩
    · rw [hS 1 (by decide), hS 4 (by decide)]
      norm_num
    · rw [hS 1 (by decide), hS 2 (by decide), hS 3 (by decide), hS 4 (by decide), hC0]
      norm_num
  · have hA := entry_4_4_1_a q hq hq0
    have hC : ch04C q ≠ 0 := hA.1
    have hs1 : Summable (fun n : ℕ => ch04QuadraticLambertTerm 1 q (n : ℤ)) :=
      e441b_quad_summable q hq 1 (by decide)
    have hs2 : Summable (fun n : ℕ => ch04QuadraticLambertTerm 2 q (n : ℤ)) :=
      e441b_quad_summable q hq 2 (by decide)
    have hs3 : Summable (fun n : ℕ => ch04QuadraticLambertTerm 3 q (n : ℤ)) :=
      e441b_quad_summable q hq 3 (by decide)
    have hs4 : Summable (fun n : ℕ => ch04QuadraticLambertTerm 4 q (n : ℤ)) :=
      e441b_quad_summable q hq 4 (by decide)
    have hB1 := e441b_B1 q hq hq0
    have hB2 := e441b_B2 q hq hq0
    have hne : (∑' n : ℤ, ch04LambertTerm 5 1 1 q n) ≠ 0 := hA.2.2.2.1
    have hden : ((∑' n : ℕ, ch04QuadraticLambertTerm 1 q (n : ℤ)) -
        q ^ 3 * (∑' n : ℕ, ch04QuadraticLambertTerm 4 q (n : ℤ))) ≠ 0 := by
      rw [← hB1]
      exact hne
    refine ⟨hC, hs1, hs2, hs3, hs4, hden, ?_⟩
    rw [← hB1, ← hB2]
    exact hA.2.2.2.2
