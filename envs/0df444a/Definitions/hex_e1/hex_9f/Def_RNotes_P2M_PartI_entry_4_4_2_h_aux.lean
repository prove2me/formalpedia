-- Prove2me | Definitions.hex_e1.hex_9f.Def_RNotes_P2M_PartI_entry_4_4_2_h_aux
-- name    : RNotes_P2M_PartI_entry_4_4_2_h_aux
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-10T20:13:08.190817+00:00
-- url     : https://prove2.me/theorems/e19f14c8-67da-513e-809a-dd6393a92c36
-- title:
--   Lost Notebook formalization support module P2M.PartI.entry_4_4_2_h_aux
-- statement:
--   Support module `RNotes.P2M.PartI.entry_4_4_2_h_aux` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 17 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.entry_4_4_2_h_aux of the rnote repository at 0b235231.

import Definitions.hex_2c.hex_c9.Def_RamanujanLostNotebook_PartI_ch04_ch04QuadraticLambertTerm
import Definitions.hex_b4.hex_d2.Def_RamanujanLostNotebook_PartI_ch04_ch04LambertTerm
import Definitions.hex_05.hex_f4.Def_RNotes_P2M_PartI_entry_4_4_1_a
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

namespace RamanujanLostNotebook.PartI
open scoped BigOperators
open Filter Topology

noncomputable section

set_option maxHeartbeats 1000000

/-- Two-variable kernel `q^(j(n+m)+5nm)`. -/
def e442hF (j : ℕ) (q : ℂ) (p : ℕ × ℕ) : ℂ :=
  q ^ (j * (p.1 + p.2) + 5 * (p.1 * p.2))

lemma e442h_norm_pow_lt (q : ℂ) (hq : ‖q‖ < 1) {N : ℕ} (hN : N ≠ 0) :
    ‖q ^ N‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq hN

lemma e442h_one_sub_ne (x : ℂ) (hx : ‖x‖ < 1) : 1 - x ≠ 0 := by
  intro h
  have hx1 : x = 1 := (sub_eq_zero.mp h).symm
  rw [hx1, norm_one] at hx
  exact lt_irrefl _ hx

lemma e442h_summable (q : ℂ) (hq : ‖q‖ < 1) (j : ℕ) (hj : 0 < j) :
    Summable (e442hF j q) := by
  have hg : Summable (fun n : ℕ => ‖q‖ ^ n) :=
    summable_geometric_of_lt_one (norm_nonneg _) hq
  refine Summable.of_norm_bounded
    (Summable.mul_of_nonneg hg hg (fun n => pow_nonneg (norm_nonneg q) n)
      (fun n => pow_nonneg (norm_nonneg q) n)) ?_
  rintro ⟨n, m⟩
  simp only [e442hF, norm_pow]
  rw [← pow_add]
  apply pow_le_pow_of_le_one (norm_nonneg _) hq.le
  have hj1 : 1 ≤ j := by omega
  have h1 : n ≤ j * n := le_mul_of_one_le_left (Nat.zero_le n) hj1
  have h2 : m ≤ j * m := le_mul_of_one_le_left (Nat.zero_le m) hj1
  calc n + m ≤ j * n + j * m := Nat.add_le_add h1 h2
    _ = j * (n + m) := (Nat.mul_add j n m).symm
    _ ≤ j * (n + m) + 5 * (n * m) := Nat.le_add_right _ _

/-- Row sums: geometric series in `m`. -/
lemma e442h_row (q : ℂ) (hq : ‖q‖ < 1) (j : ℕ) (hj : 0 < j) (n : ℕ) :
    HasSum (fun m : ℕ => e442hF j q (n, m)) (q ^ (j * n) / (1 - q ^ (5 * n + j))) := by
  have hx : ‖q ^ (5 * n + j)‖ < 1 := e442h_norm_pow_lt q hq (by omega)
  have hfun : (fun m : ℕ => e442hF j q (n, m)) =
      fun m : ℕ => q ^ (j * n) * (q ^ (5 * n + j)) ^ m := by
    funext m
    simp only [e442hF]
    rw [← pow_mul, ← pow_add]
    congr 1
    ring
  rw [hfun, div_eq_mul_inv]
  exact (hasSum_geometric_of_norm_lt_one hx).mul_left _

/-- `(k, a) ↦ (k + a⁺, k + a⁻)`, inverse `(n, m) ↦ (min n m, n - m)`. -/
def e442hE : ℕ × ℤ ≃ ℕ × ℕ where
  toFun p := (p.1 + p.2.toNat, p.1 + (-p.2).toNat)
  invFun p := (min p.1 p.2, (p.1 : ℤ) - p.2)
  left_inv := by
    rintro ⟨k, a⟩
    refine Prod.ext ?_ ?_ <;> dsimp only <;> omega
  right_inv := by
    rintro ⟨n, m⟩
    refine Prod.ext ?_ ?_ <;> dsimp only <;> omega

lemma e442h_exp (j k u v : ℕ) (h : u * v = 0) :
    j * ((k + u) + (k + v)) + 5 * ((k + u) * (k + v)) =
      (5 * k ^ 2 + 2 * j * k) + (5 * k + j) * (u + v) := by
  rcases Nat.mul_eq_zero.mp h with rfl | rfl <;> ring

lemma e442h_diag_val (j : ℕ) (q : ℂ) (k : ℕ) (a : ℤ) :
    e442hF j q (e442hE (k, a)) =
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
  rw [e442h_exp j k _ _ h0, h1, pow_add, pow_mul]

/-- `∑_{a∈ℤ} x^|a| = (1+x)/(1-x)`. -/
lemma e442h_int_geom (x : ℂ) (hx : ‖x‖ < 1) :
    HasSum (fun a : ℤ => x ^ a.natAbs) ((1 + x) / (1 - x)) := by
  have h1 : HasSum (fun n : ℕ => x ^ ((n : ℤ).natAbs)) (1 - x)⁻¹ := by
    simpa using hasSum_geometric_of_norm_lt_one hx
  have h2 : HasSum (fun n : ℕ => x ^ ((-((n : ℤ) + 1)).natAbs)) (x * (1 - x)⁻¹) := by
    have hn : ∀ n : ℕ, (-((n : ℤ) + 1)).natAbs = n + 1 := fun n => by omega
    simp only [hn, pow_succ']
    exact (hasSum_geometric_of_norm_lt_one hx).mul_left x
  convert HasSum.of_nat_of_neg_add_one (f := fun a : ℤ => x ^ a.natAbs) h1 h2 using 1
  rw [div_eq_mul_inv, add_mul, one_mul]

lemma e442h_quad_eq (j : ℕ) (q : ℂ) (k : ℕ) :
    ch04QuadraticLambertTerm j q (k : ℤ) =
      q ^ (5 * k ^ 2 + 2 * j * k) * ((1 + q ^ (5 * k + j)) / (1 - q ^ (5 * k + j))) := by
  have h1 : (5 * (k : ℤ) ^ 2 + 2 * (j : ℤ) * (k : ℤ)) =
      ((5 * k ^ 2 + 2 * j * k : ℕ) : ℤ) := by norm_cast
  have h2 : (5 * (k : ℤ) + (j : ℤ)) = ((5 * k + j : ℕ) : ℤ) := by norm_cast
  rw [ch04QuadraticLambertTerm, h1, h2, zpow_natCast, zpow_natCast, mul_div_assoc]

/-- Diagonal-level sums: fibre over `k = min n m`. -/
lemma e442h_diag (q : ℂ) (hq : ‖q‖ < 1) (j : ℕ) (hj : 0 < j) (k : ℕ) :
    HasSum (fun a : ℤ => e442hF j q (e442hE (k, a)))
      (ch04QuadraticLambertTerm j q (k : ℤ)) := by
  have hx : ‖q ^ (5 * k + j)‖ < 1 := e442h_norm_pow_lt q hq (by omega)
  rw [e442h_quad_eq]
  simp only [e442h_diag_val]
  exact (e442h_int_geom _ hx).mul_left _

/-- The Lambert transformation (Lemma 4.4.1, eq. 4.4.3), unilateral form. -/
theorem e442h_lambert (q : ℂ) (hq : ‖q‖ < 1) (j : ℕ) (hj : 0 < j) :
    HasSum (fun n : ℕ => q ^ (j * n) / (1 - q ^ (5 * n + j)))
      (∑' n : ℕ, ch04QuadraticLambertTerm j q (n : ℤ)) := by
  have hF := (e442h_summable q hq j hj).hasSum
  have hrow := hF.prod_fiberwise (e442h_row q hq j hj)
  have hdiag : HasSum (fun k : ℕ => ch04QuadraticLambertTerm j q (k : ℤ))
      (∑' p, e442hF j q p) :=
    (e442hE.hasSum_iff.mpr hF).prod_fiberwise (fun k => e442h_diag q hq j hj k)
  rw [hdiag.tsum_eq]
  exact hrow

lemma e442h_neg_term2 (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (k : ℕ) :
    ch04LambertTerm 5 2 2 q (-(k+1)) = -q * (q^(3*k) / (1 - q^(5*k+3))) := by
  have hx : ‖q ^ (5*k+3)‖ < 1 := e442h_norm_pow_lt q hq (by omega)
  have hden : 1 - q ^ (5*k+3) ≠ 0 := e442h_one_sub_ne _ hx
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
theorem e442h_B2 (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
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
      exact tsum_congr (fun n => e442h_neg_term2 q hq hq0 n)
    rw [hcongr, tsum_mul_left]
    congr 1
    exact (e442h_lambert q hq 3 (by decide)).tsum_eq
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
    exact (e442h_lambert q hq 2 (by decide)).tsum_eq
  rw [hpos, hneg]
  ring

lemma e442h_quad_summable (q : ℂ) (hq : ‖q‖ < 1) (j : ℕ) (hj : 0 < j) :
    Summable (fun n : ℕ => ch04QuadraticLambertTerm j q (n : ℤ)) := by
  have hF := (e442h_summable q hq j hj).hasSum
  exact ((e442hE.hasSum_iff.mpr hF).prod_fiberwise (fun k => e442h_diag q hq j hj k)).summable

/-- Negative-index term of the quadratic Lambert series, `j=2`. -/
lemma e442h_neg_quad (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (k : ℕ) :
    ch04QuadraticLambertTerm 2 q (-(k+1)) = -q * ch04QuadraticLambertTerm 3 q (k : ℤ) := by
  have hx : ‖q ^ (5*k+3)‖ < 1 := e442h_norm_pow_lt q hq (by omega)
  have hden : 1 - q ^ (5*k+3) ≠ 0 := e442h_one_sub_ne _ hx
  have hqpow : q ^ (5*k+3) ≠ 0 := pow_ne_zero _ hq0
  unfold ch04QuadraticLambertTerm
  rw [show (5 * (-((k:ℤ) + 1)) ^ 2 + 2 * ((2:ℕ):ℤ) * (-((k:ℤ) + 1))) = ((5*k^2+6*k+1 : ℕ) : ℤ) by push_cast; ring,
      show (5 * (-((k:ℤ) + 1)) + ((2:ℕ):ℤ)) = -((5*k+3 : ℕ) : ℤ) by push_cast; ring,
      show (5 * (k:ℤ) ^ 2 + 2 * ((3:ℕ):ℤ) * (k:ℤ)) = ((5*k^2+6*k : ℕ) : ℤ) by push_cast; ring,
      show (5 * (k:ℤ) + ((3:ℕ):ℤ)) = ((5*k+3 : ℕ) : ℤ) by push_cast; ring]
  simp only [zpow_neg, zpow_natCast]
  rw [pow_succ q (5*k^2+6*k)]
  generalize q ^ (5*k+3) = x at hden hqpow ⊢
  generalize q ^ (5*k^2+6*k) = A
  have hden' : x - 1 ≠ 0 := fun h => hden (by linear_combination -h)
  have key : (1 + x⁻¹) / (1 - x⁻¹) = -((1 + x) / (1 - x)) := by
    rw [← mul_div_mul_left (1 + x⁻¹) (1 - x⁻¹) hqpow, mul_add, mul_sub,
      mul_inv_cancel₀ hqpow, mul_one, ← neg_div, div_eq_div_iff hden' hden]
    ring
  rw [show A * q * (1 + x⁻¹) / (1 - x⁻¹) = A * q * ((1 + x⁻¹) / (1 - x⁻¹)) from
        mul_div_assoc _ _ _, key]
  ring

/-- The bilateral quadratic Lambert sum for `j=2` equals `S2 - q S3`. -/
theorem e442h_bilateral (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    HasSum (ch04QuadraticLambertTerm 2 q)
      ((∑' n : ℕ, ch04QuadraticLambertTerm 2 q (n : ℤ)) -
        q * (∑' n : ℕ, ch04QuadraticLambertTerm 3 q (n : ℤ))) := by
  have hsum1 : Summable (fun n : ℕ => ch04QuadraticLambertTerm 2 q (n : ℤ)) :=
    e442h_quad_summable q hq 2 (by decide)
  have hsum3 : Summable (fun n : ℕ => ch04QuadraticLambertTerm 3 q (n : ℤ)) :=
    e442h_quad_summable q hq 3 (by decide)
  have hcongr : (fun n : ℕ => ch04QuadraticLambertTerm 2 q (-(n+1))) =
      fun n : ℕ => -q * ch04QuadraticLambertTerm 3 q (n : ℤ) := by
    funext n
    exact e442h_neg_quad q hq hq0 n
  have hsum2 : Summable (fun n : ℕ => ch04QuadraticLambertTerm 2 q (-(n+1))) := by
    rw [hcongr]
    exact hsum3.mul_left (-q)
  have h := HasSum.of_nat_of_neg_add_one (f := ch04QuadraticLambertTerm 2 q)
    hsum1.hasSum hsum2.hasSum
  have hneg : (∑' n : ℕ, ch04QuadraticLambertTerm 2 q (-(n+1))) =
      -q * (∑' n : ℕ, ch04QuadraticLambertTerm 3 q (n : ℤ)) := by
    rw [hcongr, tsum_mul_left]
  rw [hneg] at h
  convert h using 1
  ring

end
end RamanujanLostNotebook.PartI


