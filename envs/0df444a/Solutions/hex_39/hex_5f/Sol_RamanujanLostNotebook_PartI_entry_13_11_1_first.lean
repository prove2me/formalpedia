-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_13_11_1_first
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-05T21:58:28.841349+00:00
-- url     : https://prove2.me/submissions/da52d50c-29c0-4589-b412-d17348dc0dd8

import Definitions.hex_8e.hex_bd.Def_RamanujanLostNotebook_PartI_ch13_ch13Correction
import Definitions.hex_cf.hex_9d.Def_RamanujanLostNotebook_PartI_ch13_ch13PHi
import Definitions.hex_bb.hex_c9.Def_RamanujanLostNotebook_PartI_ch13_ch13PLo
import Definitions.hex_65.hex_dc.Def_RamanujanLostNotebook_PartI_ch13_ch13Partial
import Definitions.hex_9a.hex_54.Def_RamanujanLostNotebook_PartI_ch13_ch13PartialRoot
import Definitions.hex_53.hex_7c.Def_RamanujanLostNotebook_PartI_ch13_ch13RamY1
import Definitions.hex_b8.hex_db.Def_RamanujanLostNotebook_PartI_ch13_ch13RootIn
import Definitions.hex_d8.hex_51.Def_RamanujanLostNotebook_PartI_ch13_ch13S
import Definitions.hex_8f.hex_50.Def_RNotes_PartII_Chapter04_Entry_4_2_1_Continuity
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_13_11_1_first`

Title: Precision after the first correction.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 13, Entry 13.11.1, p. 306, eq. (13.11.9).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI
open Filter
open scoped Topology BigOperators

noncomputable section

set_option maxHeartbeats 3000000

-- All auxiliary sums are real. The complex casts are checked at the end.
private def e1311p (k : ℕ) : ℕ := k*(k+1)
private def e1311w (q : ℝ) (k : ℕ) : ℝ := (-1)^k*q^(e1311p k)
private def e1311B (q z : ℝ) (N : ℕ) : ℝ :=
  ∑' j : ℕ, (e1311w q (N+j)*z^(N+j))
private def e1311A (q z : ℝ) (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range N, (∑ l ∈ Finset.range (2*k+1),
    e1311w q k*(z^l/z^k))
private def e1311S (q : ℝ) : ℝ :=
  ∑' k : ℕ, (e1311w q k*(2*(k:ℝ)+1))
private def e1311F (q z : ℝ) (N : ℕ) : ℝ :=
  (1-z)*e1311A q z N-z*e1311B q z N

private lemma e1311_absw {q : ℝ} (hq : 0 ≤ q) (k : ℕ) :
    |e1311w q k| = q^(e1311p k) := by
  simp [e1311w, abs_mul, abs_pow, abs_of_nonneg hq]

private lemma e1311_major {f : ℕ → ℝ} (C : ℝ)
    (h : ∀ j, |f j| ≤ C*((1:ℝ)/2)^j) :
    Summable f ∧ |∑' j, f j| ≤ 2*C := by
  have hs := hasSum_geometric_two.mul_left C
  have hn : ∀ j, ‖f j‖ ≤ C*((1:ℝ)/2)^j := by
    intro j
    simpa only [Real.norm_eq_abs] using h j
  refine ⟨hs.summable.of_norm_bounded hn, ?_⟩
  simpa only [Real.norm_eq_abs, mul_comm C 2] using
    (tsum_of_norm_bounded hs hn)

private lemma e1311_p_le (N j : ℕ) : e1311p N+j ≤ e1311p (N+j) := by
  have h : e1311p (N+j)=e1311p N+j+(2*N*j+j*j) := by
    unfold e1311p
    ring
  rw [h]
  omega

-- A fixed geometric majorant for the quadratic tail, even after multiplying
-- by an exponential in the shifted index.
private lemma e1311_weight {q R : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (hR : 0 ≤ R) (hr : q*R ≤ 1/2) (N j : ℕ) :
    q^(e1311p (N+j))*R^(N+j) ≤
      (q^(e1311p N)*R^N)*((1:ℝ)/2)^j := by
  calc
    _ ≤ q^(e1311p N+j)*R^(N+j) :=
      mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one hq hq1 (e1311_p_le N j)) (pow_nonneg hR _)
    _ = (q^(e1311p N)*R^N)*(q*R)^j := by
      rw [pow_add q, pow_add R, mul_pow]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mul_nonneg hq hR) hr j) (by positivity)

private lemma e1311_B_bound {q z R : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (hz : 0 ≤ z) (hzR : z ≤ R) (hr : q*R ≤ 1/2) (N : ℕ) :
    Summable (fun j : ℕ => e1311w q (N+j)*z^(N+j)) ∧
      |e1311B q z N| ≤ 2*(q^(e1311p N)*R^N) := by
  unfold e1311B
  apply e1311_major
  intro j
  rw [abs_mul, e1311_absw hq, abs_pow, abs_of_nonneg hz]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz hzR _) (by positivity)).trans
    (e1311_weight hq hq1 (hz.trans hzR) hr N j)

-- On the whole root bracket q ≤ z ≤ q⁻¹, both paired Laurent
-- monomials have absolute value at most q^k.
private lemma e1311_pair_bound {q z : ℝ} (hq : 0 < q) (hq1 : q ≤ 1)
    (hzq : q ≤ z) (hzu : z ≤ q⁻¹) (k : ℕ) :
    |e1311w q k*z^k| ≤ q^k ∧ |e1311w q k/z^k| ≤ q^k := by
  have hz : 0 < z := hq.trans_le hzq
  have hm : q*z ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left hzu hq.le
    simpa only [mul_inv_cancel₀ hq.ne'] using h
  have hd : q/z ≤ 1 := (div_le_one hz).2 hzq
  have hk : k ≤ k*k := by
    by_cases h : k=0
    · simp [h]
    · calc
        k = 1*k := (Nat.one_mul k).symm
        _ ≤ k*k := Nat.mul_le_mul_right k (show 1 ≤ k by omega)
  have hp : q^(k*k) ≤ q^k := pow_le_pow_of_le_one hq.le hq1 hk
  have he : e1311p k = k*k+k := by unfold e1311p; ring
  constructor
  · rw [abs_mul, e1311_absw hq.le, abs_pow, abs_of_nonneg hz.le, he, pow_add]
    calc
      q^(k*k)*q^k*z^k = q^(k*k)*(q*z)^k := by rw [mul_pow]; ring
      _ ≤ q^(k*k)*1 := mul_le_mul_of_nonneg_left
        (pow_le_one₀ (mul_nonneg hq.le hz.le) hm) (by positivity)
      _ ≤ _ := by simpa only [mul_one] using hp
  · rw [abs_div, e1311_absw hq.le, abs_pow, abs_of_nonneg hz.le, he, pow_add]
    calc
      q^(k*k)*q^k/z^k = q^(k*k)*(q/z)^k := by rw [div_pow]; ring
      _ ≤ q^(k*k)*1 := mul_le_mul_of_nonneg_left
        (pow_le_one₀ (div_nonneg hq.le hz.le) hd) (by positivity)
      _ ≤ _ := by simpa only [mul_one] using hp

private lemma e1311_B_global {q z : ℝ} (hq : 0 < q) (hq1 : q ≤ 1/2)
    (hzq : q ≤ z) (hzu : z ≤ q⁻¹) (N : ℕ) :
    Summable (fun j : ℕ => e1311w q (N+j)*z^(N+j)) ∧
      |e1311B q z N| ≤ 2*q^N := by
  unfold e1311B
  apply e1311_major
  intro j
  calc
    _ ≤ q^(N+j) := (e1311_pair_bound hq (by linarith) hzq hzu _).1
    _ = q^N*q^j := by rw [pow_add]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hq.le hq1 j) (by positivity)

private lemma e1311_Aterm_bound {q z : ℝ} (hq : 0 < q) (hq1 : q ≤ 1)
    (hzq : q ≤ z) (hzu : z ≤ q⁻¹) {k l : ℕ} (hl : l ≤ 2*k) :
    |e1311w q k*(z^l/z^k)| ≤ q^k := by
  have hz : 0 < z := hq.trans_le hzq
  have hp := e1311_pair_bound hq hq1 hzq hzu k
  have he : |e1311w q k*(z^l/z^k)| = |e1311w q k/z^k| * z^l := by
    simp only [abs_mul,abs_div,abs_pow,abs_of_nonneg hz.le]
    ring
  rw [he]
  by_cases h : z ≤ 1
  · calc
      _ ≤ q^k*1 := mul_le_mul hp.2 (pow_le_one₀ hz.le h) (pow_nonneg hz.le _) (by positivity)
      _ = _ := mul_one _
  · have hl' : z^l ≤ z^(2*k) := pow_le_pow_right₀ (by linarith) hl
    calc
      _ ≤ |e1311w q k/z^k| * z^(2*k) :=
        mul_le_mul_of_nonneg_left hl' (abs_nonneg _)
      _ = |e1311w q k*z^k| := by
        simp only [abs_div,abs_mul,abs_pow,abs_of_nonneg hz.le]
        rw [show 2*k=k+k by omega,pow_add]
        field_simp [pow_ne_zero k hz.ne'] <;> ring
      _ ≤ _ := hp.1

private def e1311C (N : ℕ) : ℝ := (N:ℝ)*(2*(N:ℝ)+1)

private lemma e1311_A_close {q z : ℝ} (hq : 0 < q) (hq1 : q ≤ 1)
    (hzq : q ≤ z) (hzu : z ≤ q⁻¹) (L : ℕ) :
    |e1311A q z (L+1)-1| ≤ e1311C (L+1)*q := by
  unfold e1311A
  rw [Finset.sum_range_succ']
  have hzero : (∑ l ∈ Finset.range (2*0+1),
      e1311w q 0*(z^l/z^0)) = 1 := by simp [e1311w,e1311p]
  rw [hzero]
  have he : (∑ k ∈ Finset.range L, (∑ l ∈ Finset.range (2*(k+1)+1),
      e1311w q (k+1)*(z^l/z^(k+1))))+1-1 =
      ∑ k ∈ Finset.range L, (∑ l ∈ Finset.range (2*(k+1)+1),
      e1311w q (k+1)*(z^l/z^(k+1))) := by ring
  rw [he]
  calc
    _ ≤ ∑ k ∈ Finset.range L, |∑ l ∈ Finset.range (2*(k+1)+1),
        e1311w q (k+1)*(z^l/z^(k+1))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ Finset.range L, ((2*((L+1:ℕ):ℝ)+1)*q) := by
      apply Finset.sum_le_sum
      intro k hk
      have hk' : k+1 ≤ L+1 := by
        have := Finset.mem_range.mp hk
        omega
      calc
        _ ≤ ∑ l ∈ Finset.range (2*(k+1)+1),
            |e1311w q (k+1)*(z^l/z^(k+1))| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _l ∈ Finset.range (2*(k+1)+1), q := by
          apply Finset.sum_le_sum
          intro l hl
          have hl' : l ≤ 2*(k+1) := by
            have := Finset.mem_range.mp hl
            omega
          exact (e1311_Aterm_bound hq hq1 hzq hzu hl').trans
            (by simpa only [pow_one] using
              (pow_le_pow_of_le_one hq.le hq1 (show 1 ≤ k+1 by omega)))
        _ ≤ _ := by
          simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,
            Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat]
          have hkR : (k:ℝ) ≤ (L:ℝ) := by exact_mod_cast (show k≤L by omega)
          gcongr <;> linarith
    _ ≤ _ := by
      simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,e1311C,Nat.cast_add,Nat.cast_one]
      have hL : (0:ℝ) ≤ L := by positivity
      have he : (L:ℝ)*(2*((L:ℝ)+1)+1)*q ≤
          ((L:ℝ)+1)*(2*((L:ℝ)+1)+1)*q := by gcongr <;> linarith
      nlinarith only [he]

private lemma e1311_A_pos {q z : ℝ} (hq : 0 < q) (hq1 : q ≤ 1)
    (hzq : q ≤ z) (hzu : z ≤ q⁻¹) (L : ℕ)
    (hC : e1311C (L+1)*q ≤ 1/2) :
    1/2 ≤ e1311A q z (L+1) := by
  have h := (abs_le.mp ((e1311_A_close hq hq1 hzq hzu L).trans hC)).1
  linarith

private lemma e1311_powdiff {z : ℝ} (hz : 0 ≤ z) (hz2 : z ≤ 2) (k : ℕ) :
    |z^k-1| ≤ (3:ℝ)^k*|z-1| := by
  induction k with
  | zero => simp
  | succ k ih =>
    have he : z^(k+1)-1=z*(z^k-1)+(z-1) := by rw [pow_succ]; ring
    rw [he]
    calc
      _ ≤ |z*(z^k-1)|+|z-1| := abs_add_le _ _
      _ = z*|z^k-1|+|z-1| := by rw [abs_mul,abs_of_nonneg hz]
      _ ≤ 2*((3:ℝ)^k*|z-1|)+|z-1| := by gcongr
      _ ≤ _ := by
        rw [pow_succ]
        have hp : 1 ≤ (3:ℝ)^k := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 3)
        nlinarith [mul_le_mul_of_nonneg_right hp (abs_nonneg (z-1))]

private def e1311D (N : ℕ) : ℝ :=
  ∑ k ∈ Finset.range N, (∑ l ∈ Finset.range (2*k+1),
    (2:ℝ)^k*((3:ℝ)^l+(3:ℝ)^k))

private lemma e1311_D_nonneg (N : ℕ) : 0 ≤ e1311D N := by
  unfold e1311D
  apply Finset.sum_nonneg
  intro k hk
  apply Finset.sum_nonneg
  intro l hl
  positivity

private lemma e1311_quotdiff {z : ℝ} (hz1 : 1/2 ≤ z) (hz2 : z ≤ 2)
    (k l : ℕ) :
    |z^l/z^k-1| ≤ (2:ℝ)^k*((3:ℝ)^l+(3:ℝ)^k)*|z-1| := by
  have hz : 0 < z := by linarith
  have hp : 0 < z^k := pow_pos hz _
  have hi : (z^k)⁻¹ ≤ (2:ℝ)^k := by
    rw [← inv_pow]
    apply pow_le_pow_left₀ (inv_nonneg.mpr hz.le) _ _
    rw [← one_div]
    exact (div_le_iff₀ hz).2 (by linarith)
  have he : z^l/z^k-1=(z^l-z^k)/z^k := by
    field_simp [hp.ne'] <;> ring
  have hd : |z^l-z^k| ≤ ((3:ℝ)^l+(3:ℝ)^k)*|z-1| := by
    calc
      _ = |(z^l-1)-(z^k-1)| := by congr 1 <;> ring
      _ ≤ |z^l-1|+|z^k-1| := by
        simpa only [sub_eq_add_neg,abs_neg] using
          (abs_add_le (z^l-1) (-(z^k-1)))
      _ ≤ _ := by
        rw [add_mul]
        exact add_le_add (e1311_powdiff hz.le hz2 l) (e1311_powdiff hz.le hz2 k)
  rw [he,abs_div,abs_of_nonneg hp.le,div_eq_mul_inv]
  calc
    _ ≤ (((3:ℝ)^l+(3:ℝ)^k)*|z-1|)*(2:ℝ)^k :=
      mul_le_mul hd hi (inv_nonneg.mpr hp.le) (by positivity)
    _ = _ := by ring

private lemma e1311_A_diff {q z : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (hz1 : 1/2 ≤ z) (hz2 : z ≤ 2) (N : ℕ) :
    |e1311A q z N-e1311A q 1 N| ≤ e1311D N*|z-1| := by
  unfold e1311A e1311D
  rw [← Finset.sum_sub_distrib,Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro k hk
  rw [← Finset.sum_sub_distrib,Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro l hl
  simp only [one_pow,div_one]
  rw [← mul_sub,abs_mul,e1311_absw hq]
  calc
    _ ≤ 1*((2:ℝ)^k*((3:ℝ)^l+(3:ℝ)^k)*|z-1|) :=
      mul_le_mul (pow_le_one₀ hq hq1) (e1311_quotdiff hz1 hz2 k l)
        (abs_nonneg _) zero_le_one
    _ = _ := one_mul _

private lemma e1311_B_diff {q z : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (hq3 : q*3 ≤ 1/2) (hz : 0 ≤ z) (hz2 : z ≤ 2) (N : ℕ) :
    |e1311B q z N-e1311B q 1 N| ≤
      2*(q^(e1311p N)*(3:ℝ)^N)*|z-1| := by
  have hq2 : q*2 ≤ 1/2 := by linarith
  have hsz := (e1311_B_bound hq hq1 hz hz2 hq2 N).1
  have hs1 := (e1311_B_bound hq hq1 (by norm_num : (0:ℝ)≤1)
    (by norm_num : (1:ℝ)≤2) hq2 N).1
  unfold e1311B
  rw [← hsz.tsum_sub hs1]
  have hh : ∀ j : ℕ,
      |e1311w q (N+j)*z^(N+j)-e1311w q (N+j)*1^(N+j)| ≤
        (q^(e1311p N)*(3:ℝ)^N*|z-1|)*((1:ℝ)/2)^j := by
    intro j
    simp only [one_pow]
    rw [← mul_sub,abs_mul,e1311_absw hq]
    calc
      _ ≤ q^(e1311p (N+j))*((3:ℝ)^(N+j)*|z-1|) :=
        mul_le_mul_of_nonneg_left (e1311_powdiff hz hz2 _) (by positivity)
      _ = (q^(e1311p (N+j))*(3:ℝ)^(N+j))*|z-1| := by ring
      _ ≤ ((q^(e1311p N)*(3:ℝ)^N)*((1:ℝ)/2)^j)*|z-1| :=
        mul_le_mul_of_nonneg_right (e1311_weight hq hq1 (by norm_num) hq3 N j) (abs_nonneg _)
      _ = _ := by ring
  have hb := (e1311_major _ hh).2
  calc
    _ ≤ 2*(q^(e1311p N)*(3:ℝ)^N*|z-1|) := hb
    _ = _ := by ring

private lemma e1311_linear_pow (k : ℕ) : 2*(k:ℝ)+1 ≤ (3:ℝ)^k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rw [Nat.cast_succ,pow_succ]
    have hk : (0:ℝ) ≤ k := by positivity
    linarith

private lemma e1311_S_tail {q : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (hq3 : q*3 ≤ 1/2) (N : ℕ) :
    |e1311S q-e1311A q 1 N| ≤ 2*(q^(e1311p N)*(3:ℝ)^N) := by
  let f : ℕ → ℝ := fun k => e1311w q k*(2*(k:ℝ)+1)
  have hmaj (M : ℕ) (j : ℕ) :
      |f (j+M)| ≤ (q^(e1311p M)*(3:ℝ)^M)*((1:ℝ)/2)^j := by
    dsimp only [f]
    rw [abs_mul,e1311_absw hq,abs_of_nonneg (by positivity : 0 ≤ 2*((j+M:ℕ):ℝ)+1)]
    calc
      _ ≤ q^(e1311p (j+M))*(3:ℝ)^(j+M) :=
        mul_le_mul_of_nonneg_left (e1311_linear_pow _) (by positivity)
      _ ≤ _ := by
        rw [Nat.add_comm j M]
        exact e1311_weight hq hq1 (by norm_num) hq3 M j
  have hs : Summable f := by
    simpa only [Nat.add_zero] using (e1311_major _ (hmaj 0)).1
  have hA : e1311A q 1 N = ∑ k ∈ Finset.range N, f k := by
    unfold e1311A
    apply Finset.sum_congr rfl
    intro k hk
    simp only [one_pow,div_one,mul_one,Finset.sum_const,Finset.card_range,
      nsmul_eq_mul,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one,f]
    ring
  have he : e1311S q = (∑ k ∈ Finset.range N, f k)+(∑' j, f (j+N)) :=
    (hs.sum_add_tsum_nat_add N).symm
  rw [he,hA]
  have hh : (∑ k ∈ Finset.range N, f k)+(∑' j, f (j+N))-
      (∑ k ∈ Finset.range N, f k) = (∑' j, f (j+N)) := by ring
  rw [hh]
  exact (e1311_major _ (hmaj N)).2

-- Finite pairing, using a polynomial geometric-sum identity proved by induction.
private lemma e1311_geom (z : ℝ) (n : ℕ) :
    (1-z)*(∑ l ∈ Finset.range n, z^l)=1-z^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,mul_add,ih,pow_succ]
    ring

private lemma e1311_pairing {q z : ℝ} (hz : z ≠ 0) (N : ℕ)
    (hs : Summable (fun k : ℕ => e1311w q k*z^k)) :
    (∑ k ∈ Finset.range N, e1311w q k/z^k)-
        z*(∑' k : ℕ, e1311w q k*z^k) = e1311F q z N := by
  have hsplit :
      (∑' k : ℕ, e1311w q k*z^k) =
        (∑ k ∈ Finset.range N, e1311w q k*z^k)+e1311B q z N := by
    have h := (hs.sum_add_tsum_nat_add N).symm
    simpa only [e1311B,Nat.add_comm N] using h
  rw [hsplit,e1311F]
  have hfin :
      (∑ k ∈ Finset.range N, e1311w q k/z^k) -
        z*(∑ k ∈ Finset.range N, e1311w q k*z^k) =
        (1-z)*e1311A q z N := by
    unfold e1311A
    rw [Finset.mul_sum,← Finset.sum_sub_distrib,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mul_sum]
    have he : (∑ l ∈ Finset.range (2*k+1),
        (1-z)*(e1311w q k*(z^l/z^k))) =
        (e1311w q k/z^k)*((1-z)*∑ l ∈ Finset.range (2*k+1), z^l) := by
      rw [Finset.mul_sum,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l hl
      ring
    rw [he,e1311_geom,show 2*k+1=k+k+1 by omega,pow_succ,pow_add]
    field_simp [pow_ne_zero k hz] <;> ring
  linear_combination hfin

private lemma e1311_partial_cast (q a : ℝ) :
    ch13Partial (q:ℂ) (a:ℂ) =
      ((∑' j : ℕ, a^j*q^(j*j) : ℝ) : ℂ) := by
  rw [ch13Partial,Complex.ofReal_tsum]
  exact tsum_congr (fun j => by simp only [Complex.ofReal_mul,Complex.ofReal_pow])

private lemma e1311_partial_summable (q a : ℝ) (hq : 0 < q) (hq1 : q < 1) :
    Summable (fun j : ℕ => a^j*q^(j*j)) := by
  have hqc : ‖(q:ℂ)‖ < 1 := by simpa [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hq] using hq1
  apply (RNotes.PartII.Chapter04.Entry_4_2_1.summable_pow_mul_square
    |a| (q:ℂ) (abs_nonneg _) hqc).of_norm_bounded
  intro j
  simp only [Real.norm_eq_abs,abs_mul,abs_pow,norm_pow,Complex.norm_real,pow_two] <;> exact le_rfl

-- Normalize at the two equal leading exponents, L and L+1.
private lemma e1311_term {q z : ℝ} (hq : q ≠ 0) (L j k : ℕ)
    (he : j*j+L*(L+1)=(2*L+1)*j+e1311p k) :
    (-z/q^(2*L+1))^j*q^(j*j) =
      (-z)^j*q^(e1311p k)/q^(L*(L+1)) := by
  have hp : q^(j*j)/q^((2*L+1)*j) =
      q^(e1311p k)/q^(L*(L+1)) := by
    apply (div_eq_div_iff (pow_ne_zero _ hq) (pow_ne_zero _ hq)).2
    rw [← pow_add,← pow_add,he,Nat.add_comm ((2*L+1)*j)]
  calc
    _ = (-z)^j*(q^(j*j)/q^((2*L+1)*j)) := by
      rw [div_pow,← pow_mul]
      ring
    _ = _ := by rw [hp]; ring

private lemma e1311_negpow (z : ℝ) (k : ℕ) :
    (-z)^k=(-1:ℝ)^k*z^k := by rw [← neg_one_mul z,mul_pow]

private lemma e1311_normal {q z : ℝ} (hq : 0 < q) (hq1 : q < 1)
    (hzq : q ≤ z) (hzu : z ≤ q⁻¹) (hq2 : q ≤ 1/2) (L : ℕ) :
    (∑' j : ℕ, (-z/q^(2*L+1))^j*q^(j*j)) =
      ((-z)^L/q^(L*(L+1)))*e1311F q z (L+1) := by
  have hz : 0 < z := hq.trans_le hzq
  let c : ℝ := (-z)^L/q^(L*(L+1))
  let f : ℕ → ℝ := fun j => (-z/q^(2*L+1))^j*q^(j*j)
  have hlow (k : ℕ) (hk : k ≤ L) : f (L-k)=c*(e1311w q k/z^k) := by
    have hj : L-k+k=L := Nat.sub_add_cancel hk
    have he : (L-k)*(L-k)+L*(L+1)=(2*L+1)*(L-k)+e1311p k := by
      generalize L-k=j at hj ⊢
      rw [← hj]
      unfold e1311p
      ring
    have hsign : (-z)^(L-k)=(-z)^L*(-1:ℝ)^k/z^k := by
      apply (eq_div_iff (pow_ne_zero k hz.ne')).2
      have hpow : (-z)^L=(-z)^(L-k)*(-z)^k := by rw [← pow_add,hj]
      have hone : (-1:ℝ)^k*(-1)^k=1 := by rw [← mul_pow]; norm_num
      rw [hpow,e1311_negpow z k]
      calc
        _ = (-z)^(L-k)*z^k*((-1:ℝ)^k*(-1)^k) := by rw [hone,mul_one]
        _ = _ := by ring
    dsimp only [f,c,e1311w]
    rw [e1311_term hq.ne' L (L-k) k he,hsign]
    ring
  have hhigh (k : ℕ) : f (k+(L+1))=c*(-z)*(e1311w q k*z^k) := by
    have he : (k+(L+1))*(k+(L+1))+L*(L+1)=
        (2*L+1)*(k+(L+1))+e1311p k := by unfold e1311p; ring
    have hsign : (-z)^(k+(L+1))=(-z)^L*(-z)*((-1:ℝ)^k*z^k) := by
      rw [pow_add,pow_succ,e1311_negpow z k]
      ring
    dsimp only [f,c,e1311w]
    rw [e1311_term hq.ne' L (k+(L+1)) k he,hsign]
    ring
  have hs : Summable f := e1311_partial_summable _ _ hq hq1
  have hs' : Summable (fun k : ℕ => e1311w q k*z^k) := by
    simpa only [Nat.zero_add] using (e1311_B_global hq hq2 hzq hzu 0).1
  change (∑' j, f j)=c*e1311F q z (L+1)
  rw [← hs.sum_add_tsum_nat_add (L+1)]
  have hl : (∑ j ∈ Finset.range (L+1), f j) =
      c*(∑ k ∈ Finset.range (L+1), e1311w q k/z^k) := by
    rw [← Finset.sum_range_reflect f (L+1),Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have hk' : k≤L := by have := Finset.mem_range.mp hk; omega
    simpa only [Nat.add_sub_cancel] using hlow k hk'
  have hh : (∑' k : ℕ, f (k+(L+1))) =
      c*(-z)*(∑' k : ℕ, e1311w q k*z^k) := by
    rw [← tsum_mul_left]
    exact tsum_congr hhigh
  rw [hl,hh,← e1311_pairing hz.ne' (L+1) hs']
  ring

private lemma e1311_bracket {q z : ℝ} (hq : 0 < q) (L : ℕ) :
    (ch13PLo q (L+1) < -z/q^(2*L+1) ∧
      -z/q^(2*L+1) < ch13PHi q (L+1)) ↔
    (if (L+1)%2=1 then 1<z ∧ z<q⁻¹ else q<z ∧ z<1) := by
  have hd : 0 < q^(2*L+1) := pow_pos hq _
  have hhi : -(q^(2*L+1))⁻¹ = -(1:ℝ)/q^(2*L+1) := by ring
  have hlo : -(q^(2*(L+1)))⁻¹ = -q⁻¹/q^(2*L+1) := by
    rw [show 2*(L+1)=(2*L+1)+1 by omega,pow_succ]
    field_simp [hq.ne',hd.ne'] <;> ring
  have hev : -(q^(2*L))⁻¹ = -q/q^(2*L+1) := by
    rw [pow_succ q (2*L)]
    field_simp [hq.ne',pow_ne_zero (2*L) hq.ne'] <;> ring
  unfold ch13PLo ch13PHi
  by_cases hpar : (L+1)%2=1
  · rw [if_pos hpar,if_pos hpar,if_pos hpar,
      show 2*(L+1)-1=2*L+1 by omega,hlo,hhi,
      div_lt_div_iff_of_pos_right hd,div_lt_div_iff_of_pos_right hd]
    constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith
  · rw [if_neg hpar,if_neg hpar,if_neg hpar,
      show 2*(L+1)-1=2*L+1 by omega,show 2*(L+1)-2=2*L by omega,
      hhi,hev,div_lt_div_iff_of_pos_right hd,div_lt_div_iff_of_pos_right hd]
    constructor <;> rintro ⟨h1,h2⟩ <;> constructor <;> linarith

private lemma e1311_F_cont {q : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1)
    (hq2 : q*2 ≤ 1/2) (N : ℕ) :
    ContinuousOn (fun z => e1311F q z N) (Set.Icc (1/2:ℝ) 2) := by
  have hA : ContinuousOn (fun z => e1311A q z N) (Set.Icc (1/2:ℝ) 2) := by
    unfold e1311A
    apply continuousOn_finsetSum
    intro k hk
    apply continuousOn_finsetSum
    intro l hl
    exact continuousOn_const.mul ((continuous_id.pow l).continuousOn.div
      (continuous_id.pow k).continuousOn (fun z hz => pow_ne_zero k (by
        have h : 1/2 ≤ z := hz.1
        linarith)))
  have hB : ContinuousOn (fun z => e1311B q z N) (Set.Icc (1/2:ℝ) 2) := by
    unfold e1311B
    apply continuousOn_tsum (u := fun j : ℕ => (q^(e1311p N)*(2:ℝ)^N)*((1:ℝ)/2)^j)
    · intro j
      exact (continuous_const.mul (continuous_id.pow _)).continuousOn
    · exact (hasSum_geometric_two.mul_left _).summable
    · intro j z hz
      have hz0 : 0 ≤ z := by linarith [hz.1]
      rw [Real.norm_eq_abs,abs_mul,e1311_absw hq,abs_pow,abs_of_nonneg hz0]
      exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz0 hz.2 _) (by positivity)).trans
        (e1311_weight hq hq1 (by norm_num) hq2 N j)
  unfold e1311F
  exact ((continuousOn_const.sub continuous_id.continuousOn).mul hA).sub
    (continuous_id.continuousOn.mul hB)

private lemma e1311_B_sign {q : ℝ} (hq : 0 < q) (hq1 : q < 1/32) (N : ℕ) :
    (if N%2=1 then e1311B q 1 N < 0 else 0 < e1311B q 1 N) := by
  have hb := e1311_B_bound hq.le (by linarith) (by norm_num : (0:ℝ)≤1)
    (le_refl (1:ℝ)) (by nlinarith) N
  have hs := hb.1.tsum_eq_zero_add
  have hshift : (∑' j : ℕ, (e1311w q (N+(j+1))*1^(N+(j+1)))) =
      e1311B q 1 (N+1) := by
    unfold e1311B
    apply tsum_congr
    intro j
    rw [show N+(j+1)=N+1+j by omega]
  have he : e1311B q 1 N=e1311w q N+e1311B q 1 (N+1) := by
    calc
      e1311B q 1 N = e1311w q (N+0)*1^(N+0) +
          (∑' j : ℕ, (e1311w q (N+(j+1))*1^(N+(j+1)))) := hs
      _ = _ := by rw [hshift,Nat.add_zero,one_pow,mul_one]
  have htail := (e1311_B_bound hq.le (by linarith) (by norm_num : (0:ℝ)≤1)
    (le_refl (1:ℝ)) (by nlinarith) (N+1)).2
  simp only [one_pow,mul_one] at htail
  have hpow : q^(e1311p (N+1)) ≤ q^(e1311p N)*q := by
    rw [← pow_succ]
    exact pow_le_pow_of_le_one hq.le (by linarith) (e1311_p_le N 1)
  have htail' : |e1311B q 1 (N+1)| < q^(e1311p N) := by
    have hp := pow_pos hq (e1311p N)
    calc
      _ ≤ 2*(q^(e1311p N)*q) := htail.trans (by gcongr)
      _ < _ := by nlinarith [mul_lt_mul_of_pos_left hq1 hp]
  have hpar : (-1:ℝ)^N=(-1:ℝ)^(N%2) := by
    calc
      _ = (-1:ℝ)^(N%2+2*(N/2)) := by rw [Nat.mod_add_div]
      _ = _ := by rw [pow_add,pow_mul]; norm_num
  rw [he,e1311w,hpar]
  by_cases h : N%2=1
  · rw [if_pos h,h,pow_one,neg_one_mul]
    have := (abs_lt.mp htail').2
    linarith
  · have h0 : N%2=0 := by omega
    rw [if_neg h,h0,pow_zero,one_mul]
    have := (abs_lt.mp htail').1
    linarith

-- Existence is essential: the selected-root definition otherwise returns 0.
private lemma e1311_exists_root {q : ℝ} (hq : 0 < q) (hq1 : q < 1/32) (L : ℕ)
    (hC : e1311C (L+1)*q ≤ 1/2) :
    ∃ a : ℝ, ch13PLo q (L+1)<a ∧ a<ch13PHi q (L+1) ∧
      ch13Partial (q:ℂ) (a:ℂ)=0 := by
  have hInv : 2 < q⁻¹ := by rw [← one_div]; exact (lt_div_iff₀ hq).2 (by linarith)
  have hbound (z : ℝ) (hz1 : 1/2 ≤ z) (hz2 : z ≤ 2) :
      1/2 ≤ e1311A q z (L+1) ∧ |e1311B q z (L+1)| ≤ 2*q := by
    have hzq : q ≤ z := by linarith
    have hzu : z ≤ q⁻¹ := hz2.trans hInv.le
    refine ⟨e1311_A_pos hq (by linarith) hzq hzu L hC,?_⟩
    calc
      _ ≤ 2*q^(L+1) := (e1311_B_global hq (by linarith) hzq hzu _).2
      _ ≤ _ := by
        have h := pow_le_pow_of_le_one hq.le (by linarith : q≤1) (show 1≤L+1 by omega)
        rw [pow_one] at h
        linarith
  have hleft : 0 < e1311F q (1/2) (L+1) := by
    obtain ⟨ha,hb⟩ := hbound (1/2) le_rfl (by norm_num)
    have hh := (abs_le.mp hb).2
    unfold e1311F
    linarith
  have hright : e1311F q 2 (L+1) < 0 := by
    obtain ⟨ha,hb⟩ := hbound 2 (by norm_num) le_rfl
    have hh := (abs_le.mp hb).1
    unfold e1311F
    linarith
  have hcont := e1311_F_cont hq.le (by linarith) (by linarith) (L+1)
  have hsgn := e1311_B_sign hq hq1 (L+1)
  have hex : ∃ z : ℝ, (if (L+1)%2=1 then 1<z ∧ z<2 else 1/2<z ∧ z<1) ∧
      e1311F q z (L+1)=0 := by
    by_cases hpar : (L+1)%2=1
    · rw [if_pos hpar] at hsgn
      have hm : 0 < e1311F q 1 (L+1) := by unfold e1311F; simp only [sub_self,zero_mul,one_mul,zero_sub]; linarith
      have hc : ContinuousOn (fun z => e1311F q z (L+1)) (Set.Icc (1:ℝ) 2) :=
        hcont.mono (fun z hz => ⟨by linarith [hz.1],hz.2⟩)
      obtain ⟨z,hz,hz0⟩ := intermediate_value_Icc' (by norm_num : (1:ℝ)≤2)
        hc (show (0:ℝ) ∈ Set.Icc (e1311F q 2 (L+1)) (e1311F q 1 (L+1)) from
          ⟨hright.le,hm.le⟩)
      have hn1 : z ≠ 1 := by intro h; rw [h] at hz0; linarith
      have hn2 : z ≠ 2 := by intro h; rw [h] at hz0; linarith
      refine ⟨z, ?_, hz0⟩
      rw [if_pos hpar]
      exact ⟨lt_of_le_of_ne hz.1 (Ne.symm hn1),lt_of_le_of_ne hz.2 hn2⟩
    · rw [if_neg hpar] at hsgn
      have hm : e1311F q 1 (L+1) < 0 := by unfold e1311F; simp only [sub_self,zero_mul,one_mul,zero_sub]; linarith
      have hc : ContinuousOn (fun z => e1311F q z (L+1)) (Set.Icc (1/2:ℝ) 1) :=
        hcont.mono (fun z hz => ⟨hz.1,by linarith [hz.2]⟩)
      obtain ⟨z,hz,hz0⟩ := intermediate_value_Icc' (by norm_num : (1/2:ℝ)≤1)
        hc (show (0:ℝ) ∈ Set.Icc (e1311F q 1 (L+1)) (e1311F q (1/2) (L+1)) from
          ⟨hm.le,hleft.le⟩)
      have hn1 : z ≠ 1/2 := by intro h; rw [h] at hz0; linarith
      have hn2 : z ≠ 1 := by intro h; rw [h] at hz0; linarith
      refine ⟨z, ?_, hz0⟩
      rw [if_neg hpar]
      exact ⟨lt_of_le_of_ne hz.1 (Ne.symm hn1),lt_of_le_of_ne hz.2 hn2⟩
  obtain ⟨z,hz,hF⟩ := hex
  have hbr : if (L+1)%2=1 then 1<z ∧ z<q⁻¹ else q<z ∧ z<1 := by
    by_cases h : (L+1)%2=1
    · rw [if_pos h] at hz ⊢
      exact ⟨hz.1,hz.2.trans hInv⟩
    · rw [if_neg h] at hz ⊢
      exact ⟨by linarith [hz.1],hz.2⟩
  have hzq : q ≤ z := by split_ifs at hbr <;> linarith [hbr.1]
  have hzu : z ≤ q⁻¹ := by split_ifs at hbr <;> linarith [hbr.2]
  have hbr' := (e1311_bracket hq L).2 hbr
  refine ⟨-z/q^(2*L+1),hbr'.1,hbr'.2,?_⟩
  rw [e1311_partial_cast,e1311_normal hq (by linarith) hzq hzu (by linarith) L,hF,mul_zero]
  norm_num

private lemma e1311_S_cast (q : ℝ) :
    ((e1311S q : ℝ):ℂ)=ch13S (q:ℂ) := by
  unfold e1311S ch13S
  rw [Complex.ofReal_tsum]
  apply tsum_congr
  intro k
  unfold e1311w e1311p
  push_cast <;> simp only [Nat.mul_add,mul_one] <;> ring

private lemma e1311_B_cast (q : ℝ) (N : ℕ) :
    ((e1311B q 1 N : ℝ):ℂ)/((e1311S q : ℝ):ℂ)=ch13RamY1 (q:ℂ) N := by
  rw [e1311_S_cast,ch13RamY1]
  congr 1
  unfold e1311B
  rw [Complex.ofReal_tsum]
  apply tsum_congr
  intro j
  simp only [e1311w,e1311p,one_pow,mul_one,Complex.ofReal_mul,
    Complex.ofReal_pow,Complex.ofReal_neg,Complex.ofReal_one,Nat.add_comm N j]

-- The explicit estimate for the selected root. All constants depend only on L.
private lemma e1311_estimate (L : ℕ) {q : ℝ} (hq : 0 < q) (hq1 : q < 1/32)
    (hC : e1311C (L+1)*q ≤ 1/2) :
    let N := L+1
    let K : ℝ := 2*(2:ℝ)^N
    let E : ℝ := 2*(3:ℝ)^N
    ‖ch13Correction q N-ch13RamY1 (q:ℂ) N‖ ≤
      (2*((e1311D N*(4*K)+E)*(2*K)+E*(4*K))) *
        q^(2*(e1311p N)) := by
  dsimp only
  let N := L+1
  let K : ℝ := 2*(2:ℝ)^N
  let E : ℝ := 2*(3:ℝ)^N
  let u : ℝ := q^(e1311p N)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hD := e1311_D_nonneg N
  have hex := e1311_exists_root hq hq1 L hC
  let a := ch13PartialRoot q N
  have ha : ch13PLo q N<a ∧ a<ch13PHi q N ∧ ch13Partial (q:ℂ) (a:ℂ)=0 := by
    dsimp only [a,N,ch13PartialRoot,ch13RootIn]
    rw [dif_pos hex]
    exact Classical.choose_spec hex
  let z : ℝ := -a*q^(2*L+1)
  have hp : q^(2*L+1) ≠ 0 := pow_ne_zero _ hq.ne'
  have ha' : a = -z/q^(2*L+1) := by dsimp [z]; field_simp [hp] <;> ring
  have hbr : if (L+1)%2=1 then 1<z ∧ z<q⁻¹ else q<z ∧ z<1 :=
    (e1311_bracket hq L).1 (by rw [← ha']; exact ⟨ha.1,ha.2.1⟩)
  have hInv : 2 < q⁻¹ := by rw [← one_div]; exact (lt_div_iff₀ hq).2 (by linarith)
  have hzq : q ≤ z := by split_ifs at hbr <;> linarith [hbr.1]
  have hzu : z ≤ q⁻¹ := by split_ifs at hbr <;> linarith [hbr.2]
  have hz : 0 < z := hq.trans_le hzq
  have hF : e1311F q z N=0 := by
    have h := ha.2.2
    rw [ha',e1311_partial_cast,e1311_normal hq (by linarith) hzq hzu (by linarith) L] at h
    have hr : ((-z)^L/q^(L*(L+1)))*e1311F q z N=0 := by exact_mod_cast h
    exact (mul_eq_zero.mp hr).resolve_left
      (div_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr hz.ne')) (pow_ne_zero _ hq.ne'))
  let y : ℝ := (1-z)/z
  have hA : 1/2 ≤ e1311A q z N := e1311_A_pos hq (by linarith) hzq hzu L hC
  have hyA : y*e1311A q z N=e1311B q z N := by
    dsimp only [y]
    -- The equivalent cleared equation is hF.
    unfold e1311F at hF
    have hh : (1-z)*e1311A q z N=z*e1311B q z N := sub_eq_zero.mp hF
    calc
      (1-z)/z*e1311A q z N = ((1-z)*e1311A q z N)/z := by ring
      _ = _ := by rw [hh]; field_simp [hz.ne'] <;> ring
  have hy_le : |y| ≤ 2*|e1311B q z N| := by
    have hh := congrArg abs hyA
    rw [abs_mul,abs_of_nonneg (show 0≤e1311A q z N by linarith)] at hh
    nlinarith [mul_le_mul_of_nonneg_left hA (abs_nonneg y)]
  have hBsmall : |e1311B q z N| ≤ 2*q := by
    calc
      _ ≤ 2*q^N := (e1311_B_global hq (by linarith) hzq hzu N).2
      _ ≤ _ := by
        have hn : 1 ≤ N := by dsimp [N]; omega
        have h := pow_le_pow_of_le_one hq.le (by linarith : q≤1) hn
        rw [pow_one] at h
        linarith
  have hysmall : |y| ≤ 1/4 := by linarith
  have hyz : y*z=1-z := by dsimp [y]; field_simp [hz.ne'] <;> ring
  have hzabs : |z-1| = |y| * z := by
    have hh : z-1=-(y*z) := by linarith
    rw [hh,abs_neg,abs_mul,abs_of_pos hz]
  have hz1 : 1/2 ≤ z := by
    have hh := (abs_le.mp (show |z-1| ≤ (1/4:ℝ)*z by
      rw [hzabs]; exact mul_le_mul_of_nonneg_right hysmall hz.le)).1
    linarith
  have hz2 : z ≤ 2 := by
    have hh := (abs_le.mp (show |z-1| ≤ (1/4:ℝ)*z by
      rw [hzabs]; exact mul_le_mul_of_nonneg_right hysmall hz.le)).2
    linarith
  have hB : |e1311B q z N| ≤ K*u := by
    have h := (e1311_B_bound hq.le (by linarith) hz.le hz2 (by linarith) N).2
    dsimp only [K,u]
    calc
      _ ≤ 2*(q^(e1311p N)*(2:ℝ)^N) := h
      _ = _ := by ring
  have hy : |y| ≤ (2*K)*u := by nlinarith
  have hzd : |z-1| ≤ (4*K)*u := by
    rw [hzabs]
    calc
      _ ≤ ((2*K)*u)*2 := mul_le_mul hy hz2 hz.le (by positivity)
      _ = _ := by ring
  have hStail : |e1311S q-e1311A q 1 N| ≤ E*u := by
    have h := e1311_S_tail hq.le (by linarith) (by linarith) N
    dsimp only [E,u]
    calc
      _ ≤ 2*(q^(e1311p N)*(3:ℝ)^N) := h
      _ = _ := by ring
  have hS : 1/2 ≤ e1311S q := by
    have h := e1311_S_tail hq.le (by linarith) (by linarith) 1
    have ha1 : e1311A q 1 1=1 := by norm_num [e1311A,e1311w,e1311p,Finset.sum_range_succ]
    rw [ha1] at h
    norm_num [e1311p] at h
    have hp : q^2 ≤ q := by
      simpa only [pow_one] using pow_le_pow_of_le_one hq.le (by linarith : q≤1) (by decide : 1≤2)
    have hh := (abs_le.mp h).1
    linarith
  have hAS : |e1311S q-e1311A q z N| ≤ (e1311D N*(4*K)+E)*u := by
    have hA' := e1311_A_diff hq.le (by linarith) hz1 hz2 N
    calc
      _ = |(e1311S q-e1311A q 1 N)-(e1311A q z N-e1311A q 1 N)| := by congr 1 <;> ring
      _ ≤ |e1311S q-e1311A q 1 N|+|e1311A q z N-e1311A q 1 N| := by
        simpa only [sub_eq_add_neg,abs_neg] using
          (abs_add_le (e1311S q-e1311A q 1 N) (-(e1311A q z N-e1311A q 1 N)))
      _ ≤ E*u+e1311D N*|z-1| := add_le_add hStail hA'
      _ ≤ E*u+e1311D N*((4*K)*u) := by gcongr
      _ = _ := by ring
  have hBd : |e1311B q z N-e1311B q 1 N| ≤ (E*(4*K))*(u*u) := by
    have h := e1311_B_diff hq.le (by linarith) (by linarith) hz.le hz2 N
    calc
      _ ≤ E*u*|z-1| := by
        dsimp only [E,u]
        convert h using 1 <;> ring
      _ ≤ E*u*((4*K)*u) := by gcongr
      _ = _ := by ring
  have herror :
      |y-e1311B q 1 N/e1311S q| ≤
        (2*((e1311D N*(4*K)+E)*(2*K)+E*(4*K)))*(u*u) := by
    have hs0 : 0 < e1311S q := by linarith
    have he : (y-e1311B q 1 N/e1311S q)*e1311S q =
        (e1311S q-e1311A q z N)*y+(e1311B q z N-e1311B q 1 N) := by
      calc
        _ = y*e1311S q-e1311B q 1 N := by
          field_simp [hs0.ne'] <;> ring
        _ = _ := by rw [← hyA]; ring
    have hh := congrArg abs he
    rw [abs_mul,abs_of_pos hs0] at hh
    have hb : |y-e1311B q 1 N/e1311S q| * e1311S q ≤
        ((e1311D N*(4*K)+E)*(2*K)+E*(4*K))*(u*u) := by
      rw [hh]
      calc
        _ ≤ |(e1311S q-e1311A q z N)*y|+
            |e1311B q z N-e1311B q 1 N| := abs_add_le _ _
        _ ≤ ((e1311D N*(4*K)+E)*u)*((2*K)*u)+(E*(4*K))*(u*u) := by
          rw [abs_mul]
          exact add_le_add (mul_le_mul hAS hy (abs_nonneg _) (by positivity)) hBd
        _ = _ := by ring
    nlinarith [mul_le_mul_of_nonneg_left hS (abs_nonneg (y-e1311B q 1 N/e1311S q))]
  have hcorr : ch13Correction q N=(y:ℂ) := by
    unfold ch13Correction
    change ((-(q^(2*N-1))⁻¹/a : ℝ):ℂ)-1=(y:ℂ)
    rw [← Complex.ofReal_one,← Complex.ofReal_sub]
    congr 1
    rw [show 2*N-1=2*L+1 by dsimp [N]; omega,ha']
    dsimp only [y]
    field_simp [hp,hz.ne'] <;> ring
  have hram : ch13RamY1 (q:ℂ) N=((e1311B q 1 N/e1311S q:ℝ):ℂ) := by
    rw [Complex.ofReal_div,e1311_B_cast]
  change ‖ch13Correction q N-ch13RamY1 (q:ℂ) N‖ ≤
    (2*((e1311D N*(4*K)+E)*(2*K)+E*(4*K)))*q^(2*(e1311p N))
  rw [hcorr,hram,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  have hpow : u*u=q^(2*(e1311p N)) := by
    dsimp [u]
    rw [← pow_add]
    congr 1
    omega
  rw [← hpow]
  exact herror

end
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open Filter
open scoped Topology BigOperators
set_option maxHeartbeats 3000000
theorem solution (N : ℕ) (hN : 0 < N) :
    Asymptotics.IsBigO (nhdsWithin (0 : ℝ) (Set.Ioi 0))
      (fun q : ℝ => ch13Correction q N - ch13RamY1 (q : ℂ) N) (fun q : ℝ => q ^ (2 * N * N + 2 * N)) := by
  obtain ⟨L,rfl⟩ : ∃ L : ℕ, N=L+1 := ⟨N-1,by omega⟩
  let N := L+1
  let K : ℝ := 2*(2:ℝ)^N
  let E : ℝ := 2*(3:ℝ)^N
  let C : ℝ := e1311C N
  let δ : ℝ := min (1/32) (1/(4*(C+1)))
  have hC0 : 0 ≤ C := by dsimp [C,e1311C]; positivity
  have hδ : 0 < δ := by dsimp only [δ]; exact lt_min (by norm_num) (by positivity)
  apply Asymptotics.IsBigO.of_bound (2*((e1311D N*(4*K)+E)*(2*K)+E*(4*K)))
  have hp : ∀ᶠ q : ℝ in nhdsWithin 0 (Set.Ioi 0), 0<q := self_mem_nhdsWithin
  have hs : ∀ᶠ q : ℝ in nhdsWithin 0 (Set.Ioi 0), q<δ :=
    (show ∀ᶠ q : ℝ in nhds (0:ℝ), q<δ from Iio_mem_nhds hδ).filter_mono nhdsWithin_le_nhds
  filter_upwards [hp,hs] with q hq hqδ
  have hq1 : q < 1/32 := hqδ.trans_le (min_le_left _ _)
  have hqC : q < 1/(4*(C+1)) := hqδ.trans_le (min_le_right _ _)
  have hh := (lt_div_iff₀ (show 0<4*(C+1) by positivity)).1 hqC
  have hC : e1311C (L+1)*q ≤ 1/2 := by
    change C*q ≤ 1/2
    nlinarith
  have he := e1311_estimate L hq hq1 hC
  have heq : 2*e1311p N = 2*N*N+2*N := by unfold e1311p; ring
  change ‖ch13Correction q N-ch13RamY1 (q:ℂ) N‖ ≤
    (2*((e1311D N*(4*K)+E)*(2*K)+E*(4*K)))*‖q^(2*N*N+2*N)‖
  rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hq.le _),← heq]
  exact he