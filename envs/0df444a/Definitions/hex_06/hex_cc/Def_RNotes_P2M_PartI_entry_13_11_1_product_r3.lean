-- Prove2me | Definitions.hex_06.hex_cc.Def_RNotes_P2M_PartI_entry_13_11_1_product_r3
-- name    : RNotes_P2M_PartI_entry_13_11_1_product_r3
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T02:56:23.710846+00:00
-- url     : https://prove2.me/theorems/06cccee6-cd7e-5955-b6c1-c1f298d341a6
-- title:
--   Lost Notebook formalization support module P2M.PartI.entry_13_11_1_product
-- statement:
--   Support module `RNotes.P2M.PartI.entry_13_11_1_product` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 35 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.entry_13_11_1_product of the rnote repository at 4d5ddaa8.

import Definitions.hex_8e.hex_bd.Def_RamanujanLostNotebook_PartI_ch13_ch13Correction
import Definitions.hex_cf.hex_9d.Def_RamanujanLostNotebook_PartI_ch13_ch13PHi
import Definitions.hex_bb.hex_c9.Def_RamanujanLostNotebook_PartI_ch13_ch13PLo
import Definitions.hex_65.hex_dc.Def_RamanujanLostNotebook_PartI_ch13_ch13Partial
import Definitions.hex_9a.hex_54.Def_RamanujanLostNotebook_PartI_ch13_ch13PartialRoot
import Definitions.hex_b8.hex_db.Def_RamanujanLostNotebook_PartI_ch13_ch13RootIn
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_13_11_1_product`

Title: Partial-theta product with the full root correction.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 13, Entry 13.11.1, p. 305, eq. (13.1.7).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI

open Filter
open scoped BigOperators Topology

private noncomputable def p13Term (q x : ℝ) (j : ℕ) : ℝ :=
  x^j * q^(j*j)

private noncomputable def p13Trunc (q : ℝ) (m : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (m+1), p13Term q x j

private noncomputable def p13F (q x : ℝ) : ℝ :=
  ∑' j : ℕ, p13Term q x j

private noncomputable def p13Cut (q : ℝ) (e : ℕ) : ℝ :=
  -(q^e)⁻¹

private theorem p13Cut_neg (q : ℝ) (hq : 0 < q) (e : ℕ) :
    p13Cut q e < 0 := by
  unfold p13Cut
  exact neg_neg_of_pos (inv_pos.mpr (pow_pos hq e))

private theorem p13Cut_anti (q : ℝ) (hq0 : 0 < q) (hq : q < 1) :
    StrictAnti (p13Cut q) := by
  intro i j hij
  have h := (pow_right_strictAnti₀ hq0 hq) hij
  exact neg_lt_neg ((inv_lt_inv₀ (pow_pos hq0 i) (pow_pos hq0 j)).2 h)

private theorem p13Summable (q : ℝ) (hq0 : 0 < q) (hq : q < 1) (a : ℂ) :
    Summable (fun j : ℕ => a^j * (q:ℂ)^(j*j)) := by
  have hqn : ‖(q:ℂ)‖ = q := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq0]
  have ht : Tendsto (fun j : ℕ => q^j) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq
  have ht' : Tendsto (fun j : ℕ => ‖a‖*q^j) atTop (𝓝 0) := by
    simpa only [mul_zero] using ht.const_mul ‖a‖
  apply summable_of_ratio_norm_eventually_le (r := (1:ℝ)/2) (by norm_num)
  filter_upwards [ht'.eventually (eventually_lt_nhds (show (0:ℝ)<1/2 by norm_num))]
    with j hj
  simp only [norm_mul, norm_pow, hqn]
  have he : (j+1)*(j+1) = j*j+(2*j+1) := by ring
  rw [he, pow_add q (j*j) (2*j+1), pow_succ ‖a‖ j]
  have hh : ‖a‖*q^(2*j+1) ≤ 1/2 :=
    (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hq0.le hq.le (show j ≤ 2*j+1 by omega))
      (norm_nonneg a)).trans hj.le
  calc
    _ = (‖a‖^j*q^(j*j))*(‖a‖*q^(2*j+1)) := by ring
    _ ≤ (‖a‖^j*q^(j*j))*(1/2) :=
      mul_le_mul_of_nonneg_left hh (by positivity)
    _ = _ := by ring

private theorem p13RealSummable (q : ℝ) (hq0 : 0 < q) (hq : q < 1) (x : ℝ) :
    Summable (p13Term q x) := by
  apply Complex.summable_ofReal.mp
  simpa only [p13Term, Complex.ofReal_mul, Complex.ofReal_pow] using
    p13Summable q hq0 hq (x:ℂ)

private theorem p13F_cast (q x : ℝ) :
    (p13F q x : ℂ) = ch13Partial (q:ℂ) (x:ℂ) := by
  simp only [p13F, ch13Partial, Complex.ofReal_tsum, p13Term,
    Complex.ofReal_mul, Complex.ofReal_pow]

private theorem p13Trunc_lim (q : ℝ) (hq0 : 0 < q) (hq : q < 1) (x : ℝ) :
    Tendsto (fun m : ℕ => p13Trunc q m x) atTop (𝓝 (p13F q x)) :=
  (p13RealSummable q hq0 hq x).hasSum.tendsto_sum_nat.comp
    (Filter.tendsto_add_atTop_nat 1)

private theorem p13Trunc_cont (q : ℝ) (m : ℕ) :
    Continuous (p13Trunc q m) := by
  unfold p13Trunc p13Term
  fun_prop

private theorem p13F_cont (q : ℝ) (hq0 : 0 < q) (hq : q < 1) :
    Continuous (p13F q) := by
  rw [continuous_iff_continuousAt]
  intro x
  change Tendsto (fun y : ℝ => ∑' j : ℕ, p13Term q y j) (𝓝 x)
    (𝓝 (∑' j : ℕ, p13Term q x j))
  apply tendsto_tsum_of_dominated_convergence (p13RealSummable q hq0 hq (|x|+1))
  · intro j
    have hc : Continuous (fun y : ℝ => y^j*q^(j*j)) := by fun_prop
    exact hc.continuousAt
  · have hc : Tendsto (fun y : ℝ => |y|) (𝓝 x) (𝓝 |x|) :=
      continuous_abs.continuousAt
    have hx : |x| < |x| + 1 := by linarith
    filter_upwards [hc.eventually (eventually_lt_nhds hx)]
      with y hy j
    simp only [p13Term, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos hq0]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (abs_nonneg y) hy.le j) (pow_nonneg hq0.le _)

-- A uniform finite geometric-tail bound; the constant 1/3 is sufficient.
private theorem p13GeomTail (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1/4) (m : ℕ) :
    (∑ j ∈ Finset.range m, q^(j+1)) ≤ 1/3 := by
  have he : (∑ j ∈ Finset.range m, q^(j+1))*(1-q) = q*(1-q^m) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, add_mul, ih, pow_succ q m]
      ring
  have hs : 0 ≤ ∑ j ∈ Finset.range m, q^(j+1) :=
    Finset.sum_nonneg (fun j _ => pow_nonneg hq0.le _)
  have h1 := mul_nonneg hq0.le (pow_nonneg hq0.le m)
  have h2 := mul_nonneg (show 0 ≤ (1:ℝ)/4-q by linarith) hs
  nlinarith only [he, hq1, h1, h2]

private theorem p13Sign_mod (k : ℕ) :
    (-1:ℝ)^k = (-1:ℝ)^(k%2) := by
  calc
    _ = (-1:ℝ)^(k%2+2*(k/2)) :=
      congrArg (fun e : ℕ => (-1:ℝ)^e) (Nat.mod_add_div k 2).symm
    _ = _ := by rw [pow_add, pow_mul]; norm_num

private theorem p13Term_cut (q : ℝ) (l j : ℕ) :
    p13Term q (p13Cut q l) j = (-1:ℝ)^j*q^(j*j)/q^(l*j) := by
  unfold p13Term p13Cut
  rw [← neg_one_mul ((q^l)⁻¹), mul_pow, inv_pow, ← pow_mul]
  simp only [div_eq_mul_inv]
  ring

private theorem p13SquareSplit (j k : ℕ) :
    k*k+j*j = ((j-k)^2+(k-j)^2)+2*k*j := by
  rcases le_total k j with h | h
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [show k+d-k=d by omega, show k-(k+d)=0 by omega]
    ring
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [show j-(j+d)=0 by omega, show j+d-j=d by omega]
    ring

private theorem p13Term_center (q : ℝ) (hq0 : 0 < q) (k j : ℕ) :
    q^(k*k)*p13Term q (p13Cut q (2*k)) j =
      (-1:ℝ)^j*q^((j-k)^2+(k-j)^2) := by
  rw [p13Term_cut]
  calc
    _ = ((-1:ℝ)^j*q^(k*k+j*j))/q^(2*k*j) := by
      rw [pow_add]
      simp only [div_eq_mul_inv]
      ring
    _ = _ := by
      rw [p13SquareSplit j k, pow_add]
      field_simp [pow_ne_zero (2*k*j) hq0.ne']

-- At -q^(-2k) the kth term controls the sign, uniformly in every
-- truncation containing that term. Both flanks are bounded by 1/3.
private theorem p13Center_bound (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1/4)
    (m k : ℕ) (hk : k ≤ m) :
    (1:ℝ)/3 ≤ (-1:ℝ)^k*(q^(k*k)*p13Trunc q m (p13Cut q (2*k))) := by
  have hq : q < 1 := by linarith
  let S : ℕ → ℝ := fun j => (-1:ℝ)^j*q^((j-k)^2+(k-j)^2)
  have habs (j : ℕ) : |S j| = q^((j-k)^2+(k-j)^2) := by
    simp only [S, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos hq0]
  have hL : |∑ j ∈ Finset.range k, S j| ≤ 1/3 := by
    rw [← Finset.sum_range_reflect S k]
    calc
      _ ≤ ∑ j ∈ Finset.range k, |S (k-1-j)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range k, q^(j+1) := by
        apply Finset.sum_le_sum
        intro j hj
        have hj' := Finset.mem_range.mp hj
        have hd : k-(k-1-j)=j+1 := by omega
        rw [habs, hd]
        apply pow_le_pow_of_le_one hq0.le hq.le
        have hs : j+1 ≤ (j+1)^2 := by nlinarith [Nat.zero_le j, Nat.zero_le (j*j)]
        omega
      _ ≤ _ := p13GeomTail q hq0 hq1 k
  have hR : |∑ j ∈ Finset.range (m-k), S (k+1+j)| ≤ 1/3 := by
    calc
      _ ≤ ∑ j ∈ Finset.range (m-k), |S (k+1+j)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range (m-k), q^(j+1) := by
        apply Finset.sum_le_sum
        intro j hj
        rw [habs, show k+1+j-k=j+1 by omega]
        apply pow_le_pow_of_le_one hq0.le hq.le
        have hs : j+1 ≤ (j+1)^2 := by nlinarith [Nat.zero_le j, Nat.zero_le (j*j)]
        omega
      _ ≤ _ := p13GeomTail q hq0 hq1 (m-k)
  have hscaled : q^(k*k)*p13Trunc q m (p13Cut q (2*k)) =
      ∑ j ∈ Finset.range (m+1), S j := by
    rw [p13Trunc, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    exact p13Term_center q hq0 k j
  have hS : S k = (-1:ℝ)^k := by simp [S]
  have hsplit : (∑ j ∈ Finset.range (m+1), S j) =
      (∑ j ∈ Finset.range k, S j)+(-1:ℝ)^k+
      (∑ j ∈ Finset.range (m-k), S (k+1+j)) := by
    rw [show m+1=k+1+(m-k) by omega, Finset.sum_range_add,
      Finset.sum_range_succ, hS]
  have hs : (-1:ℝ)^k=1 ∨ (-1:ℝ)^k= -1 := by
    rw [p13Sign_mod k]
    by_cases hp : k%2=0
    · left
      rw [hp,pow_zero]
    · right
      rw [show k%2=1 by omega,pow_one]
  rw [hscaled,hsplit]
  obtain ⟨hL1,hL2⟩ := abs_le.mp hL
  obtain ⟨hR1,hR2⟩ := abs_le.mp hR
  rcases hs with hs | hs <;> rw [hs] <;> linarith

private theorem p13Positive_of_scaled {b s x : ℝ} (hb : 0 < b)
    (h : (1:ℝ)/3 ≤ s*(b*x)) : 0 < s*x := by
  by_contra! hn
  have hh := mul_nonpos_of_nonneg_of_nonpos hb.le hn
  nlinarith only [h,hh]

private theorem p13Center_sign (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1/4) (k : ℕ) :
    0 < (-1:ℝ)^k*p13F q (p13Cut q (2*k)) := by
  have hq : q < 1 := by linarith
  have ht := ((p13Trunc_lim q hq0 hq (p13Cut q (2*k))).const_mul
    (q^(k*k))).const_mul ((-1:ℝ)^k)
  have hb : (1:ℝ)/3 ≤ (-1:ℝ)^k*(q^(k*k)*p13F q (p13Cut q (2*k))) :=
    ge_of_tendsto ht ((eventually_ge_atTop k).mono
      (fun m hm => p13Center_bound q hq0 hq1 m k hm))
  exact p13Positive_of_scaled (pow_pos hq0 _) hb

-- At the intervening odd cut the first 2k+2 terms cancel in pairs.
private theorem p13Odd_prefix (q : ℝ) (hq0 : 0 < q) (k : ℕ) :
    (∑ j ∈ Finset.range (2*k+2), p13Term q (p13Cut q (2*k+1)) j) = 0 := by
  let L := 2*k+1
  let f := p13Term q (p13Cut q L)
  have hp (j : ℕ) (hj : j < L+1) : f (L-j) = -f j := by
    let t := L-j
    have ht : t+j=L := by dsimp [t]; omega
    have hs : (-1:ℝ)^t*(-1:ℝ)^j= -1 := by
      rw [← pow_add,ht]
      dsimp only [L]
      rw [pow_add,pow_mul]
      norm_num
    have hss : (-1:ℝ)^j*(-1:ℝ)^j=1 := by rw [← mul_pow]; norm_num
    have hs' : (-1:ℝ)^t= -(-1:ℝ)^j := by
      calc
        _ = (-1:ℝ)^t*((-1:ℝ)^j*(-1:ℝ)^j) := by rw [hss,mul_one]
        _ = _ := by rw [← mul_assoc,hs]; ring
    have he : t*t+L*j=j*j+L*t := by
      calc
        t*t+L*j = t*t+(t+j)*j := by rw [ht]
        _ = j*j+(t+j)*t := by ring
        _ = j*j+L*t := by rw [ht]
    change p13Term q (p13Cut q L) t = -p13Term q (p13Cut q L) j
    simp only [p13Term_cut]
    rw [← neg_div,hs']
    apply (div_eq_div_iff (pow_ne_zero _ hq0.ne') (pow_ne_zero _ hq0.ne')).2
    calc
      _ = -(-1:ℝ)^j*q^(t*t+L*j) := by rw [pow_add]; ring
      _ = _ := by rw [he,pow_add]; ring
  have h1 := Finset.sum_range_reflect f (L+1)
  have h2 : (∑ j ∈ Finset.range (L+1), f (L+1-1-j)) =
      -(∑ j ∈ Finset.range (L+1), f j) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    rw [show L+1-1-j=L-j by omega]
    exact hp j (Finset.mem_range.mp hj)
  change (∑ j ∈ Finset.range (L+1), f j) = 0
  linarith only [h1,h2]

private theorem p13Odd_tail_term (q : ℝ) (hq0 : 0 < q) (k j : ℕ) :
    p13Term q (p13Cut q (2*k+1)) (2*k+2+j) =
      q^(2*k+2)*((-1:ℝ)^j*q^(j*(2*k+3+j))) := by
  rw [p13Term_cut]
  have hs : (-1:ℝ)^(2*k+2+j)=(-1:ℝ)^j := by
    rw [pow_add, show 2*k+2=2*(k+1) by omega,pow_mul]
    norm_num
  rw [hs]
  have he : (2*k+2+j)*(2*k+2+j) =
      ((2*k+2)+j*(2*k+3+j))+(2*k+1)*(2*k+2+j) := by ring
  rw [he, pow_add q ((2*k+2)+j*(2*k+3+j)) ((2*k+1)*(2*k+2+j)),
    pow_add q (2*k+2) (j*(2*k+3+j))]
  field_simp [pow_ne_zero ((2*k+1)*(2*k+2+j)) hq0.ne']

private theorem p13Odd_bound (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1/4)
    (m k : ℕ) (hm : 2*k+2 ≤ m) :
    ((2:ℝ)/3)*q^(2*k+2) ≤ p13Trunc q m (p13Cut q (2*k+1)) := by
  have hq : q < 1 := by linarith
  let d := m-(2*k+2)
  have he : m+1=(2*k+2)+(d+1) := by dsimp [d]; omega
  rw [p13Trunc,he,Finset.sum_range_add,p13Odd_prefix q hq0 k,zero_add]
  simp_rw [p13Odd_tail_term q hq0 k]
  rw [← Finset.mul_sum]
  let S : ℕ → ℝ := fun j => (-1:ℝ)^j*q^(j*(2*k+3+j))
  have htail : |∑ j ∈ Finset.range d, S (1+j)| ≤ 1/3 := by
    calc
      _ ≤ ∑ j ∈ Finset.range d, |S (1+j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range d, q^(j+1) := by
        apply Finset.sum_le_sum
        intro j hj
        simp only [S,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
          abs_of_pos hq0]
        apply pow_le_pow_of_le_one hq0.le hq.le
        nlinarith [Nat.zero_le j, Nat.zero_le k, Nat.zero_le (j*k), Nat.zero_le (j*j)]
      _ ≤ _ := p13GeomTail q hq0 hq1 d
  have hs : (∑ j ∈ Finset.range (d+1), S j) =
      1+(∑ j ∈ Finset.range d, S (1+j)) := by
    rw [show d+1=1+d by omega,Finset.sum_range_add]
    simp [S]
  change ((2:ℝ)/3)*q^(2*k+2) ≤ q^(2*k+2)*(∑ j ∈ Finset.range (d+1), S j)
  rw [hs]
  calc
    _ = q^(2*k+2)*((2:ℝ)/3) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (by linarith [(abs_le.mp htail).1]) (pow_nonneg hq0.le _)

private theorem p13Odd_sign (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1/4) (k : ℕ) :
    0 < p13F q (p13Cut q (2*k+1)) := by
  have hq : q < 1 := by linarith
  have ht := p13Trunc_lim q hq0 hq (p13Cut q (2*k+1))
  have hb : ((2:ℝ)/3)*q^(2*k+2) ≤ p13F q (p13Cut q (2*k+1)) :=
    ge_of_tendsto ht ((eventually_ge_atTop (2*k+2)).mono
      (fun m hm => p13Odd_bound q hq0 hq1 m k hm))
  exact (mul_pos (by norm_num) (pow_pos hq0 _)).trans_le hb

private theorem p13IVT {f : ℝ → ℝ} (hf : Continuous f) {l u : ℝ} (hlu : l < u)
    (hs : (f l < 0 ∧ 0 < f u) ∨ (0 < f l ∧ f u < 0)) :
    ∃ x : ℝ, l < x ∧ x < u ∧ f x = 0 := by
  have hz : (0:ℝ) ∈ f '' Set.Icc l u := by
    rcases hs with hs | hs
    · exact intermediate_value_Icc hlu.le hf.continuousOn ⟨hs.1.le,hs.2.le⟩
    · exact intermediate_value_Icc' hlu.le hf.continuousOn ⟨hs.2.le,hs.1.le⟩
  obtain ⟨x,hx,hx0⟩ := hz
  refine ⟨x,lt_of_le_of_ne hx.1 ?_,lt_of_le_of_ne hx.2 ?_,hx0⟩
  · intro he
    rw [← he] at hx0
    rcases hs with hs | hs <;> linarith [hs.1]
  · intro he
    rw [he] at hx0
    rcases hs with hs | hs <;> linarith [hs.2]

private theorem p13Trunc_root (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1/4)
    (m j : ℕ) (hj : j < m) :
    ∃ x : ℝ, p13Cut q (2*(j+1)) < x ∧ x < p13Cut q (2*j) ∧
      p13Trunc q m x = 0 := by
  have hq : q < 1 := by linarith
  let f : ℝ → ℝ := fun x => (-1:ℝ)^j*p13Trunc q m x
  have h1 := p13Positive_of_scaled (pow_pos hq0 (j*j))
    (p13Center_bound q hq0 hq1 m j (by omega))
  have h2 := p13Positive_of_scaled (pow_pos hq0 ((j+1)*(j+1)))
    (p13Center_bound q hq0 hq1 m (j+1) (by omega))
  have hl : f (p13Cut q (2*(j+1))) < 0 := by
    rw [pow_succ (-1:ℝ) j] at h2
    dsimp [f]
    nlinarith only [h2]
  have hu : 0 < f (p13Cut q (2*j)) := h1
  obtain ⟨x,hxl,hxu,hx⟩ := p13IVT
    (continuous_const.mul (p13Trunc_cont q m))
    ((p13Cut_anti q hq0 hq) (show 2*j < 2*(j+1) by omega))
    (Or.inl ⟨hl,hu⟩)
  exact ⟨x,hxl,hxu,(mul_eq_zero.mp hx).resolve_left (pow_ne_zero _ (by norm_num))⟩

-- A degree-m polynomial with these m distinct nonzero roots and constant
-- term 1 equals the corresponding normalized product, by interpolation.
private theorem p13Finite_product (q : ℝ) (hq0 : 0 < q) (hq : q < 1)
    (m : ℕ) (r : ℕ → ℝ)
    (hr : ∀ j, j < m → p13Cut q (2*(j+1)) < r j ∧ r j < p13Cut q (2*j) ∧
      p13Trunc q m (r j) = 0) (a : ℂ) :
    (∑ j ∈ Finset.range (m+1), a^j*(q:ℂ)^(j*j)) =
      ∏ j ∈ Finset.range m, (1-a/(r j:ℂ)) := by
  classical
  let P : Polynomial ℂ := ∑ j ∈ Finset.range (m+1),
    Polynomial.C ((q:ℂ)^(j*j))*Polynomial.X^j
  let Q : Polynomial ℂ := ∏ j ∈ Finset.range m,
    (1-Polynomial.X*Polynomial.C ((r j:ℂ)⁻¹))
  have hP : P.natDegree ≤ m := by
    dsimp only [P]
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro j hj
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans
      (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
  have hQ : Q.natDegree ≤ m := by
    dsimp only [Q]
    refine (Polynomial.natDegree_prod_le _ _).trans ?_
    calc
      _ ≤ ∑ j ∈ Finset.range m, (1:ℕ) := by
        apply Finset.sum_le_sum
        intro j hj
        refine (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp) ?_)
        exact Polynomial.natDegree_mul_le.trans (by simp)
      _ = m := by simp
  have hEP (z : ℂ) : P.eval z =
      ∑ j ∈ Finset.range (m+1), z^j*(q:ℂ)^(j*j) := by
    simp [P,Polynomial.eval_finsetSum,mul_comm]
  have hEQ (z : ℂ) : Q.eval z =
      ∏ j ∈ Finset.range m, (1-z/(r j:ℂ)) := by
    dsimp only [Q]
    rw [Polynomial.eval_prod]
    apply Finset.prod_congr rfl
    intro j hj
    simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul,
      Polynomial.eval_X, Polynomial.eval_C, div_eq_mul_inv]
  have hn (j : ℕ) (hj : j < m) : r j < 0 :=
    (hr j hj).2.1.trans (p13Cut_neg q hq0 _)
  have hnc (j : ℕ) (hj : j < m) : (r j:ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_lt (hn j hj))
  have hEP0 : P.eval 0 = 1 := by
    rw [hEP,Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (by omega))]
    · simp
    · intro j hj hj0
      simp [zero_pow hj0]
  have hEQ0 : Q.eval 0 = 1 := by rw [hEQ]; simp
  let z : Fin (m+1) → ℂ := fun i =>
    if i.val < m then (r i.val:ℂ) else 0
  have hinj : Function.Injective z := by
    intro i j hij
    apply Fin.ext
    have hi' := i.isLt
    have hj' := j.isLt
    by_cases hi : i.val < m <;> by_cases hj : j.val < m
    · have hcast : (r i.val:ℂ) = (r j.val:ℂ) := by
        simpa only [z,if_pos hi,if_pos hj] using hij
      have hreal : r i.val=r j.val := by exact_mod_cast hcast
      by_contra hne
      rcases lt_or_gt_of_ne hne with hh | hh
      · have hc := (p13Cut_anti q hq0 hq).antitone
          (show 2*(i.val+1) ≤ 2*j.val by omega)
        linarith [(hr i.val hi).1,(hr j.val hj).2.1]
      · have hc := (p13Cut_anti q hq0 hq).antitone
          (show 2*(j.val+1) ≤ 2*i.val by omega)
        linarith [(hr j.val hj).1,(hr i.val hi).2.1]
    · exact False.elim (hnc i.val hi (by simpa only [z,if_pos hi,if_neg hj] using hij))
    · exact False.elim (hnc j.val hj (by simpa only [z,if_neg hi,if_pos hj] using hij.symm))
    · omega
  have heval (i : Fin (m+1)) : P.eval (z i) = Q.eval (z i) := by
    by_cases hi : i.val < m
    · rw [show z i=(r i.val:ℂ) by simp [z,hi],hEP,hEQ]
      have h1 : (∑ j ∈ Finset.range (m+1), (r i.val:ℂ)^j*(q:ℂ)^(j*j)) = 0 := by
        have hh := congrArg (fun x : ℝ => (x:ℂ)) (hr i.val hi).2.2
        simpa [p13Trunc,p13Term] using hh
      have h2 : (∏ j ∈ Finset.range m, (1-(r i.val:ℂ)/(r j:ℂ))) = 0 := by
        apply Finset.prod_eq_zero (Finset.mem_range.mpr hi)
        rw [div_self (hnc i.val hi),sub_self]
      rw [h1,h2]
    · rw [show z i=0 by simp [z,hi],hEP0,hEQ0]
  have hPQ : P=Q :=
    Polynomial.eq_of_natDegree_lt_card_of_eval_eq P Q hinj heval
      (by simpa using Nat.lt_succ_of_le (max_le hP hQ))
  rw [← hEP,hPQ,hEQ]

private theorem p13Root_neg (q : ℝ) (hq0 : 0 < q) (j : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc (p13Cut q (2*(j+1))) (p13Cut q (2*j))) : x < 0 :=
  hx.2.trans_lt (p13Cut_neg q hq0 _)

private theorem p13Factor_bound (q : ℝ) (hq0 : 0 < q) (hq : q < 1) (a : ℂ)
    (j : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc (p13Cut q (2*(j+1))) (p13Cut q (2*j))) :
    ‖-(a/(x:ℂ))‖ ≤ ‖a‖*q^j := by
  have hn := p13Root_neg q hq0 j hx
  have hle : (q^(2*j))⁻¹ ≤ -x := by
    have hh := hx.2
    unfold p13Cut at hh
    linarith
  have hi : (-x)⁻¹ ≤ q^(2*j) := by
    simpa only [inv_inv] using inv_anti₀ (inv_pos.mpr (pow_pos hq0 (2*j))) hle
  rw [norm_neg,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_neg hn,div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left
    (hi.trans (pow_le_pow_of_le_one hq0.le hq.le (by omega))) (norm_nonneg a)

private theorem p13Factor_summable (q : ℝ) (hq0 : 0 < q) (hq : q < 1)
    (v : ℕ → ℝ)
    (hv : ∀ j, v j ∈ Set.Icc (p13Cut q (2*(j+1))) (p13Cut q (2*j))) (a : ℂ) :
    Summable (fun j : ℕ => ‖-(a/(v j:ℂ))‖) := by
  apply ((summable_geometric_of_lt_one hq0.le hq).mul_left ‖a‖).of_norm_bounded
  intro j
  rw [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
  exact p13Factor_bound q hq0 hq a j (hv j)

-- Compactness in the product of the closed real brackets supplies a common
-- limiting root array. Use a single ultrafilter for all coordinates and all
-- values of a. The finite-subset expansion gives dominated convergence of
-- the products, including when a factor is zero.
private theorem p13Limit_product (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1/4) :
    ∃ v : ℕ → ℝ,
      (∀ j, v j ∈ Set.Icc (p13Cut q (2*(j+1))) (p13Cut q (2*j))) ∧
      (∀ a : ℂ, Multipliable (fun j : ℕ => 1-a/(v j:ℂ)) ∧
        ch13Partial (q:ℂ) a = ∏' j : ℕ, (1-a/(v j:ℂ))) := by
  classical
  have hq : q < 1 := by linarith
  have hex (m j : ℕ) : ∃ x : ℝ,
      x ∈ Set.Icc (p13Cut q (2*(j+1))) (p13Cut q (2*j)) ∧
      (j < m → p13Cut q (2*(j+1)) < x ∧ x < p13Cut q (2*j) ∧
        p13Trunc q m x = 0) := by
    by_cases hj : j < m
    · obtain ⟨x,hl,hu,hx⟩ := p13Trunc_root q hq0 hq1 m j hj
      exact ⟨x,⟨hl.le,hu.le⟩,fun _ => ⟨hl,hu,hx⟩⟩
    · exact ⟨p13Cut q (2*j),
        ⟨(p13Cut_anti q hq0 hq).antitone (by omega),le_rfl⟩,
        fun h => False.elim (hj h)⟩
  choose r hr using hex
  have hfinite (m : ℕ) (a : ℂ) :
      (∑ j ∈ Finset.range (m+1), a^j*(q:ℂ)^(j*j)) =
        ∏ j ∈ Finset.range m, (1-a/(r m j:ℂ)) :=
    p13Finite_product q hq0 hq m (r m) (fun j hj => (hr m j).2 hj) a
  let U : Ultrafilter ℕ := Ultrafilter.of atTop
  have hU : (↑U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  let box : Set (ℕ → ℝ) := {v | ∀ j,
    v j ∈ Set.Icc (p13Cut q (2*(j+1))) (p13Cut q (2*j))}
  have hcompact : IsCompact box := by
    exact isCompact_pi_infinite (fun _ => isCompact_Icc)
  have hmem : (↑(U.map r) : Filter (ℕ → ℝ)) ≤ 𝓟 box := by
    rw [Ultrafilter.coe_map,le_principal_iff]
    change ∀ᶠ m in (↑U : Filter ℕ), r m ∈ box
    exact Eventually.of_forall (fun m j => (hr m j).1)
  obtain ⟨v,hv,hlim⟩ := hcompact.ultrafilter_le_nhds (U.map r) hmem
  have hvlim : Tendsto r (↑U : Filter ℕ) (𝓝 v) := hlim
  have hvj (j : ℕ) : Tendsto (fun m => r m j) (↑U : Filter ℕ) (𝓝 (v j)) :=
    (tendsto_pi_nhds.mp hvlim) j
  change ∀ j, v j ∈ Set.Icc (p13Cut q (2*(j+1))) (p13Cut q (2*j)) at hv
  refine ⟨v,hv,?_⟩
  intro a
  let w : ℕ → ℕ → ℂ := fun m j => if j < m then -(a/(r m j:ℂ)) else 0
  let W : ℕ → ℂ := fun j => -(a/(v j:ℂ))
  have hmajor : Summable (fun j : ℕ => ‖a‖*q^j) :=
    (summable_geometric_of_lt_one hq0.le hq).mul_left ‖a‖
  have hb (m j : ℕ) : ‖w m j‖ ≤ ‖a‖*q^j := by
    by_cases hj : j < m
    · simpa only [w,if_pos hj] using p13Factor_bound q hq0 hq a j (hr m j).1
    · simp only [w,if_neg hj,norm_zero]
      positivity
  have hw (m : ℕ) : Summable (fun j => ‖w m j‖) := by
    apply hmajor.of_norm_bounded
    intro j
    rw [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]
    exact hb m j
  have hW : Summable (fun j => ‖W j‖) := p13Factor_summable q hq0 hq v hv a
  have hp (j : ℕ) : Tendsto (fun m => w m j) (↑U : Filter ℕ) (𝓝 (W j)) := by
    have hz : (v j:ℂ) ≠ 0 := by
      exact_mod_cast (ne_of_lt (p13Root_neg q hq0 j (hv j)))
    have hcast : Tendsto (fun m => (r m j:ℂ)) (↑U : Filter ℕ) (𝓝 (v j:ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp (hvj j)
    have ht : Tendsto (fun m => -(a/(r m j:ℂ))) (↑U : Filter ℕ) (𝓝 (W j)) :=
      (tendsto_const_nhds.div hcast hz).neg
    apply ht.congr'
    filter_upwards [(eventually_gt_atTop j).filter_mono hU] with m hm
    simp only [w,if_pos hm]
  have hdom : Summable (fun s : Finset ℕ => ∏ j ∈ s, (‖a‖*q^j)) :=
    summable_finsetProd_of_summable_nonneg (fun j => by positivity) hmajor
  have hprod : Tendsto (fun m => ∑' s : Finset ℕ, ∏ j ∈ s, w m j)
      (↑U : Filter ℕ) (𝓝 (∑' s : Finset ℕ, ∏ j ∈ s, W j)) := by
    apply tendsto_tsum_of_dominated_convergence hdom
    · intro s
      apply tendsto_finsetProd
      intro j hj
      exact hp j
    · exact Eventually.of_forall (fun m s =>
        (Finset.norm_prod_le _ _).trans
          (Finset.prod_le_prod (fun j _ => norm_nonneg _) (fun j _ => hb m j)))
  have hrow (m : ℕ) : (∑' s : Finset ℕ, ∏ j ∈ s, w m j) =
      ∏ j ∈ Finset.range m, (1-a/(r m j:ℂ)) := by
    rw [← tprod_one_add (summable_finsetProd_of_summable_norm (hw m))]
    have hcut : (∏' j : ℕ, (1+w m j)) =
        ∏ j ∈ Finset.range m, (1+w m j) := by
      apply tprod_eq_prod
      intro j hj
      have hj' : ¬ j < m := by simpa only [Finset.mem_range] using hj
      simp only [w,if_neg hj',add_zero]
    rw [hcut]
    apply Finset.prod_congr rfl
    intro j hj
    simp only [w,if_pos (Finset.mem_range.mp hj),sub_eq_add_neg]
  have hsum : Tendsto (fun m : ℕ =>
      ∑ j ∈ Finset.range (m+1), a^j*(q:ℂ)^(j*j)) (↑U : Filter ℕ)
      (𝓝 (ch13Partial (q:ℂ) a)) :=
    ((p13Summable q hq0 hq a).hasSum.tendsto_sum_nat.comp
      (Filter.tendsto_add_atTop_nat 1)).mono_left hU
  have hh := tendsto_nhds_unique hsum
    (hprod.congr (fun m => (hrow m).trans (hfinite m a).symm))
  rw [← tprod_one_add (summable_finsetProd_of_summable_norm hW)] at hh
  refine ⟨?_,?_⟩
  · exact (multipliable_one_add_of_summable hW).congr
      (fun j => by simp only [W,sub_eq_add_neg])
  · simpa only [W,sub_eq_add_neg] using hh

-- The parity brackets in the platform are the appropriate half of the
-- broad intervals. The signs are strict even at the odd cuts.
private theorem p13Narrow_exists (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1/4) (j : ℕ) :
    ∃ x : ℝ, ch13PLo q (j+1) < x ∧ x < ch13PHi q (j+1) ∧
      ch13Partial (q:ℂ) (x:ℂ) = 0 := by
  have hq : q < 1 := by linarith
  have hmid := p13Odd_sign q hq0 hq1 j
  have h1 : 2*(j+1)-1=2*j+1 := by omega
  have h2 : 2*(j+1)-2=2*j := by omega
  by_cases hp : (j+1)%2=1
  · have hc := p13Center_sign q hq0 hq1 (j+1)
    rw [p13Sign_mod (j+1),hp,pow_one] at hc
    have hn : p13F q (p13Cut q (2*(j+1))) < 0 := by linarith
    obtain ⟨x,hl,hu,hx⟩ := p13IVT (p13F_cont q hq0 hq)
      ((p13Cut_anti q hq0 hq) (show 2*j+1 < 2*(j+1) by omega))
      (Or.inl ⟨hn,hmid⟩)
    refine ⟨x,?_,?_,?_⟩
    · simpa only [ch13PLo,if_pos hp,p13Cut] using hl
    · simpa only [ch13PHi,if_pos hp,h1,p13Cut] using hu
    · rw [← p13F_cast q x,hx]
      norm_num
  · have hj : j%2=1 := by omega
    have hc := p13Center_sign q hq0 hq1 j
    rw [p13Sign_mod j,hj,pow_one] at hc
    have hn : p13F q (p13Cut q (2*j)) < 0 := by linarith
    obtain ⟨x,hl,hu,hx⟩ := p13IVT (p13F_cont q hq0 hq)
      ((p13Cut_anti q hq0 hq) (show 2*j < 2*j+1 by omega))
      (Or.inr ⟨hmid,hn⟩)
    refine ⟨x,?_,?_,?_⟩
    · simpa only [ch13PLo,if_neg hp,h1,p13Cut] using hl
    · simpa only [ch13PHi,if_neg hp,h2,p13Cut] using hu
    · rw [← p13F_cast q x,hx]
      norm_num

private theorem p13Narrow_subset (q : ℝ) (hq0 : 0 < q) (hq : q < 1) (j : ℕ)
    {x : ℝ} (hl : ch13PLo q (j+1) < x) (hu : x < ch13PHi q (j+1)) :
    p13Cut q (2*(j+1)) < x ∧ x < p13Cut q (2*j) := by
  have h1 : 2*(j+1)-1=2*j+1 := by omega
  have h2 : 2*(j+1)-2=2*j := by omega
  by_cases hp : (j+1)%2=1
  · have hL : p13Cut q (2*(j+1)) < x := by
      simpa only [ch13PLo,if_pos hp,p13Cut] using hl
    have hU : x < p13Cut q (2*j+1) := by
      simpa only [ch13PHi,if_pos hp,h1,p13Cut] using hu
    exact ⟨hL,hU.trans ((p13Cut_anti q hq0 hq) (by omega))⟩
  · have hL : p13Cut q (2*j+1) < x := by
      simpa only [ch13PLo,if_neg hp,h1,p13Cut] using hl
    have hU : x < p13Cut q (2*j) := by
      simpa only [ch13PHi,if_neg hp,h2,p13Cut] using hu
    exact ⟨((p13Cut_anti q hq0 hq) (by omega)).trans hL,hU⟩

private theorem p13Identify_root (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1/4)
    (v : ℕ → ℝ)
    (hv : ∀ j, v j ∈ Set.Icc (p13Cut q (2*(j+1))) (p13Cut q (2*j)))
    (hprod : ∀ a : ℂ, Multipliable (fun j : ℕ => 1-a/(v j:ℂ)) ∧
      ch13Partial (q:ℂ) a = ∏' j : ℕ, (1-a/(v j:ℂ))) (j : ℕ) :
    ch13PartialRoot q (j+1) = v j := by
  classical
  have hq : q < 1 := by linarith
  have hex := p13Narrow_exists q hq0 hq1 j
  let x := ch13PartialRoot q (j+1)
  have hx : ch13PLo q (j+1) < x ∧ x < ch13PHi q (j+1) ∧
      ch13Partial (q:ℂ) (x:ℂ) = 0 := by
    dsimp only [x,ch13PartialRoot,ch13RootIn]
    rw [dif_pos hex]
    exact Classical.choose_spec hex
  have hb := p13Narrow_subset q hq0 hq j hx.1 hx.2.1
  have hzero : (∏' n : ℕ, (1-(x:ℂ)/(v n:ℂ)))=0 :=
    (hprod (x:ℂ)).2.symm.trans hx.2.2
  have hz : ∃ n : ℕ, 1-(x:ℂ)/(v n:ℂ)=0 := by
    by_contra! hn
    have hh := tprod_one_add_ne_zero_of_summable
      (f := fun n : ℕ => -((x:ℂ)/(v n:ℂ)))
      (fun n => by simpa only [sub_eq_add_neg] using hn n)
      (p13Factor_summable q hq0 hq v hv (x:ℂ))
    exact hh (by simpa only [sub_eq_add_neg] using hzero)
  obtain ⟨n,hn⟩ := hz
  have hvn : (v n:ℂ) ≠ 0 := by
    exact_mod_cast (ne_of_lt (p13Root_neg q hq0 n (hv n)))
  have hec : (x:ℂ)=(v n:ℂ) := by
    have hh := (div_eq_iff hvn).mp (sub_eq_zero.mp hn).symm
    simpa only [one_mul] using hh
  have he : x=v n := by exact_mod_cast hec
  have hnj : n=j := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hc := (p13Cut_anti q hq0 hq).antitone
        (show 2*(n+1) ≤ 2*j by omega)
      linarith [(hv n).1,hb.2]
    · have hc := (p13Cut_anti q hq0 hq).antitone
        (show 2*(j+1) ≤ 2*n by omega)
      linarith [(hv n).2,hb.1]
  rw [hnj] at he
  exact he


theorem entry_13_11_1_product (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1 / 4) (a : ℂ) :
    (∀ N : ℕ, 0 < N → ch13PartialRoot q N ≠ 0 ∧
      1 + ch13Correction q N ≠ 0) ∧
    Multipliable (fun n : ℕ => 1 + a * (q : ℂ) ^ (2 * n + 1) * (1 + ch13Correction q (n + 1))) ∧
    HasSum (fun n : ℕ => a ^ n * (q : ℂ) ^ (n * n))
      (∏' n : ℕ, (1 + a * (q : ℂ) ^ (2 * n + 1) * (1 + ch13Correction q (n + 1)))) := by
  have hq : q < 1 := by linarith
  obtain ⟨v,hv,hprod⟩ := p13Limit_product q hq0 hq1
  have hroot (j : ℕ) : ch13PartialRoot q (j+1) = v j :=
    p13Identify_root q hq0 hq1 v hv hprod j
  have hn (j : ℕ) : ch13PartialRoot q (j+1) ≠ 0 := by
    rw [hroot j]
    exact ne_of_lt (p13Root_neg q hq0 j (hv j))
  have hqC : (q:ℂ) ≠ 0 := by exact_mod_cast hq0.ne'
  have he (j : ℕ) :
      1+a*(q:ℂ)^(2*j+1)*(1+ch13Correction q (j+1)) =
        1-a/(v j:ℂ) := by
    unfold ch13Correction
    rw [hroot j,show 2*(j+1)-1=2*j+1 by omega]
    push_cast
    have hvC : (v j:ℂ) ≠ 0 := by
      exact_mod_cast (ne_of_lt (p13Root_neg q hq0 j (hv j)))
    field_simp [pow_ne_zero (2*j+1) hqC,hvC]
    ring
  refine ⟨?_,?_,?_⟩
  · intro N hN
    cases N with
    | zero => omega
    | succ j =>
      refine ⟨hn j,?_⟩
      have hh : 1+ch13Correction q (j+1) =
          ((-(q^(2*(j+1)-1))⁻¹/ch13PartialRoot q (j+1):ℝ):ℂ) := by
        unfold ch13Correction
        ring
      rw [hh]
      exact_mod_cast (div_ne_zero
        (neg_ne_zero.mpr (inv_ne_zero (pow_ne_zero _ hq0.ne'))) (hn j))
  · exact (hprod a).1.congr (fun j => (he j).symm)
  · have hs := (p13Summable q hq0 hq a).hasSum
    change HasSum (fun n : ℕ => a^n*(q:ℂ)^(n*n)) (ch13Partial (q:ℂ) a) at hs
    rw [(hprod a).2] at hs
    simpa only [he] using hs
end RamanujanLostNotebook.PartI


