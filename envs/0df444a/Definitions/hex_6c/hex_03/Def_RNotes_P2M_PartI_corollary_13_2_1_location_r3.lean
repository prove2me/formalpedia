-- Prove2me | Definitions.hex_6c.hex_03.Def_RNotes_P2M_PartI_corollary_13_2_1_location_r3
-- name    : RNotes_P2M_PartI_corollary_13_2_1_location_r3
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T02:56:17.332077+00:00
-- url     : https://prove2.me/theorems/6c033f15-2cca-5736-a0f0-28f158399b94
-- title:
--   Lost Notebook formalization support module P2M.PartI.corollary_13_2_1_location
-- statement:
--   Support module `RNotes.P2M.PartI.corollary_13_2_1_location` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 20 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.corollary_13_2_1_location of the rnote repository at 4d5ddaa8.

import Definitions.hex_88.hex_a9.Def_RamanujanLostNotebook_PartI_ch13_ch13Gaussian
import Definitions.hex_36.hex_ab.Def_RamanujanLostNotebook_PartI_ch13_ch13K
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.corollary_13_2_1_location`

Title: Unique zero in each corrected interval.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 13, Corollary 13.2.1, p. 288.
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI

open scoped BigOperators

private noncomputable def locG (q : ℝ) : ℕ → ℕ → ℝ
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, j + 1 => locG q n j + q ^ (j + 1) * locG q n (j + 1)

private lemma locG_cast (q : ℝ) (n j : ℕ) :
    (locG q n j : ℂ) = ch13Gaussian (q : ℂ) n j := by
  induction n generalizing j with
  | zero => cases j <;> simp [locG, ch13Gaussian]
  | succ n ih =>
    cases j <;> simp [locG, ch13Gaussian, ih, Complex.ofReal_add,
      Complex.ofReal_mul, Complex.ofReal_pow]

private lemma locG_nonneg (q : ℝ) (hq : 0 ≤ q) (n j : ℕ) :
    0 ≤ locG q n j := by
  induction n generalizing j with
  | zero => cases j <;> simp [locG]
  | succ n ih =>
    cases j with
    | zero => simp [locG]
    | succ j =>
      simp only [locG]
      exact add_nonneg (ih j) (mul_nonneg (pow_nonneg hq _) (ih (j+1)))

private lemma locG_lower (q : ℝ) (hq : 0 ≤ q) (n j : ℕ) (hj : j ≤ n) :
    1 ≤ locG q n j := by
  induction n generalizing j with
  | zero =>
    have he : j = 0 := by omega
    subst j
    simp [locG]
  | succ n ih =>
    cases j with
    | zero => simp [locG]
    | succ j =>
      simp only [locG]
      exact (ih j (by omega)).trans
        (le_add_of_nonneg_right (mul_nonneg (pow_nonneg hq _)
          (locG_nonneg q hq n (j+1))))

private lemma locG_upper_aux (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1/4)
    (n j : ℕ) :
    locG q n j ≤ 3/2 - (1/2 : ℝ) * (1/4 : ℝ)^j := by
  induction n generalizing j with
  | zero =>
    cases j with
    | zero => norm_num [locG]
    | succ j =>
      simp only [locG]
      have hp : (1/4 : ℝ)^(j+1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
  | succ n ih =>
    cases j with
    | zero => norm_num [locG]
    | succ j =>
      simp only [locG]
      have hg : locG q n (j+1) ≤ (3/2 : ℝ) :=
        (ih (j+1)).trans (sub_le_self _ (by positivity))
      have hp : q^(j+1) ≤ (1/4 : ℝ)^(j+1) :=
        pow_le_pow_left₀ h0 h1 _
      have hm : q^(j+1) * locG q n (j+1) ≤
          (3/2 : ℝ) * (1/4 : ℝ)^(j+1) := by
        calc
          _ ≤ q^(j+1) * (3/2 : ℝ) :=
            mul_le_mul_of_nonneg_left hg (pow_nonneg h0 _)
          _ ≤ (1/4 : ℝ)^(j+1) * (3/2 : ℝ) :=
            mul_le_mul_of_nonneg_right hp (by norm_num)
          _ = _ := by ring
      calc
        _ ≤ (3/2 - (1/2 : ℝ) * (1/4 : ℝ)^j) +
            (3/2 : ℝ) * (1/4 : ℝ)^(j+1) := add_le_add (ih j) hm
        _ = _ := by rw [pow_succ]; ring

private lemma locG_upper (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1/4)
    (n j : ℕ) : locG q n j ≤ 3/2 :=
  (locG_upper_aux q h0 h1 n j).trans (sub_le_self _ (by positivity))

private noncomputable def locPoly (q : ℝ) (n : ℕ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range (n+1), Polynomial.monomial j (locG q n j * q^(j*j+j))

private lemma loc_eval (q : ℝ) (n : ℕ) (x : ℝ) :
    (locPoly q n).eval x =
      ∑ j ∈ Finset.range (n+1), locG q n j * q^(j*j+j) * x^j := by
  simp only [locPoly, Polynomial.eval_finsetSum, Polynomial.eval_monomial]

private lemma loc_cast (q : ℝ) (n : ℕ) (x : ℝ) :
    Complex.ofReal ((locPoly q n).eval x) = ch13K (q : ℂ) n (x : ℂ) := by
  rw [loc_eval, ch13K]
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow, locG_cast]

private noncomputable def locGrid (q : ℝ) (i : ℕ) : ℝ :=
  -(q ^ (2*i+1))⁻¹

private lemma locGrid_anti (q : ℝ) (h0 : 0 < q) (h1 : q < 1) :
    StrictAnti (locGrid q) := by
  intro i j hij
  unfold locGrid
  apply neg_lt_neg
  exact (inv_lt_inv₀ (pow_pos h0 _) (pow_pos h0 _)).2
    (pow_lt_pow_right_of_lt_one₀ h0 h1 (by omega))

private lemma loc_exp (i j : ℕ) :
    i*i + (j*j+j) = (2*i+1)*j + (i-j+(j-i))*(i-j+(j-i)) := by
  let d := i-j+(j-i)
  change i*i + (j*j+j) = (2*i+1)*j + d*d
  by_cases h : j ≤ i
  · have hd : i = j+d := by dsimp [d]; omega
    calc
      _ = (j+d)*(j+d) + (j*j+j) := by rw [← hd]
      _ = (2*(j+d)+1)*j + d*d := by ring
      _ = _ := by rw [← hd]
  · have hd : j = i+d := by dsimp [d]; omega
    calc
      _ = i*i + ((i+d)*(i+d)+(i+d)) := by rw [← hd]
      _ = (2*i+1)*(i+d) + d*d := by ring
      _ = _ := by rw [← hd]

private lemma loc_term (q : ℝ) (h0 : 0 < q) (n i j : ℕ) :
    q^(i*i) * (locG q n j * q^(j*j+j) * (locGrid q i)^j) =
      (-1 : ℝ)^j * (locG q n j * q^((i-j+(j-i))*(i-j+(j-i)))) := by
  have hp : q^(i*i) * q^(j*j+j) =
      q^((2*i+1)*j) * q^((i-j+(j-i))*(i-j+(j-i))) := by
    rw [← pow_add, ← pow_add, loc_exp]
  unfold locGrid
  rw [show -(q^(2*i+1))⁻¹ = (-1 : ℝ) * (q^(2*i+1))⁻¹ by ring,
    mul_pow, inv_pow, ← pow_mul]
  calc
    _ = (-1 : ℝ)^j * locG q n j * (q^(i*i)*q^(j*j+j)) *
        (q^((2*i+1)*j))⁻¹ := by ring
    _ = _ := by
      rw [hp]
      field_simp [h0.ne'] <;> ring

private lemma loc_geo_step (q : ℝ) (h1 : q < 1) :
    q * (q/(1-q)) + q = q/(1-q) := by
  field_simp [(sub_pos.mpr h1).ne'] <;> ring

private lemma loc_geo_right (q : ℝ) (h0 : 0 < q) (h1 : q < 1) (m : ℕ) :
    (∑ j ∈ Finset.range m, q^(j+1)) ≤ q/(1-q) := by
  induction m with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    exact div_nonneg h0.le (sub_pos.mpr h1).le
  | succ m ih =>
    rw [Finset.sum_range_succ']
    have he : (∑ j ∈ Finset.range m, q^(j+1+1)) =
        q * (∑ j ∈ Finset.range m, q^(j+1)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      rw [pow_succ]
      ring
    rw [he]
    simp only [Nat.zero_add, pow_one]
    calc
      _ ≤ q * (q/(1-q)) + q := add_le_add
        (mul_le_mul_of_nonneg_left ih h0.le) (le_refl q)
      _ = _ := loc_geo_step q h1

private lemma loc_geo_left (q : ℝ) (h0 : 0 < q) (h1 : q < 1) (m : ℕ) :
    (∑ j ∈ Finset.range m, q^(m-j)) ≤ q/(1-q) := by
  induction m with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty]
    exact div_nonneg h0.le (sub_pos.mpr h1).le
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have he : (∑ j ∈ Finset.range m, q^(m+1-j)) =
        q * (∑ j ∈ Finset.range m, q^(m-j)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      have hj' := Finset.mem_range.mp hj
      rw [show m+1-j = (m-j)+1 by omega, pow_succ]
      ring
    rw [he, show m+1-m = 1 by omega, pow_one]
    calc
      _ ≤ q * (q/(1-q)) + q := add_le_add
        (mul_le_mul_of_nonneg_left ih h0.le) (le_refl q)
      _ = _ := loc_geo_step q h1

private lemma loc_sign_sq (i : ℕ) : (-1 : ℝ)^i * (-1 : ℝ)^i = 1 := by
  rw [← mul_pow]
  norm_num

private lemma loc_grid_sign (q : ℝ) (h0 : 0 < q) (h1 : q < 1/4)
    (n i : ℕ) (hi : i ≤ n) :
    0 < (-1 : ℝ)^i * (locPoly q n).eval (locGrid q i) := by
  have hq1 : q < 1 := by linarith
  let f : ℕ → ℝ := fun j => (-1 : ℝ)^i *
    ((-1 : ℝ)^j * (locG q n j * q^((i-j+(j-i))*(i-j+(j-i)))))
  have hnorm : q^(i*i) * ((-1 : ℝ)^i * (locPoly q n).eval (locGrid q i)) =
      ∑ j ∈ Finset.range (n+1), f j := by
    rw [loc_eval, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    dsimp only [f]
    calc
      _ = (-1 : ℝ)^i * (q^(i*i) *
          (locG q n j * q^(j*j+j) * (locGrid q i)^j)) := by ring
      _ = _ := by rw [loc_term q h0 n i j]
  have hf (j : ℕ) (hj : j ≠ i) :
      |f j| ≤ (3/2 : ℝ) * q^(i-j+(j-i)) := by
    let d := i-j+(j-i)
    change |(-1 : ℝ)^i * ((-1 : ℝ)^j * (locG q n j * q^(d*d)))| ≤
      (3/2 : ℝ) * q^d
    have hd : 1 ≤ d := by dsimp [d]; omega
    have hd' : d ≤ d*d := by
      calc
        d = d*1 := by simp
        _ ≤ d*d := Nat.mul_le_mul_left d hd
    have hp : q^(d*d) ≤ q^d := pow_right_anti₀ h0.le hq1.le hd'
    rw [abs_mul, abs_neg_one_pow, one_mul, abs_mul, abs_neg_one_pow, one_mul,
      abs_mul, abs_of_nonneg (locG_nonneg q h0.le n j),
      abs_of_nonneg (pow_nonneg h0.le _)]
    exact mul_le_mul (locG_upper q h0.le h1.le n j) hp
      (pow_nonneg h0.le _) (by norm_num)
  have hcenter : f i = locG q n i := by
    dsimp only [f]
    simp only [Nat.sub_self, add_zero, mul_zero, pow_zero, mul_one]
    calc
      _ = ((-1 : ℝ)^i * (-1 : ℝ)^i) * locG q n i := by ring
      _ = _ := by rw [loc_sign_sq, one_mul]
  have hleft : |∑ j ∈ Finset.range i, f j| ≤ (3/2 : ℝ) * (q/(1-q)) := by
    calc
      _ ≤ ∑ j ∈ Finset.range i, |f j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range i, (3/2 : ℝ) * q^(i-j) := by
        apply Finset.sum_le_sum
        intro j hj
        have hj' := Finset.mem_range.mp hj
        have hd : i-j+(j-i) = i-j := by omega
        simpa only [hd] using hf j hj'.ne
      _ = (3/2 : ℝ) * (∑ j ∈ Finset.range i, q^(i-j)) := by
        rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (loc_geo_left q h0 hq1 i) (by norm_num)
  have hright : |∑ j ∈ Finset.range (n-i), f (i+1+j)| ≤
      (3/2 : ℝ) * (q/(1-q)) := by
    calc
      _ ≤ ∑ j ∈ Finset.range (n-i), |f (i+1+j)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range (n-i), (3/2 : ℝ) * q^(j+1) := by
        apply Finset.sum_le_sum
        intro j hj
        have hd : i-(i+1+j)+((i+1+j)-i) = j+1 := by omega
        simpa only [hd] using hf (i+1+j) (by omega)
      _ = (3/2 : ℝ) * (∑ j ∈ Finset.range (n-i), q^(j+1)) := by
        rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (loc_geo_right q h0 hq1 (n-i)) (by norm_num)
  have hsum : (∑ j ∈ Finset.range (n+1), f j) =
      (∑ j ∈ Finset.range i, f j) + f i +
        (∑ j ∈ Finset.range (n-i), f (i+1+j)) := by
    calc
      _ = ∑ j ∈ Finset.range ((i+1)+(n-i)), f j := by
        rw [show (i+1)+(n-i) = n+1 by omega]
      _ = _ := by rw [Finset.sum_range_add, Finset.sum_range_succ]
  have hsmall : q/(1-q) < (1/3 : ℝ) :=
    (div_lt_iff₀ (sub_pos.mpr hq1)).2 (by linarith)
  have ht : 0 < ∑ j ∈ Finset.range (n+1), f j := by
    rw [hsum, hcenter]
    have hl := neg_abs_le (∑ j ∈ Finset.range i, f j)
    have hr := neg_abs_le (∑ j ∈ Finset.range (n-i), f (i+1+j))
    linarith only [hl, hr, hleft, hright, locG_lower q h0.le n i hi, hsmall]
  rw [← hnorm] at ht
  by_contra! hbad
  exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos
    (pow_nonneg h0.le _) hbad)) ht

private lemma loc_interval_exists (q : ℝ) (h0 : 0 < q) (h1 : q < 1/4)
    (n k : ℕ) (hk : k < n) :
    ∃ x : ℝ, locGrid q (k+1) < x ∧ x < locGrid q k ∧
      (locPoly q n).eval x = 0 := by
  let p := locPoly q n
  have hq1 : q < 1 := by linarith
  have hgrid : locGrid q (k+1) < locGrid q k :=
    locGrid_anti q h0 hq1 (by omega)
  have ha : 0 < (-1 : ℝ)^k * p.eval (locGrid q k) :=
    loc_grid_sign q h0 h1 n k hk.le
  have hb : 0 < (-1 : ℝ)^(k+1) * p.eval (locGrid q (k+1)) :=
    loc_grid_sign q h0 h1 n (k+1) (by omega)
  have hsign : (-1 : ℝ)^(k+1) * (-1 : ℝ)^k = -1 := by
    calc
      _ = -((-1 : ℝ)^k * (-1 : ℝ)^k) := by rw [pow_succ]; ring
      _ = _ := by rw [loc_sign_sq]
  have hp : p.eval (locGrid q (k+1)) * p.eval (locGrid q k) < 0 := by
    have hm := mul_pos hb ha
    have he :
        ((-1 : ℝ)^(k+1) * p.eval (locGrid q (k+1))) *
          ((-1 : ℝ)^k * p.eval (locGrid q k)) =
        -(p.eval (locGrid q (k+1)) * p.eval (locGrid q k)) := by
      calc
        _ = ((-1 : ℝ)^(k+1) * (-1 : ℝ)^k) *
            (p.eval (locGrid q (k+1)) * p.eval (locGrid q k)) := by ring
        _ = _ := by rw [hsign]; ring
    rw [he] at hm
    exact neg_pos.mp hm
  rcases mul_neg_iff.mp hp with h | h
  · have hz : (0 : ℝ) ∈ Set.Ioo (p.eval (locGrid q k))
        (p.eval (locGrid q (k+1))) := ⟨h.2, h.1⟩
    obtain ⟨x, hx, he⟩ := intermediate_value_Ioo' hgrid.le p.continuousOn hz
    exact ⟨x, hx.1, hx.2, he⟩
  · have hz : (0 : ℝ) ∈ Set.Ioo (p.eval (locGrid q (k+1)))
        (p.eval (locGrid q k)) := ⟨h.1, h.2⟩
    obtain ⟨x, hx, he⟩ := intermediate_value_Ioo hgrid.le p.continuousOn hz
    exact ⟨x, hx.1, hx.2, he⟩

theorem corollary_13_2_1_location (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1 / 4) (n i : ℕ) (hi0 : 0 < i) (hin : i ≤ n) :
    ∃! x : ℝ, -(q ^ (2 * i + 1))⁻¹ < x ∧ x < -(q ^ (2 * i - 1))⁻¹ ∧
      ch13K (q : ℂ) n (x : ℂ) = 0 := by
  classical
  let p := locPoly q n
  have hqone : q < 1 := by linarith
  have hgrid := locGrid_anti q hq0 hqone
  have hroot_iff (x : ℝ) :
      ch13K (q : ℂ) n (x : ℂ) = 0 ↔ p.eval x = 0 := by
    change ch13K (q : ℂ) n (x : ℂ) = 0 ↔ (locPoly q n).eval x = 0
    rw [← loc_cast q n x, Complex.ofReal_eq_zero]
  have hp0 : p ≠ 0 := by
    intro h
    have hs := loc_grid_sign q hq0 hq1 n 0 (Nat.zero_le n)
    change 0 < (-1 : ℝ)^0 * p.eval (locGrid q 0) at hs
    rw [h] at hs
    simpa using hs
  have hdeg : p.natDegree ≤ n := by
    dsimp only [p, locPoly]
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro j hj
    exact (Polynomial.natDegree_monomial_le _).trans
      (by have hh := Finset.mem_range.mp hj; omega)
  have hex (j : Fin n) : ∃ x : ℝ, locGrid q (j.val+1) < x ∧
      x < locGrid q j.val ∧ p.eval x = 0 :=
    loc_interval_exists q hq0 hq1 n j.val j.isLt
  choose r hr using hex
  have hdisj {j l : Fin n} (hjl : j < l) {x y : ℝ}
      (hx : locGrid q (j.val+1) < x ∧ x < locGrid q j.val)
      (hy : locGrid q (l.val+1) < y ∧ y < locGrid q l.val) : y < x := by
    have hjl' : j.val < l.val := hjl
    have hh : locGrid q l.val ≤ locGrid q (j.val+1) :=
      hgrid.antitone (by omega)
    exact hy.2.trans (hh.trans_lt hx.1)
  have hI (j : Fin n) :
      locGrid q (j.val+1) < r j ∧ r j < locGrid q j.val :=
    ⟨(hr j).1, (hr j).2.1⟩
  have hinj : Function.Injective r := by
    intro j l he
    rcases lt_trichotomy j l with h | h | h
    · have hh := hdisj h (hI j) (hI l)
      rw [he] at hh
      exact (lt_irrefl _ hh).elim
    · exact h
    · have hh := hdisj h (hI l) (hI j)
      rw [he] at hh
      exact (lt_irrefl _ hh).elim
  let chosen : Finset ℝ := Finset.univ.image r
  let roots : Finset ℝ := p.roots.toFinset
  have hsub : chosen ⊆ roots := by
    intro x hx
    change x ∈ Finset.univ.image r at hx
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
    change r j ∈ p.roots.toFinset
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp0).2 (hr j).2.2)
  have hcard : chosen.card = n := by
    change (Finset.univ.image r).card = n
    rw [Finset.card_image_of_injective _ hinj]
    simp
  have hrcard : roots.card ≤ n := by
    calc
      _ ≤ p.roots.card := Multiset.toFinset_card_le _
      _ ≤ p.natDegree := Polynomial.card_roots' p
      _ ≤ _ := hdeg
  have hall : chosen = roots :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hcard]; exact hrcard)
  let k : Fin n := ⟨i-1, by omega⟩
  have hki : k.val+1 = i := by dsimp [k]; omega
  have hkl : locGrid q (k.val+1) = -(q^(2*i+1))⁻¹ := by
    rw [hki]
    rfl
  have hkr : locGrid q k.val = -(q^(2*i-1))⁻¹ := by
    change -(q^(2*(i-1)+1))⁻¹ = _
    rw [show 2*(i-1)+1 = 2*i-1 by omega]
  refine ⟨r k, ?_, ?_⟩
  · exact ⟨hkl ▸ (hr k).1, hkr ▸ (hr k).2.1,
      (hroot_iff (r k)).2 (hr k).2.2⟩
  · intro y hy
    have hyI : locGrid q (k.val+1) < y ∧ y < locGrid q k.val := by
      rw [hkl, hkr]
      exact ⟨hy.1, hy.2.1⟩
    have hyr : y ∈ roots := by
      change y ∈ p.roots.toFinset
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp0).2
        ((hroot_iff y).1 hy.2.2))
    rw [← hall] at hyr
    change y ∈ Finset.univ.image r at hyr
    obtain ⟨j, _, hje⟩ := Finset.mem_image.mp hyr
    have hjk : j = k := by
      rcases lt_trichotomy j k with h | h | h
      · have hh := hdisj h (hI j) hyI
        rw [hje] at hh
        exact (lt_irrefl _ hh).elim
      · exact h
      · have hh := hdisj h hyI (hI j)
        rw [hje] at hh
        exact (lt_irrefl _ hh).elim
    simpa only [hjk] using hje.symm
end RamanujanLostNotebook.PartI


