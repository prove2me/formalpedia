-- Prove2me | Definitions.hex_ba.hex_2f.Def_RNotes_P2M_PartI_theorem_13_9_1_complete
-- name    : RNotes_P2M_PartI_theorem_13_9_1_complete
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-14T03:36:55.467812+00:00
-- url     : https://prove2.me/theorems/ba2ff4f6-12ca-58e4-82a7-172b25038a27
-- title:
--   Lost Notebook formalization support module P2M.PartI.theorem_13_9_1_complete
-- statement:
--   Support module `RNotes.P2M.PartI.theorem_13_9_1_complete` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 16 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.theorem_13_9_1_complete of the rnote repository at d8d674d3.

import Definitions.hex_88.hex_a9.Def_RamanujanLostNotebook_PartI_ch13_ch13Gaussian
import Definitions.hex_2d.hex_2d.Def_RamanujanLostNotebook_PartI_ch13_ch13P
import Definitions.hex_cf.hex_9d.Def_RamanujanLostNotebook_PartI_ch13_ch13PHi
import Definitions.hex_bb.hex_c9.Def_RamanujanLostNotebook_PartI_ch13_ch13PLo
import Definitions.hex_c7.hex_e7.Def_RamanujanLostNotebook_PartI_ch13_ch13PRoot
import Definitions.hex_b8.hex_db.Def_RamanujanLostNotebook_PartI_ch13_ch13RootIn
import Definitions.hex_c6.hex_5f.Def_RamanujanLostNotebook_PartI_shared_qPochInf
import Definitions.hex_c2.hex_f0.Def_RNotes_P2M_PartI_theorem_13_8_2
import Definitions.hex_9c.hex_85.Def_RNotes_P2M_PartI_theorem_13_8_3
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.theorem_13_9_1_complete`

Title: No other polynomial zeros.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 13, Theorem 13.9.1, p. 302.
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI
open RNotes.PartI.Chapter02 (qPochR qPochR_multipliable qPochR_pos)

/-- `HasProd` for the complexified real q-product. -/
private theorem t1391_hasProd (a b : ℝ) (hb : |b| < 1) :
    HasProd (fun n : ℕ => 1 - (a : ℂ) * (b : ℂ) ^ n) (qPochR a b : ℂ) := by
  have h : HasProd (fun n : ℕ => 1 - a * b ^ n) (qPochR a b) :=
    (qPochR_multipliable a b hb).hasProd
  have hc := h.map Complex.ofRealHom Complex.continuous_ofReal
  first
  | simpa only [Function.comp_def, Complex.ofRealHom_eq_coe,
      Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_mul,
      Complex.ofReal_pow] using hc
  | simpa [Function.comp_def] using hc

private theorem t1391_cast (a b : ℝ) (hb : |b| < 1) :
    qPochInf (a : ℂ) (b : ℂ) = (qPochR a b : ℂ) :=
  (t1391_hasProd a b hb).tprod_eq

theorem t1391_cast_pow (q : ℝ) (m n : ℕ) (hn : |q ^ n| < 1) :
    qPochInf ((q : ℂ) ^ m) ((q : ℂ) ^ n) =
      (qPochR (q ^ m) (q ^ n) : ℂ) := by
  have hc := t1391_cast (q ^ m) (q ^ n) hn
  simp only [Complex.ofReal_pow] at hc
  exact hc

/-- The Gaussian polynomial is a nonnegative real. -/
private theorem t1391_gauss (q : ℝ) (hq : 0 ≤ q) (n j : ℕ) :
    ∃ r : ℝ, 0 ≤ r ∧ ch13Gaussian (q : ℂ) n j = (r : ℂ) := by
  induction n generalizing j with
  | zero =>
    cases j with
    | zero => exact ⟨1, by norm_num, by simp [ch13Gaussian]⟩
    | succ j => exact ⟨0, le_rfl, by simp [ch13Gaussian]⟩
  | succ n ih =>
    cases j with
    | zero => exact ⟨1, by norm_num, by simp [ch13Gaussian]⟩
    | succ j =>
      obtain ⟨u, hu, he⟩ := ih j
      obtain ⟨v, hv, hf⟩ := ih (j+1)
      refine ⟨u+q^(j+1)*v, add_nonneg hu (mul_nonneg (pow_nonneg hq _) hv), ?_⟩
      simp only [ch13Gaussian, he, hf, Complex.ofReal_add, Complex.ofReal_mul,
        Complex.ofReal_pow]

/-- For real `t`, `ch13P` is real. -/
theorem t1391_P_real (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) (t : ℝ) :
    ch13P (q : ℂ) n (t : ℂ) = ((ch13P (q : ℂ) n (t : ℂ)).re : ℂ) := by
  have hq2 : |q^2| < 1 := by
    rw [abs_pow, abs_of_pos hq0]
    exact pow_lt_one₀ hq0.le hq1 (by norm_num)
  have hg (j : ℕ) : ch13Gaussian ((q : ℂ)^2) n j =
      ((ch13Gaussian ((q : ℂ)^2) n j).re : ℂ) := by
    obtain ⟨r, hr, he⟩ := t1391_gauss (q^2) (sq_nonneg q) n j
    rw [Complex.ofReal_pow] at he
    rw [he, Complex.ofReal_re]
  have hsum : (∑ j ∈ Finset.range (n+1),
      ch13Gaussian ((q : ℂ)^2) n j * (q : ℂ)^(2*j) *
        ∏ h ∈ Finset.Ico j n, (1+(t : ℂ)*(q : ℂ)^(2*h+1))) =
      ((∑ j ∈ Finset.range (n+1),
        (ch13Gaussian ((q : ℂ)^2) n j).re * q^(2*j) *
          ∏ h ∈ Finset.Ico j n, (1+t*q^(2*h+1)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro j hj
    simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_prod,
      Complex.ofReal_add, Complex.ofReal_one]
    rw [← hg j]
  unfold ch13P
  rw [t1391_cast_pow q 2 2 hq2, hsum, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- The endpoint `PHi` in odd form. -/
theorem t1391_PHi_odd (q : ℝ) (j : ℕ) :
    ch13PHi q (2*j+1) = -(q^(2*(2*j)+1))⁻¹ := by
  rw [ch13PHi, if_pos (by omega)]
  rw [show 2 * (2 * j + 1) - 1 = 2 * (2 * j) + 1 by omega]

/-- The endpoint `PLo` in odd form. -/
theorem t1391_PLo_odd (q : ℝ) (j : ℕ) :
    ch13PLo q (2*j+1) = -(q^(4*j+2))⁻¹ := by
  rw [ch13PLo, if_pos (by omega)]
  rw [show 2 * (2 * j + 1) = 4 * j + 2 by omega]

/-- The endpoint `PHi` in even form. -/
theorem t1391_PHi_even (q : ℝ) (j : ℕ) :
    ch13PHi q (2*j+2) = -(q^(4*j+2))⁻¹ := by
  rw [ch13PHi, if_neg (by omega)]
  rw [show 2 * (2 * j + 2) - 2 = 4 * j + 2 by omega]

/-- The endpoint `PLo` in even form. -/
theorem t1391_PLo_even (q : ℝ) (j : ℕ) :
    ch13PLo q (2*j+2) = -(q^(2*(2*j+1)+1))⁻¹ := by
  rw [ch13PLo, if_neg (by omega)]
  rw [show 2 * (2 * j + 2) - 1 = 2 * (2 * j + 1) + 1 by omega]

/-- The grid `-(q^(2i))⁻¹` is strictly antitone. -/
private theorem t1391_grid_anti (q : ℝ) (hq : 0 < q) (hq1 : q < 1) :
    StrictAnti (fun i : ℕ => -(q^(2*i))⁻¹) := by
  intro a b hab
  have hpow : q ^ (2 * b) < q ^ (2 * a) :=
    pow_lt_pow_right_of_lt_one₀ hq hq1 (by omega)
  exact neg_lt_neg ((inv_lt_inv₀ (pow_pos hq _) (pow_pos hq _)).2 hpow)

/-- `PHi i ≤ -(q^(2(i-1)))⁻¹` for `i ≥ 1`. -/
theorem t1391_PHi_le_grid (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (i : ℕ) (hi : 1 ≤ i) :
    ch13PHi q i ≤ -(q^(2*(i-1)))⁻¹ := by
  rcases Nat.even_or_odd i with ⟨j, hj⟩ | ⟨j, hj⟩
  · rw [hj]
    have hj1 : 1 ≤ j := by omega
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hj1
    rw [hk]
    rw [show 1 + k + (1 + k) = 2*k+2 by omega]
    rw [t1391_PHi_even q k]
    rw [show 2 * (2*k+2 - 1) = 4*k+2 by omega]
  · rw [hj]
    rw [t1391_PHi_odd q j]
    rw [show 2 * (2*j+1 - 1) = 4*j by omega]
    have hpow : q^(2*(2*j)+1) ≤ q^(4*j) :=
      pow_le_pow_of_le_one hq0.le hq1.le (by nlinarith)
    exact neg_le_neg ((inv_le_inv₀ (pow_pos hq0 _) (pow_pos hq0 _)).2 hpow)

/-- `-(q^(2i))⁻¹ ≤ PLo i` for `i ≥ 1`. -/
theorem t1391_grid_le_PLo (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (i : ℕ) (hi : 1 ≤ i) :
    -(q^(2*i))⁻¹ ≤ ch13PLo q i := by
  rcases Nat.even_or_odd i with ⟨j, hj⟩ | ⟨j, hj⟩
  · rw [hj]
    have hj1 : 1 ≤ j := by omega
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hj1
    rw [hk]
    rw [show 1 + k + (1 + k) = 2*k+2 by omega]
    rw [t1391_PLo_even q k]
    rw [show 2 * (2*k+2) = 4*k+4 by omega]
    rw [show 2 * (2*k+1) + 1 = 4*k+3 by omega]
    have hpow : q^(4*k+4) ≤ q^(4*k+3) :=
      pow_le_pow_of_le_one hq0.le hq1.le (by nlinarith)
    exact neg_le_neg ((inv_le_inv₀ (pow_pos hq0 _) (pow_pos hq0 _)).2 hpow)
  · rw [hj]
    rw [t1391_PLo_odd q j]
    rw [show 2 * (2*j+1) = 4*j+2 by omega]

/-- `ch13P` as a function of the real variable is continuous. -/
theorem t1391_cont (q : ℝ) (n : ℕ) :
    Continuous fun x : ℝ => (ch13P (q : ℂ) n (x : ℂ)).re := by
  have hcont : Continuous fun x : ℝ => ch13P (q : ℂ) n (x : ℂ) := by
    unfold ch13P
    apply Continuous.mul continuous_const
    apply continuous_finset_sum
    intro j hj
    apply Continuous.mul continuous_const
    apply continuous_finset_prod
    intro h hh
    exact continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  exact Complex.continuous_re.comp hcont

/-- Existence of a zero in each interval. -/
private theorem t1391_exists (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1/4)
    (n i : ℕ) (hi : 0 < i) (hin : i ≤ n) :
    ∃ x : ℝ, ch13PLo q i < x ∧ x < ch13PHi q i ∧
      ch13P (q : ℂ) n (x : ℂ) = 0 := by
  have hq1' : q < 1 := by linarith
  let f : ℝ → ℝ := fun x => (ch13P (q : ℂ) n (x : ℂ)).re
  have hc : Continuous f := t1391_cont q n
  have hlo_hi : ch13PLo q i < ch13PHi q i := by
    rcases Nat.even_or_odd i with ⟨j, hj⟩ | ⟨j, hj⟩
    · rw [hj]
      have hj1 : 1 ≤ j := by omega
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hj1
      rw [hk]
      rw [show 1 + k + (1 + k) = 2*k+2 by omega]
      rw [t1391_PLo_even q k, t1391_PHi_even q k]
      rw [show 2*(2*k+1)+1 = 4*k+3 by omega]
      have hpow : q ^ (4 * k + 3) < q ^ (4 * k + 2) :=
        pow_lt_pow_right_of_lt_one₀ hq0 hq1' (by omega)
      exact neg_lt_neg ((inv_lt_inv₀ (pow_pos hq0 _) (pow_pos hq0 _)).2 hpow)
    · rw [hj]
      rw [t1391_PLo_odd q j, t1391_PHi_odd q j]
      rw [show 2*(2*j)+1 = 4*j+1 by omega]
      have hpow : q ^ (4 * j + 2) < q ^ (4 * j + 1) :=
        pow_lt_pow_right_of_lt_one₀ hq0 hq1' (by omega)
      exact neg_lt_neg ((inv_lt_inv₀ (pow_pos hq0 _) (pow_pos hq0 _)).2 hpow)
  rcases Nat.even_or_odd i with ⟨j, hj⟩ | ⟨j, hj⟩
  · -- i = 2j, even
    rw [hj]
    rw [hj] at hlo_hi
    have hj1 : 1 ≤ j := by omega
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hj1
    rw [hk]
    rw [hk] at hlo_hi
    rw [show 1 + k + (1 + k) = 2*k+2 by omega]
    rw [show 1 + k + (1 + k) = 2*k+2 by omega] at hlo_hi
    -- i = 2*(k+1) = 2k+2
    have hP : f (ch13PHi q (2*k+2)) < 0 := by
      dsimp [f]
      rw [t1391_PHi_even q k]
      exact ch13P_even_grid_neg q hq0 hq1 k n (by omega)
    have hL : 0 < f (ch13PLo q (2*k+2)) := by
      dsimp [f]
      rw [t1391_PLo_even q k]
      exact theorem_13_8_2 q hq0 hq1' (2*k+1) n (by omega)
    have hm : (0 : ℝ) ∈ Set.Ioo (f (ch13PHi q (2*k+2))) (f (ch13PLo q (2*k+2))) :=
      ⟨hP, hL⟩
    have hcontOn : ContinuousOn f (Set.Icc (ch13PLo q (2*k+2)) (ch13PHi q (2*k+2))) :=
      hc.continuousOn.mono (Set.subset_univ _)
    obtain ⟨x, hx, hfx⟩ := intermediate_value_Ioo' hlo_hi.le hcontOn hm
    refine ⟨x, hx.1, hx.2, ?_⟩
    have hz : f x = 0 := hfx
    dsimp [f] at hz
    have hzC : ch13P (q : ℂ) n (x : ℂ) = 0 := by
      rw [t1391_P_real q hq0 hq1' n x, Complex.ofReal_eq_zero]
      exact hz
    exact hzC
  · -- i = 2j+1, odd
    rw [hj]
    rw [hj] at hlo_hi
    have hP : 0 < f (ch13PHi q (2*j+1)) := by
      dsimp [f]
      rw [t1391_PHi_odd q j]
      exact theorem_13_8_2 q hq0 hq1' (2*j) n (by omega)
    have hL : f (ch13PLo q (2*j+1)) < 0 := by
      dsimp [f]
      rw [t1391_PLo_odd q j]
      exact ch13P_even_grid_neg q hq0 hq1 j n (by omega)
    have hm : (0 : ℝ) ∈ Set.Ioo (f (ch13PLo q (2*j+1))) (f (ch13PHi q (2*j+1))) :=
      ⟨hL, hP⟩
    have hcontOn : ContinuousOn f (Set.Icc (ch13PLo q (2*j+1)) (ch13PHi q (2*j+1))) :=
      hc.continuousOn.mono (Set.subset_univ _)
    obtain ⟨x, hx, hfx⟩ := intermediate_value_Ioo hlo_hi.le hcontOn hm
    refine ⟨x, hx.1, hx.2, ?_⟩
    have hz : f x = 0 := hfx
    dsimp [f] at hz
    have hzC : ch13P (q : ℂ) n (x : ℂ) = 0 := by
      rw [t1391_P_real q hq0 hq1' n x, Complex.ofReal_eq_zero]
      exact hz
    exact hzC

/-- The selected root lies in the interval and is a zero. -/
theorem t1391_selected (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1/4)
    (n i : ℕ) (hi : 0 < i) (hin : i ≤ n) :
    ch13PLo q i < ch13PRoot q n i ∧
      ch13PRoot q n i < ch13PHi q i ∧
      ch13P (q : ℂ) n (ch13PRoot q n i : ℂ) = 0 := by
  classical
  have he := t1391_exists q hq0 hq1 n i hi hin
  have hr : ch13PRoot q n i =
      ch13RootIn (ch13P (q : ℂ) n) (ch13PLo q i) (ch13PHi q i) := rfl
  rw [hr, ch13RootIn, dif_pos he]
  exact Classical.choose_spec he

theorem theorem_13_9_1_complete (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1 / 4) (n : ℕ) (z : ℂ) :
    ch13P (q : ℂ) n z = 0 ↔ ∃ i : ℕ, 0 < i ∧ i ≤ n ∧ z = (ch13PRoot q n i : ℂ) := by
  classical
  have hq1' : q < 1 := by linarith
  have hq2 : |q^2| < 1 := by
    rw [abs_pow, abs_of_pos hq0]
    exact pow_lt_one₀ hq0.le hq1' (by norm_num)
  let P : Polynomial ℂ :=
    Polynomial.C (qPochInf ((q:ℂ)^2) ((q:ℂ)^2)) *
      ∑ j ∈ Finset.range (n + 1),
        Polynomial.C (ch13Gaussian ((q:ℂ)^2) n j * (q:ℂ)^(2*j)) *
          ∏ h ∈ Finset.Ico j n, (1 + Polynomial.X * Polynomial.C ((q:ℂ)^(2*h+1)))
  have heval (z : ℂ) : P.eval z = ch13P (q : ℂ) n z := by
    simp only [P, Polynomial.eval_mul, Polynomial.eval_finsetSum, Polynomial.eval_C,
      Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one,
      ch13P]
  have hp : P ≠ 0 := by
    intro hp0
    rcases Nat.eq_zero_or_pos n with hn0 | hnpos
    · subst hn0
      have hz : ch13P (q : ℂ) 0 (0 : ℂ) = 0 := by
        rw [← heval, hp0]
        simp
      have hne : qPochInf ((q:ℂ)^2) ((q:ℂ)^2) ≠ 0 := by
        rw [t1391_cast_pow q 2 2 hq2]
        exact Complex.ofReal_ne_zero.mpr
          (ne_of_gt (qPochR_pos (q^2) (q^2) hq2 hq2))
      have hz' : qPochInf ((q:ℂ)^2) ((q:ℂ)^2) = 0 := by
        simpa [ch13P, ch13Gaussian] using hz
      exact hne hz'
    · have hz : ch13P (q : ℂ) n ((-(q^1)⁻¹ : ℝ) : ℂ) = 0 := by
        rw [← heval, hp0]
        simp
      have hpos := theorem_13_8_2 q hq0 hq1' 0 n hnpos
      rw [hz] at hpos
      norm_num at hpos
  have hdeg : P.natDegree ≤ n := by
    dsimp [P]
    refine le_trans Polynomial.natDegree_mul_le ?_
    have hC : (Polynomial.C (qPochInf ((q:ℂ)^2) ((q:ℂ)^2))).natDegree = 0 :=
      Polynomial.natDegree_C _
    rw [hC, zero_add]
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro j hj
    refine le_trans Polynomial.natDegree_mul_le ?_
    have hC2 : (Polynomial.C (ch13Gaussian ((q:ℂ)^2) n j * (q:ℂ)^(2*j))).natDegree = 0 :=
      Polynomial.natDegree_C _
    rw [hC2, zero_add]
    refine le_trans (Polynomial.natDegree_prod_le _ _) ?_
    have hlin : ∀ h ∈ Finset.Ico j n,
        (1 + Polynomial.X * Polynomial.C ((q:ℂ)^(2*h+1))).natDegree ≤ 1 := by
      intro h hh
      have hX : (Polynomial.X * Polynomial.C ((q:ℂ)^(2*h+1))).natDegree ≤ 1 := by
        refine (Polynomial.natDegree_mul_le).trans ?_
        rw [Polynomial.natDegree_X, Polynomial.natDegree_C]
      have h1 : (1 : Polynomial ℂ).natDegree ≤ 1 := by simp
      exact (Polynomial.natDegree_add_le _ _).trans (max_le h1 hX)
    calc
      ∑ h ∈ Finset.Ico j n, (1 + Polynomial.X * Polynomial.C ((q:ℂ)^(2*h+1))).natDegree
          ≤ ∑ h ∈ Finset.Ico j n, 1 := by
        apply Finset.sum_le_sum
        intro h hh
        exact hlin h hh
      _ = (Finset.Ico j n).card := by simp
      _ = n - j := Nat.card_Ico j n
      _ ≤ n := Nat.sub_le _ _
  let r : ℕ → ℂ := fun j => (ch13PRoot q n (j + 1) : ℂ)
  let S : Finset ℂ := (Finset.range n).image r
  have horder (a b : ℕ) (ha : a < n) (hb : b < n) (hab : a < b) :
      ch13PRoot q n (b + 1) < ch13PRoot q n (a + 1) := by
    have ha' := t1391_selected q hq0 hq1 n (a + 1) (by omega) (by omega)
    have hb' := t1391_selected q hq0 hq1 n (b + 1) (by omega) (by omega)
    have hm : -(q^(2*b))⁻¹ ≤ -(q^(2*(a+1)))⁻¹ := by
      have hpow : q^(2*b) ≤ q^(2*(a+1)) :=
        pow_le_pow_of_le_one hq0.le hq1'.le (by omega)
      exact neg_le_neg ((inv_le_inv₀ (pow_pos hq0 _) (pow_pos hq0 _)).2 hpow)
    have h1 : ch13PRoot q n (b + 1) < -(q^(2*b))⁻¹ := by
      have h := t1391_PHi_le_grid q hq0 hq1' (b+1) (by omega)
      rw [show 2 * (b + 1 - 1) = 2*b by omega] at h
      exact lt_of_lt_of_le hb'.2.1 h
    have h2 : -(q^(2*(a+1)))⁻¹ < ch13PRoot q n (a + 1) :=
      (t1391_grid_le_PLo q hq0 hq1' (a+1) (by omega)).trans_lt ha'.1
    exact h1.trans (hm.trans_lt h2)
  have hinj : Set.InjOn r (↑(Finset.range n) : Set ℕ) := by
    intro a ha b hb hab
    have ha' : a < n := Finset.mem_range.mp ha
    have hb' : b < n := Finset.mem_range.mp hb
    have he : ch13PRoot q n (a + 1) = ch13PRoot q n (b + 1) :=
      Complex.ofReal_injective hab
    rcases lt_trichotomy a b with h | h | h
    · exact False.elim ((ne_of_lt (horder a b ha' hb' h)) he.symm)
    · exact h
    · exact False.elim ((ne_of_lt (horder b a hb' ha' h)) he)
  have hcard : S.card = n := by
    change ((Finset.range n).image r).card = n
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have hS : ∀ z ∈ S, P.eval z = 0 := by
    intro z hz
    change z ∈ (Finset.range n).image r at hz
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz
    rw [heval]
    exact (t1391_selected q hq0 hq1 n (j+1) (by omega) (by
      have := Finset.mem_range.mp hj
      omega)).2.2
  have hroots : P.roots = S.val :=
    Polynomial.roots_eq_of_natDegree_le_card_of_ne_zero hS (by rw [hcard]; exact hdeg) hp
  constructor
  · intro hz
    have hz' : z ∈ P.roots := (Polynomial.mem_roots hp).2 (by
      change P.eval z = 0
      rwa [heval])
    rw [hroots] at hz'
    have hzS : z ∈ S := by simpa using hz'
    change z ∈ (Finset.range n).image r at hzS
    obtain ⟨j, hj, hjz⟩ := Finset.mem_image.mp hzS
    have hj' := Finset.mem_range.mp hj
    exact ⟨j + 1, by omega, by omega, hjz.symm⟩
  · rintro ⟨i, hi, hin, rfl⟩
    exact (t1391_selected q hq0 hq1 n i hi hin).2.2

end RamanujanLostNotebook.PartI


