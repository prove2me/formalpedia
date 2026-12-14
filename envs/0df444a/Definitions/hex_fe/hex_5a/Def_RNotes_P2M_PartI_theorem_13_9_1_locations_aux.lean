-- Prove2me | Definitions.hex_fe.hex_5a.Def_RNotes_P2M_PartI_theorem_13_9_1_locations_aux
-- name    : RNotes_P2M_PartI_theorem_13_9_1_locations_aux
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-14T03:38:07.429776+00:00
-- url     : https://prove2.me/theorems/fe5a0063-3787-5ec1-a69a-d909194f6693
-- title:
--   Lost Notebook formalization support module P2M.PartI.theorem_13_9_1_locations_aux
-- statement:
--   Support module `RNotes.P2M.PartI.theorem_13_9_1_locations_aux` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 7 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.P2M.PartI.theorem_13_9_1_locations_aux of the rnote repository at d8d674d3.

import Definitions.hex_ba.hex_2f.Def_RNotes_P2M_PartI_theorem_13_9_1_complete
import Definitions.hex_9c.hex_85.Def_RNotes_P2M_PartI_theorem_13_8_3
import Mathlib

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
Helper file for `RamanujanLostNotebook.PartI.theorem_13_9_1_locations`:
the polynomial whose evaluations are `ch13P`, its nonzero-ness, degree bound,
roots (the `n` selected roots), and simple roots (nonzero derivative).
-/
namespace RamanujanLostNotebook.PartI
open RNotes.PartI.Chapter02 (qPochR qPochR_multipliable qPochR_pos)

/-- The polynomial whose evaluations are `ch13P (q : ℂ) n`. -/
noncomputable def t1391_loc_poly (q : ℝ) (n : ℕ) : Polynomial ℂ :=
  Polynomial.C (qPochInf ((q:ℂ)^2) ((q:ℂ)^2)) *
    ∑ j ∈ Finset.range (n + 1),
      Polynomial.C (ch13Gaussian ((q:ℂ)^2) n j * (q:ℂ)^(2*j)) *
        ∏ h ∈ Finset.Ico j n, (1 + Polynomial.X * Polynomial.C ((q:ℂ)^(2*h+1)))

lemma t1391_loc_eval (q : ℝ) (n : ℕ) (z : ℂ) :
    (t1391_loc_poly q n).eval z = ch13P (q : ℂ) n z := by
  simp only [t1391_loc_poly, Polynomial.eval_mul, Polynomial.eval_finsetSum,
    Polynomial.eval_C, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X,
    Polynomial.eval_one, ch13P]

private lemma t1391_loc_ne (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1/4) (n : ℕ) :
    t1391_loc_poly q n ≠ 0 := by
  have hq1' : q < 1 := by linarith
  have hq2 : |q^2| < 1 := by
    rw [abs_pow, abs_of_pos hq0]
    exact pow_lt_one₀ hq0.le hq1' (by norm_num)
  intro hp0
  rcases Nat.eq_zero_or_pos n with hn0 | hnpos
  · subst hn0
    have hz : ch13P (q : ℂ) 0 (0 : ℂ) = 0 := by
      rw [← t1391_loc_eval, hp0]
      simp
    have hne : qPochInf ((q:ℂ)^2) ((q:ℂ)^2) ≠ 0 := by
      rw [t1391_cast_pow q 2 2 hq2]
      exact Complex.ofReal_ne_zero.mpr
        (ne_of_gt (qPochR_pos (q^2) (q^2) hq2 hq2))
    have hz' : qPochInf ((q:ℂ)^2) ((q:ℂ)^2) = 0 := by
      simpa [ch13P, ch13Gaussian] using hz
    exact hne hz'
  · have hz : ch13P (q : ℂ) n ((-(q^1)⁻¹ : ℝ) : ℂ) = 0 := by
      rw [← t1391_loc_eval, hp0]
      simp
    have hpos := theorem_13_8_2 q hq0 hq1' 0 n hnpos
    rw [hz] at hpos
    norm_num at hpos

private lemma t1391_loc_degree (q : ℝ) (n : ℕ) :
    (t1391_loc_poly q n).natDegree ≤ n := by
  dsimp [t1391_loc_poly]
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

/-- For `a < b` in `[1, n]`, the `b`-th upper endpoint is at most the `a`-th lower one. -/
lemma t1391_loc_disj (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1/4)
    (n a b : ℕ) (ha : 0 < a) (hab : a < b) (hb : b ≤ n) :
    ch13PHi q b ≤ ch13PLo q a := by
  have hq1' : q < 1 := by linarith
  have h1 := t1391_PHi_le_grid q hq0 hq1' b (by omega)
  have h2 : -(q^(2*(b-1)))⁻¹ ≤ -(q^(2*a))⁻¹ := by
    apply neg_le_neg
    exact (inv_le_inv₀ (pow_pos hq0 _) (pow_pos hq0 _)).2
      (pow_le_pow_of_le_one hq0.le hq1'.le (by omega))
  have h3 := t1391_grid_le_PLo q hq0 hq1' a ha
  exact h1.trans (h2.trans h3)

private lemma t1391_loc_roots (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1/4) (n : ℕ) :
    ∃ S : Finset ℂ, S.card = n ∧ (t1391_loc_poly q n).roots = S.val := by
  have hq1' : q < 1 := by linarith
  have hdeg := t1391_loc_degree q n
  have hp := t1391_loc_ne q hq0 hq1 n
  let r : ℕ → ℂ := fun j => (ch13PRoot q n (j + 1) : ℂ)
  let S : Finset ℂ := (Finset.range n).image r
  have horder (a b : ℕ) (ha : a < n) (hb : b < n) (hab : a < b) :
      ch13PRoot q n (b + 1) < ch13PRoot q n (a + 1) := by
    have ha' := t1391_selected q hq0 hq1 n (a + 1) (by omega) (by omega)
    have hb' := t1391_selected q hq0 hq1 n (b + 1) (by omega) (by omega)
    have hd := t1391_loc_disj q hq0 hq1 n (a + 1) (b + 1) (by omega) (by omega) (by omega)
    exact hb'.2.1.trans (hd.trans_lt ha'.1)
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
  have hS : ∀ z ∈ S, (t1391_loc_poly q n).eval z = 0 := by
    intro z hz
    change z ∈ (Finset.range n).image r at hz
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz
    rw [t1391_loc_eval]
    exact (t1391_selected q hq0 hq1 n (j+1) (by omega) (by
      have := Finset.mem_range.mp hj
      omega)).2.2
  refine ⟨S, hcard, ?_⟩
  exact Polynomial.roots_eq_of_natDegree_le_card_of_ne_zero hS (by rw [hcard]; exact hdeg) hp

/-- The derivative of the polynomial at a selected root is nonzero. -/
lemma t1391_loc_deriv_ne (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1/4)
    (n i : ℕ) (hi : 0 < i) (hin : i ≤ n) :
    (t1391_loc_poly q n).derivative.eval (ch13PRoot q n i : ℂ) ≠ 0 := by
  obtain ⟨S, hScard, hroots⟩ := t1391_loc_roots q hq0 hq1 n
  have hp := t1391_loc_ne q hq0 hq1 n
  have hnodup : (t1391_loc_poly q n).roots.Nodup := by
    rw [hroots]
    exact S.nodup
  have hcount : (t1391_loc_poly q n).roots.count (ch13PRoot q n i : ℂ) ≤ 1 :=
    Multiset.nodup_iff_count_le_one.mp hnodup _
  have hmult : (t1391_loc_poly q n).rootMultiplicity (ch13PRoot q n i : ℂ) ≤ 1 := by
    rwa [Polynomial.count_roots] at hcount
  have hisroot : (t1391_loc_poly q n).IsRoot (ch13PRoot q n i : ℂ) := by
    rw [Polynomial.IsRoot, t1391_loc_eval]
    exact (t1391_selected q hq0 hq1 n i hi hin).2.2
  intro hder
  have h1 : 1 < (t1391_loc_poly q n).rootMultiplicity (ch13PRoot q n i : ℂ) := by
    rw [Polynomial.one_lt_rootMultiplicity_iff_isRoot hp]
    exact ⟨hisroot, hder⟩
  exact (not_lt_of_ge hmult) h1

end RamanujanLostNotebook.PartI


