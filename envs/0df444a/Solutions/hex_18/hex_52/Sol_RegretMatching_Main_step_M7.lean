-- Prove2me | solution 1 for RegretMatching.Main.step_M7
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:24:09.39965+00:00
-- url     : https://prove2.me/submissions/93fc9072-3fd2-4f87-8357-c3972163a7ae

import Mathlib
import Definitions.hex_59.hex_e8.Def_RegretMatching_Main_Setting
import Theorems.hex_23.hex_7d.Thm_RegretMatching_Main_piMat_stochastic_diag_pos
import Theorems.hex_f4.hex_f3.Thm_RegretMatching_Main_step_M6
import Theorems.hex_fb.hex_f4.Thm_RegretMatching_Main_lemma_M7

open RegretMatching.Main Finset

private lemma transport_bound (β C : ℝ)
    (H : ∀ (m : ℕ) (P : Matrix (Fin m) (Fin m) ℝ),
      (∀ j k, 0 ≤ P j k) → (∀ j, ∑ k, P j k = 1) → (∀ j, β ≤ P j j) →
      ∀ w : ℕ, 1 ≤ w → ∀ j k, |(P ^ (w + 1) - P ^ w) j k| ≤ C / Real.sqrt w)
    {A : Type} [Fintype A] [DecidableEq A] (P : Matrix A A ℝ)
    (hn : ∀ j k, 0 ≤ P j k) (hr : ∀ j, ∑ k, P j k = 1) (hd : ∀ j, β ≤ P j j)
    (w : ℕ) (hw : 1 ≤ w) (j k : A) : |(P ^ (w + 1) - P ^ w) j k| ≤ C / Real.sqrt w := by
  classical
  let e := Fintype.equivFin A
  let Q : Matrix (Fin (Fintype.card A)) (Fin (Fintype.card A)) ℝ :=
    fun a b => P (e.symm a) (e.symm b)
  have row (a) : ∑ b, Q a b = 1 := (e.symm.sum_comp (P (e.symm a))).trans (hr _)
  have powers (n : ℕ) (a b) : (Q ^ n) a b = (P ^ n) (e.symm a) (e.symm b) := by
    induction n generalizing a b with
    | zero => simp [Matrix.one_apply]
    | succ n ih =>
      rw [pow_succ Q, pow_succ P, Matrix.mul_apply, Matrix.mul_apply]
      simp only [ih]
      exact e.symm.sum_comp (fun x => (P ^ n) (e.symm a) x * P x (e.symm b))
  have h := H _ Q (fun a b => hn _ _) row (fun a => hd _) w hw (e j) (e k)
  simpa only [Matrix.sub_apply, powers, Equiv.symm_apply_apply] using h

private lemma stochastic_power {A : Type} [Fintype A] [DecidableEq A]
    (P : Matrix A A ℝ) (hn : ∀ a b, 0 ≤ P a b) (hr : ∀ a, ∑ b, P a b = 1)
    (w : ℕ) : (∀ a b, 0 ≤ (P ^ w) a b) ∧ (∀ a, ∑ b, (P ^ w) a b = 1) := by
  classical
  induction w with
  | zero =>
    constructor
    · intro a b
      by_cases h : a = b <;> simp [Matrix.one_apply, h]
    · intro a
      simp [Matrix.one_apply]
  | succ n ih =>
    simp only [pow_succ, Matrix.mul_apply]
    constructor
    · intro a b
      exact sum_nonneg (fun x _ => mul_nonneg (ih.1 a x) (hn x b))
    · intro a
      rw [Finset.sum_comm]
      simpa only [← Finset.mul_sum, hr, mul_one] using ih.2 a

theorem solution
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {S : ι → Type} [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] [∀ i, Nonempty (S i)]
    (u : ι → (∀ i, S i) → ℝ) (M : ι → ℝ) (hM : ∀ i s, |u i s| ≤ M i)
    (μ : ℝ) (hμ : ∀ i, 2 * M i * ((Fintype.card (S i) : ℝ) - 1) < μ)
    (i : ι) :
    ∃ C : ℝ, ∀ (t w : ℕ) (ht : 1 ≤ t), 1 ≤ w → ∀ (h : Fin t → (∀ i, S i)) (j : S i)
        (s : ∀ i, S i),
      |alphaHat u μ h (h ⟨t - 1, by omega⟩) i w j s| ≤ C / Real.sqrt w := by
  classical
  let B := 2 * M i * ((Fintype.card (S i) : ℝ) - 1)
  have hm : 0 ≤ M i := (abs_nonneg _).trans (hM i (fun l => Classical.choice (inferInstance : Nonempty (S l))))
  have hc : (1 : ℝ) ≤ Fintype.card (S i) := by
    exact_mod_cast (show 1 ≤ Fintype.card (S i) from Fintype.card_pos)
  have hB : 0 ≤ B := mul_nonneg (mul_nonneg (by norm_num) hm) (sub_nonneg.mpr hc)
  have hlt : B < μ := hμ i
  have hμpos := lt_of_le_of_lt hB hlt
  let β := 1 - B / μ
  have hb : 0 < β := sub_pos.mpr ((div_lt_one hμpos).mpr hlt)
  obtain ⟨C, hC⟩ := lemma_M7 β hb
  refine ⟨C, ?_⟩
  intro t w ht hw h j s
  let x := h ⟨t-1, by omega⟩
  have rows := fun l => piMat_stochastic_diag_pos u M hM μ hμ l ht h
  have diff := transport_bound β C hC (PiMat u μ h i)
    (fun a b => ((rows i).1 a).1 b) (fun a => ((rows i).1 a).2)
    (fun a => ((rows i).2 a).1) w hw (x i) j
  let P := PhatProd u μ h
  have pn (a b : ∀ l, S l) : 0 ≤ P a b :=
    Finset.prod_nonneg (fun l _ => ((rows l).1 (a l)).1 (b l))
  have pr (a : ∀ l, S l) : ∑ b, P a b = 1 := by
    let f := fun (l : ι) (z : S l) => PiMat u μ h l (a l) z
    have rect : (∏ l, ∑ z, f l z) = ∑ b : (∀ l, S l), ∏ l, f l (b l) := by
      first | exact Fintype.prod_sum _ | exact Finset.prod_univ_sum _ | exact Finset.prod_univ_sum _ _ | exact?
    change (∑ b : (∀ l, S l), ∏ l, f l (b l)) = 1
    rw [← rect]
    simp only [show ∀ l, ∑ z, f l z = 1 from fun l => ((rows l).1 (a l)).2, Finset.prod_const_one]
  obtain ⟨pow_nn, pow_row⟩ := stochastic_power P pn pr w
  let p := fun y => (P ^ w) x y
  let g := fun k : S i => Function.update s i k
  have inj : Function.Injective g := by
    intro a b hab
    simpa [g] using congrArg (fun y : (∀ l, S l) => y i) hab
  have mass_nn : 0 ≤ ∑ k, p (g k) := sum_nonneg (fun k _ => pow_nn x _)
  have mass_le : ∑ k, p (g k) ≤ 1 := calc
    _ = ∑ y ∈ univ.image g, p y := (Finset.sum_image (fun a _ b _ hab => inj hab)).symm
    _ ≤ ∑ y, p y := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun y _ _ => pow_nn x y)
    _ = 1 := pow_row x
  rw [step_M6 u M hM μ hμ i t w ht hw h j s, abs_mul]
  change |∑ k, p (g k)| * _ ≤ _
  rw [abs_of_nonneg mass_nn]
  exact (mul_le_of_le_one_left (abs_nonneg _) mass_le).trans diff
