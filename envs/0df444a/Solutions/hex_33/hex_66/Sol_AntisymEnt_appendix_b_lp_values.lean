-- Prove2me | solution 1 for AntisymEnt.appendix_b_lp_values
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T03:58:54.644763+00:00
-- url     : https://prove2.me/submissions/a59c21c9-be6b-4072-a869-0aea5d419021

import Mathlib
import Definitions.hex_ab.hex_b7.Def_AntisymEnt_Basic
import Definitions.hex_4e.hex_09.Def_AntisymEnt_Measures
import Definitions.hex_45.hex_84.Def_AntisymEnt_Relaxation

open Matrix
open scoped ENNReal ComplexOrder
open AntisymEnt

lemma sum_lab2 (f : Lab2 → ℝ) : ∑ l, f l = f .a1111 + f .a22 := by
  change ∑ l ∈ ({Lab2.a1111, Lab2.a22} : Finset Lab2), f l = _
  simp

lemma sum_row2 (f : Row2 → ℝ) : ∑ l, f l = f .q + f .pp := by
  change ∑ l ∈ ({Row2.q, Row2.pp} : Finset Row2), f l = _
  simp

lemma prod_two {L : Type} [DecidableEq L] {n : ℕ} (a : L) (_hL : ∀ l : L, l ≠ a → True)
    (u : L → ℝ) (x y : ℝ) (hu : ∀ l, u l = if l = a then x else y) (w : Fin n → L) :
    ∏ i, u (w i) = x ^ (Finset.univ.filter (fun i => w i = a)).card *
      y ^ (n - (Finset.univ.filter (fun i => w i = a)).card) := by
  have h1 : ∏ i, u (w i) = ∏ i, (if w i = a then x else y) :=
    Finset.prod_congr rfl (fun i _ => hu _)
  rw [h1, Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  congr 2
  have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (fun i => w i = a)
  simp only [Finset.card_univ, Fintype.card_fin] at this
  omega

lemma count_le {n : ℕ} (y : Fin n → Lab2) : count1111 y ≤ n := by
  unfold count1111
  simpa using Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i => y i = Lab2.a1111)

lemma prod_lab {n : ℕ} (u : Lab2 → ℝ) (y : Fin n → Lab2) :
    ∏ i, u (y i) = u .a1111 ^ count1111 y * u .a22 ^ (n - count1111 y) := by
  refine prod_two Lab2.a1111 (fun _ _ => trivial) u _ _ ?_ y
  intro l; cases l <;> simp

def countQ {n : ℕ} (w : Fin n → Row2) : ℕ := (Finset.univ.filter (fun i => w i = Row2.q)).card

lemma countQ_le {n : ℕ} (w : Fin n → Row2) : countQ w ≤ n := by
  unfold countQ
  simpa using Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i => w i = Row2.q)

lemma prod_row {n : ℕ} (u : Row2 → ℝ) (w : Fin n → Row2) :
    ∏ i, u (w i) = u .q ^ countQ w * u .pp ^ (n - countQ w) := by
  refine prod_two Row2.q (fun _ _ => trivial) u _ _ ?_ w
  intro l; cases l <;> simp

/-- product-form weight -/
noncomputable def pf (n : ℕ) (c : ℕ → ℝ) (y : Fin n → Lab2) : ℝ :=
  ∑ m ∈ Finset.range (n + 1), c m * ∏ i, (if y i = Lab2.a1111 then (m : ℝ) else 1)

lemma pf_eq (n : ℕ) (c : ℕ → ℝ) (y : Fin n → Lab2) :
    pf n c y = ∑ m ∈ Finset.range (n + 1), c m * (m : ℝ) ^ count1111 y := by
  unfold pf
  refine Finset.sum_congr rfl (fun m _ => ?_)
  rw [prod_lab (fun l => if l = Lab2.a1111 then (m : ℝ) else 1) y]
  simp

lemma sum_prod_lab {n : ℕ} (f : Fin n → Lab2 → ℝ) :
    ∑ y : Fin n → Lab2, ∏ i, f i (y i) = ∏ i, (f i .a1111 + f i .a22) := by
  have := (Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset Lab2)) f)
  rw [Fintype.piFinset_univ] at this
  rw [← this]
  exact Finset.prod_congr rfl (fun i _ => sum_lab2 _)

lemma sum_prod_row {n : ℕ} (f : Fin n → Row2 → ℝ) :
    ∑ y : Fin n → Row2, ∏ i, f i (y i) = ∏ i, (f i .q + f i .pp) := by
  have := (Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset Row2)) f)
  rw [Fintype.piFinset_univ] at this
  rw [← this]
  exact Finset.prod_congr rfl (fun i _ => sum_row2 _)

theorem primal (n : ℕ) (c : ℕ → ℝ) (v : ℝ)
    (hnn : ∀ k ≤ n, 0 ≤ ∑ m ∈ Finset.range (n + 1), c m * (m : ℝ) ^ k)
    (hsum : ∑ m ∈ Finset.range (n + 1), c m * ((m : ℝ) + 1) ^ n ≤ 1)
    (hcons : ∀ j ≤ n, 0 ≤ ∑ m ∈ Finset.range (n + 1),
      c m * ((1 - 2 * (m : ℝ)) ^ j * ((m : ℝ) + 1) ^ (n - j)))
    (hobj : ∑ m ∈ Finset.range (n + 1), c m * (1 / 2 - (m : ℝ)) ^ n = v) :
    ZetaNFeasible n (pf n c) ∧ lpObj tVec2 n (pf n c) = v := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro y; rw [pf_eq]; exact hnn _ (count_le y)
  · have : ∑ y, pf n c y = ∑ m ∈ Finset.range (n + 1), c m * ((m : ℝ) + 1) ^ n := by
      unfold pf
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun m _ => ?_)
      rw [← Finset.mul_sum, sum_prod_lab (fun _ l => if l = Lab2.a1111 then (m : ℝ) else 1)]
      simp
    rw [this]; exact hsum
  · intro w
    have : lpCons Tmat2 n (pf n c) w = ∑ m ∈ Finset.range (n + 1),
        c m * ((1 - 2 * (m : ℝ)) ^ countQ w * ((m : ℝ) + 1) ^ (n - countQ w)) := by
      unfold lpCons pf
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun m _ => ?_)
      have h1 : ∀ y : Fin n → Lab2, (∏ i, Tmat2 (w i) (y i)) *
          (c m * ∏ i, (if y i = Lab2.a1111 then (m : ℝ) else 1)) =
          c m * ∏ i, (Tmat2 (w i) (y i) * (if y i = Lab2.a1111 then (m : ℝ) else 1)) := by
        intro y; rw [Finset.prod_mul_distrib]; ring
      simp only [h1]
      rw [← Finset.mul_sum,
        sum_prod_lab (fun i l => Tmat2 (w i) l * (if l = Lab2.a1111 then (m : ℝ) else 1))]
      congr 1
      refine (prod_row (fun r => Tmat2 r Lab2.a1111 * (if Lab2.a1111 = Lab2.a1111 then (m : ℝ) else 1)
        + Tmat2 r Lab2.a22 * (if Lab2.a22 = Lab2.a1111 then (m : ℝ) else 1)) w).trans ?_
      simp [Tmat2]
      left; ring
    rw [this]; exact hcons _ (countQ_le w)
  · intro y y' h; rw [pf_eq, pf_eq, h]
  · rw [← hobj]
    unfold lpObj pf
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    have h1 : ∀ y : Fin n → Lab2, (∏ i, tVec2 (y i)) *
        (c m * ∏ i, (if y i = Lab2.a1111 then (m : ℝ) else 1)) =
        c m * ∏ i, (tVec2 (y i) * (if y i = Lab2.a1111 then (m : ℝ) else 1)) := by
      intro y; rw [Finset.prod_mul_distrib]; ring
    simp only [h1]
    rw [← Finset.mul_sum,
      sum_prod_lab (fun i l => tVec2 l * (if l = Lab2.a1111 then (m : ℝ) else 1))]
    congr 1
    simp [tVec2]
    congr 1; ring

theorem dual (n : ℕ) (c : ℕ → ℝ) (μ : ℝ) (hμ : 0 ≤ μ)
    (hnn : ∀ j ≤ n, 0 ≤ ∑ m ∈ Finset.range (n + 1), c m * (m : ℝ) ^ j)
    (hpt : ∀ k ≤ n, (-1 : ℝ) ^ k * (1 / 2) ^ (n - k) + ∑ m ∈ Finset.range (n + 1),
      c m * ((1 - 2 * (m : ℝ)) ^ k * ((m : ℝ) + 1) ^ (n - k)) ≤ μ)
    (p : (Fin n → Lab2) → ℝ) (hp : ZetaNFeasible n p) : lpObj tVec2 n p ≤ μ := by
  obtain ⟨h0, h1, h2, -⟩ := hp
  -- weights
  set Λ : (Fin n → Row2) → ℝ := fun w =>
    ∑ m ∈ Finset.range (n + 1), c m * ∏ i, (if w i = Row2.q then (m : ℝ) else 1) with hΛ
  have hΛnn : ∀ w, 0 ≤ Λ w := by
    intro w
    have : Λ w = ∑ m ∈ Finset.range (n + 1), c m * (m : ℝ) ^ countQ w := by
      rw [hΛ]
      refine Finset.sum_congr rfl (fun m _ => ?_)
      rw [prod_row (fun l => if l = Row2.q then (m : ℝ) else 1) w]
      simp
    rw [this]; exact hnn _ (countQ_le w)
  have hsumw : 0 ≤ ∑ w, Λ w * lpCons Tmat2 n p w :=
    Finset.sum_nonneg (fun w _ => mul_nonneg (hΛnn w) (h2 w))
  have key : ∑ w, Λ w * lpCons Tmat2 n p w = ∑ y, (∑ m ∈ Finset.range (n + 1),
      c m * ((1 - 2 * (m : ℝ)) ^ count1111 y * ((m : ℝ) + 1) ^ (n - count1111 y))) * p y := by
    unfold lpCons
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    simp only [hΛ, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    have h1 : ∀ w : Fin n → Row2, (c m * ∏ i, (if w i = Row2.q then (m : ℝ) else 1)) *
        ((∏ i, Tmat2 (w i) (y i)) * p y) =
        c m * p y * ∏ i, ((if w i = Row2.q then (m : ℝ) else 1) * Tmat2 (w i) (y i)) := by
      intro w; rw [Finset.prod_mul_distrib]; ring
    simp only [h1]
    rw [← Finset.mul_sum,
      sum_prod_row (fun i r => (if r = Row2.q then (m : ℝ) else 1) * Tmat2 r (y i))]
    suffices h2 : (∏ i, ((if Row2.q = Row2.q then (m : ℝ) else 1) * Tmat2 Row2.q (y i) +
        (if Row2.pp = Row2.q then (m : ℝ) else 1) * Tmat2 Row2.pp (y i))) =
        (1 - 2 * (m : ℝ)) ^ count1111 y * ((m : ℝ) + 1) ^ (n - count1111 y) by
      rw [h2]; ring
    refine (prod_lab (fun l => (if Row2.q = Row2.q then (m : ℝ) else 1) * Tmat2 Row2.q l +
      (if Row2.pp = Row2.q then (m : ℝ) else 1) * Tmat2 Row2.pp l) y).trans ?_
    simp [Tmat2]
    left; ring
  have hobj : lpObj tVec2 n p = ∑ y, ((-1 : ℝ) ^ count1111 y * (1 / 2) ^ (n - count1111 y)) * p y := by
    unfold lpObj
    refine Finset.sum_congr rfl (fun y _ => ?_)
    rw [prod_lab tVec2 y]; simp [tVec2]
  calc lpObj tVec2 n p ≤ lpObj tVec2 n p + ∑ w, Λ w * lpCons Tmat2 n p w := by linarith
    _ = ∑ y, ((-1 : ℝ) ^ count1111 y * (1 / 2) ^ (n - count1111 y) + ∑ m ∈ Finset.range (n + 1),
      c m * ((1 - 2 * (m : ℝ)) ^ count1111 y * ((m : ℝ) + 1) ^ (n - count1111 y))) * p y := by
        rw [hobj, key, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun y _ => by ring)
    _ ≤ ∑ y, μ * p y := Finset.sum_le_sum (fun y _ =>
        mul_le_mul_of_nonneg_right (hpt _ (count_le y)) (h0 y))
    _ = μ * ∑ y, p y := by rw [Finset.mul_sum]
    _ ≤ μ * 1 := mul_le_mul_of_nonneg_left h1 hμ
    _ = μ := mul_one μ

theorem zeta_eq (n : ℕ) (cp cd : ℕ → ℝ) (μ : ℝ) (hμ : 0 ≤ μ)
    (hnn : ∀ k ≤ n, 0 ≤ ∑ m ∈ Finset.range (n + 1), cp m * (m : ℝ) ^ k)
    (hsum : ∑ m ∈ Finset.range (n + 1), cp m * ((m : ℝ) + 1) ^ n ≤ 1)
    (hcons : ∀ j ≤ n, 0 ≤ ∑ m ∈ Finset.range (n + 1),
      cp m * ((1 - 2 * (m : ℝ)) ^ j * ((m : ℝ) + 1) ^ (n - j)))
    (hobj : ∑ m ∈ Finset.range (n + 1), cp m * (1 / 2 - (m : ℝ)) ^ n = μ)
    (hdnn : ∀ j ≤ n, 0 ≤ ∑ m ∈ Finset.range (n + 1), cd m * (m : ℝ) ^ j)
    (hpt : ∀ k ≤ n, (-1 : ℝ) ^ k * (1 / 2) ^ (n - k) + ∑ m ∈ Finset.range (n + 1),
      cd m * ((1 - 2 * (m : ℝ)) ^ k * ((m : ℝ) + 1) ^ (n - k)) ≤ μ) :
    zetaN n = μ := by
  obtain ⟨hf, ho⟩ := primal n cp μ hnn hsum hcons hobj
  unfold zetaN
  apply le_antisymm
  · apply csSup_le (Set.Nonempty.image _ ⟨pf n cp, hf⟩)
    rintro _ ⟨p, hp, rfl⟩
    exact dual n cd μ hμ hdnn hpt p hp
  · apply le_csSup
    · refine ⟨μ, ?_⟩
      rintro _ ⟨p, hp, rfl⟩
      exact dual n cd μ hμ hdnn hpt p hp
    · exact ⟨pf n cp, hf, ho⟩

theorem zeta_eq' (n : ℕ) (cp cd : ℕ → ℝ) (μ : ℝ) (hμ : 0 ≤ μ)
    (hf : ZetaNFeasible n (pf n cp)) (ho : lpObj tVec2 n (pf n cp) = μ)
    (hdnn : ∀ j ≤ n, 0 ≤ ∑ m ∈ Finset.range (n + 1), cd m * (m : ℝ) ^ j)
    (hpt : ∀ k ≤ n, (-1 : ℝ) ^ k * (1 / 2) ^ (n - k) + ∑ m ∈ Finset.range (n + 1),
      cd m * ((1 - 2 * (m : ℝ)) ^ k * ((m : ℝ) + 1) ^ (n - k)) ≤ μ) :
    zetaN n = μ := by
  unfold zetaN
  apply le_antisymm
  · apply csSup_le (Set.Nonempty.image _ ⟨pf n cp, hf⟩)
    rintro _ ⟨p, hp, rfl⟩
    exact dual n cd μ hμ hdnn hpt p hp
  · apply le_csSup
    · refine ⟨μ, ?_⟩
      rintro _ ⟨p, hp, rfl⟩
      exact dual n cd μ hμ hdnn hpt p hp
    · exact ⟨pf n cp, hf, ho⟩

noncomputable def cp1 : ℕ → ℝ
  | 0 => (1)
  | 1 => (0)
  | _ => 0

noncomputable def cd1 : ℕ → ℝ
  | 0 => (0)
  | 1 => (0)
  | _ => 0

lemma primal1 : ZetaNFeasible 1 (pf 1 cp1) ∧ lpObj tVec2 1 (pf 1 cp1) = (1 / 2) :=
  primal 1 cp1 (1 / 2) (by intro k hk; interval_cases k <;> norm_num [Finset.sum_range_succ, cp1])
    (by norm_num [Finset.sum_range_succ, cp1]) (by intro k hk; interval_cases k <;> norm_num [Finset.sum_range_succ, cp1])
    (by norm_num [Finset.sum_range_succ, cp1])

lemma zeta1 : zetaN 1 = (1 / 2) :=
  zeta_eq' 1 cp1 cd1 (1 / 2) (by norm_num) primal1.1 primal1.2 (by intro k hk; interval_cases k <;> norm_num [Finset.sum_range_succ, cd1]) (by intro k hk; interval_cases k <;> norm_num [Finset.sum_range_succ, cd1])

noncomputable def cp2 : ℕ → ℝ
  | 0 => (5 / 6)
  | 1 => (-1 / 3)
  | 2 => (1 / 6)
  | _ => 0

noncomputable def cd2 : ℕ → ℝ
  | 0 => (-3 / 16)
  | 1 => (1 / 4)
  | 2 => (-1 / 16)
  | _ => 0

lemma primal2 : ZetaNFeasible 2 (pf 2 cp2) ∧ lpObj tVec2 2 (pf 2 cp2) = (1 / 2) :=
  primal 2 cp2 (1 / 2) (by intro k hk; interval_cases k <;> norm_num [Finset.sum_range_succ, cp2])
    (by norm_num [Finset.sum_range_succ, cp2]) (by intro k hk; interval_cases k <;> norm_num [Finset.sum_range_succ, cp2])
    (by norm_num [Finset.sum_range_succ, cp2])

lemma zeta2 : zetaN 2 = (1 / 2) :=
  zeta_eq' 2 cp2 cd2 (1 / 2) (by norm_num) primal2.1 primal2.2 (by intro k hk; interval_cases k <;> norm_num [Finset.sum_range_succ, cd2]) (by intro k hk; interval_cases k <;> norm_num [Finset.sum_range_succ, cd2])

noncomputable def cp4 : ℕ → ℝ
  | 0 => (361 / 648)
  | 1 => (-55 / 162)
  | 2 => (41 / 108)
  | 3 => (-31 / 162)
  | 4 => (25 / 648)
  | _ => 0

noncomputable def cd4 : ℕ → ℝ
  | 0 => (-55 / 768)
  | 1 => (19 / 128)
  | 2 => (-1 / 8)
  | 3 => (23 / 384)
  | 4 => (-3 / 256)
  | _ => 0

lemma primal4 : ZetaNFeasible 4 (pf 4 cp4) ∧ lpObj tVec2 4 (pf 4 cp4) = (1 / 4) :=
  primal 4 cp4 (1 / 4) (by intro k hk; interval_cases k <;> norm_num [Finset.sum_range_succ, cp4])
    (by norm_num [Finset.sum_range_succ, cp4]) (by intro k hk; interval_cases k <;> norm_num [Finset.sum_range_succ, cp4])
    (by norm_num [Finset.sum_range_succ, cp4])

lemma zeta4 : zetaN 4 = (1 / 4) :=
  zeta_eq' 4 cp4 cd4 (1 / 4) (by norm_num) primal4.1 primal4.2 (by intro k hk; interval_cases k <;> norm_num [Finset.sum_range_succ, cd4]) (by intro k hk; interval_cases k <;> norm_num [Finset.sum_range_succ, cd4])

noncomputable def cp6 : ℕ → ℝ
  | 0 => (2599 / 5040)
  | 1 => (-311 / 7560)
  | 2 => (275 / 3024)
  | 3 => (-3 / 28)
  | 4 => (215 / 3024)
  | 5 => (-191 / 7560)
  | 6 => (19 / 5040)
  | _ => 0

noncomputable def cd6 : ℕ → ℝ
  | 0 => (-449 / 10240)
  | 1 => (193 / 1792)
  | 2 => (-277 / 2048)
  | 3 => (649 / 5376)
  | 4 => (-977 / 14336)
  | 5 => (7 / 320)
  | 6 => (-131 / 43008)
  | _ => 0

lemma primal6 : ZetaNFeasible 6 (pf 6 cp6) ∧ lpObj tVec2 6 (pf 6 cp6) = (1 / 7) :=
  primal 6 cp6 (1 / 7) (by intro k hk; interval_cases k <;> norm_num [Finset.sum_range_succ, cp6])
    (by norm_num [Finset.sum_range_succ, cp6]) (by intro k hk; interval_cases k <;> norm_num [Finset.sum_range_succ, cp6])
    (by norm_num [Finset.sum_range_succ, cp6])

lemma zeta6 : zetaN 6 = (1 / 7) :=
  zeta_eq' 6 cp6 cd6 (1 / 7) (by norm_num) primal6.1 primal6.2 (by intro k hk; interval_cases k <;> norm_num [Finset.sum_range_succ, cd6]) (by intro k hk; interval_cases k <;> norm_num [Finset.sum_range_succ, cd6])

noncomputable def cp8 : ℕ → ℝ
  | 0 => (25989857 / 59875200)
  | 1 => (-152507 / 7484400)
  | 2 => (127097 / 2138400)
  | 3 => (-107387 / 1069200)
  | 4 => (92129 / 855360)
  | 5 => (-7297 / 97200)
  | 6 => (70937 / 2138400)
  | 7 => (-63467 / 7484400)
  | 8 => (57377 / 59875200)
  | _ => 0

noncomputable def cd8 : ℕ → ℝ
  | 0 => (-371863 / 20643840)
  | 1 => (515893 / 9732096)
  | 2 => (-501397 / 5406720)
  | 3 => (2005039 / 16220160)
  | 4 => (-563791 / 4866048)
  | 5 => (1202537 / 16220160)
  | 6 => (-11133 / 360448)
  | 7 => (2576201 / 340623360)
  | 8 => (-26833 / 32440320)
  | _ => 0

set_option maxHeartbeats 4000000 in
lemma primal8 : ZetaNFeasible 8 (pf 8 cp8) ∧ lpObj tVec2 8 (pf 8 cp8) = (5 / 66) :=
  primal 8 cp8 (5 / 66) (by intro k hk; interval_cases k <;> norm_num [Finset.sum_range_succ, cp8])
    (by norm_num [Finset.sum_range_succ, cp8]) (by intro k hk; interval_cases k <;> norm_num [Finset.sum_range_succ, cp8])
    (by norm_num [Finset.sum_range_succ, cp8])

set_option maxHeartbeats 4000000 in
lemma zeta8 : zetaN 8 = (5 / 66) :=
  zeta_eq' 8 cp8 cd8 (5 / 66) (by norm_num) primal8.1 primal8.2 (by intro k hk; interval_cases k <;> norm_num [Finset.sum_range_succ, cd8]) (by intro k hk; interval_cases k <;> norm_num [Finset.sum_range_succ, cd8])

noncomputable def cp10 : ℕ → ℝ
  | 0 => (742345876541 / 1746842630400)
  | 1 => (-814623617 / 174684263040)
  | 2 => (663104249 / 38818725120)
  | 3 => (-553057109 / 14557021920)
  | 4 => (471668357 / 8318298240)
  | 5 => (-410048441 / 6931915200)
  | 6 => (362187617 / 8318298240)
  | 7 => (-324095789 / 14557021920)
  | 8 => (293126669 / 38818725120)
  | 9 => (-267486257 / 174684263040)
  | 10 => (245925641 / 1746842630400)
  | _ => 0

noncomputable def cd10 : ℕ → ℝ
  | 0 => (-1934910769 / 233688268800)
  | 1 => (1651566829 / 58422067200)
  | 2 => (-14864554127 / 233688268800)
  | 3 => (275276567 / 2434252800)
  | 4 => (-2477542283 / 16692019200)
  | 5 => (594620843 / 4173004800)
  | 6 => (-183527721 / 1854668800)
  | 7 => (11060963 / 228211200)
  | 8 => (-3716523557 / 233688268800)
  | 9 => (183533713 / 58422067200)
  | 10 => (-66072659 / 233688268800)
  | _ => 0

set_option maxHeartbeats 4000000 in
lemma primal10 : ZetaNFeasible 10 (pf 10 cp10) ∧ lpObj tVec2 10 (pf 10 cp10) = (12 / 283) :=
  primal 10 cp10 (12 / 283) (by intro k hk; interval_cases k <;> norm_num [Finset.sum_range_succ, cp10])
    (by norm_num [Finset.sum_range_succ, cp10]) (by intro k hk; interval_cases k <;> norm_num [Finset.sum_range_succ, cp10])
    (by norm_num [Finset.sum_range_succ, cp10])

set_option maxHeartbeats 4000000 in
lemma zeta10 : zetaN 10 = (12 / 283) :=
  zeta_eq' 10 cp10 cd10 (12 / 283) (by norm_num) primal10.1 primal10.2 (by intro k hk; interval_cases k <;> norm_num [Finset.sum_range_succ, cd10]) (by intro k hk; interval_cases k <;> norm_num [Finset.sum_range_succ, cd10])

noncomputable def cp12 : ℕ → ℝ
  | 0 => (123617810670271 / 303913582156800)
  | 1 => (-10699234309 / 25326131846400)
  | 2 => (9320209039 / 4604751244800)
  | 3 => (-8201173597 / 1381425373440)
  | 4 => (7287658351 / 613966832640)
  | 5 => (-6536211781 / 383729270400)
  | 6 => (5912539999 / 328910803200)
  | 7 => (-5389842109 / 383729270400)
  | 8 => (4947341407 / 613966832640)
  | 9 => (-4569012421 / 1381425373440)
  | 10 => (4242503791 / 4604751244800)
  | 11 => (-3958256989 / 25326131846400)
  | 12 => (3708820879 / 303913582156800)
  | _ => 0

noncomputable def cd12 : ℕ → ℝ
  | 0 => (-21309647380801 / 4390934858956800)
  | 1 => (27745329587 / 1478429245440)
  | 2 => (-28612379111 / 554410967040)
  | 3 => (4577981800043 / 39917589626880)
  | 4 => (-114449570545 / 591371698176)
  | 5 => (915596747059 / 3696073113600)
  | 6 => (-114449613799 / 475209400320)
  | 7 => (130799579497 / 739214622720)
  | 8 => (-286124121023 / 2956858490880)
  | 9 => (305199101521 / 7983517925376)
  | 10 => (-706479483 / 68445798400)
  | 11 => (83236136813 / 48788165099520)
  | 12 => (-10404518077 / 79835179253760)
  | _ => 0

set_option maxHeartbeats 4000000 in
lemma primal12 : ZetaNFeasible 12 (pf 12 cp12) ∧ lpObj tVec2 12 (pf 12 cp12) = (26 / 1119) :=
  primal 12 cp12 (26 / 1119) (by intro k hk; interval_cases k <;> norm_num [Finset.sum_range_succ, cp12])
    (by norm_num [Finset.sum_range_succ, cp12]) (by intro k hk; interval_cases k <;> norm_num [Finset.sum_range_succ, cp12])
    (by norm_num [Finset.sum_range_succ, cp12])

set_option maxHeartbeats 4000000 in
lemma zeta12 : zetaN 12 = (26 / 1119) :=
  zeta_eq' 12 cp12 cd12 (26 / 1119) (by norm_num) primal12.1 primal12.2 (by intro k hk; interval_cases k <;> norm_num [Finset.sum_range_succ, cd12]) (by intro k hk; interval_cases k <;> norm_num [Finset.sum_range_succ, cd12])

lemma p1_eq : (fun y : Fin 1 → Lab2 => if y 0 = Lab2.a22 then (1 : ℝ) else 0) = pf 1 cp1 := by
  funext y
  unfold pf
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Fin.prod_univ_one, cp1]
  cases h : y 0 <;> simp

lemma p2_eq : (fun y : Fin 2 → Lab2 => if y = ![Lab2.a1111, Lab2.a1111] then (1 / 3 : ℝ)
      else if y = ![Lab2.a22, Lab2.a22] then 2 / 3 else 0) = pf 2 cp2 := by
  funext y
  have hy : ∀ a b, (y = ![a, b]) ↔ (y 0 = a ∧ y 1 = b) := by
    intro a b
    constructor
    · rintro rfl; simp
    · rintro ⟨rfl, rfl⟩; funext i; fin_cases i <;> rfl
  unfold pf
  simp only [hy, Finset.sum_range_succ, Finset.sum_range_zero, Fin.prod_univ_two, cp2]
  cases h0 : y 0 <;> cases h1 : y 1 <;> simp <;> norm_num

theorem solution :
    zetaN 1 = 1 / 2 ∧
    ZetaNFeasible 1 (fun y => if y 0 = Lab2.a22 then 1 else 0) ∧
    lpObj tVec2 1 (fun y => if y 0 = Lab2.a22 then 1 else 0) = 1 / 2 ∧
    zetaN 2 = 1 / 2 ∧
    ZetaNFeasible 2 (fun y => if y = ![Lab2.a1111, Lab2.a1111] then 1 / 3
      else if y = ![Lab2.a22, Lab2.a22] then 2 / 3 else 0) ∧
    lpObj tVec2 2 (fun y => if y = ![Lab2.a1111, Lab2.a1111] then 1 / 3
      else if y = ![Lab2.a22, Lab2.a22] then 2 / 3 else 0) = 1 / 2 ∧
    zetaN 4 = 1 / 4 ∧ zetaN 6 = 1 / 7 ∧ zetaN 8 = 5 / 66 ∧ zetaN 10 = 12 / 283 ∧
    zetaN 12 = 26 / 1119 := by
  refine ⟨zeta1, ?_, ?_, zeta2, ?_, ?_, zeta4, zeta6, zeta8, zeta10, zeta12⟩
  · rw [p1_eq]; exact primal1.1
  · rw [p1_eq]; exact primal1.2
  · rw [p2_eq]; exact primal2.1
  · rw [p2_eq]; exact primal2.2
