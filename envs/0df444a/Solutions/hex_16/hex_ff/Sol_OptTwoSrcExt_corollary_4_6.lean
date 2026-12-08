-- Prove2me | solution 1 for OptTwoSrcExt.corollary_4_6
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T23:46:32.325587+00:00
-- url     : https://prove2.me/submissions/dc663d9e-19e2-4ede-b510-f371cc82572c

import Mathlib
import Definitions.hex_75.hex_cd.Def_LowErrExt_IsTwoSourceExtractor

set_option autoImplicit false

open LowErrExt FuzzyExtractors.Hamming

namespace L46

lemma sd_eq {β : Type} [Fintype β] (P Q : PMF β) :
    statDist P Q = 1 / 2 * ∑ x, |(P x).toReal - (Q x).toReal| := by
  unfold statDist; rw [tsum_fintype]

lemma sum_toReal {β : Type} [Fintype β] (P : PMF β) : ∑ x, (P x).toReal = 1 := by
  rw [← ENNReal.toReal_sum (fun a _ => PMF.apply_ne_top P a)]
  have : ∑ a, P a = 1 := by rw [← PMF.tsum_coe P, tsum_fintype]
  rw [this]; simp

lemma sup_pos {B : Type} [Fintype B] (Y : PMF B) (c : B) (hc : Y c = ⨆ a, Y a) :
    0 < (Y c).toReal := by
  obtain ⟨a, ha⟩ := Y.support_nonempty
  have hle : Y a ≤ Y c := by rw [hc]; exact le_ciSup (f := fun a => Y a) (OrderTop.bddAbove _) a
  have hYa : 0 < Y a := pos_iff_ne_zero.2 ((PMF.mem_support_iff _ _).1 ha)
  exact ENNReal.toReal_pos (ne_of_gt (lt_of_lt_of_le hYa hle)) (PMF.apply_ne_top Y c)

lemma atom_le {B : Type} [Fintype B] (Y : PMF B) (k : ℝ) (h : k ≤ minEntropy Y) (a : B) :
    (Y a).toReal ≤ (2 : ℝ) ^ (-k) := by
  haveI : Nonempty B := ⟨a⟩
  obtain ⟨c, hc⟩ := exists_eq_ciSup_of_finite (f := fun a => Y a)
  have hpos := sup_pos Y c hc
  have hle : Y a ≤ Y c := by rw [hc]; exact le_ciSup (f := fun a => Y a) (OrderTop.bddAbove _) a
  unfold minEntropy at h; rw [← hc] at h
  have h1 : Real.logb 2 (Y c).toReal ≤ -k := by linarith
  have h2 := (Real.logb_le_iff_le_rpow (by norm_num) hpos).1 h1
  exact (ENNReal.toReal_mono (Y.apply_ne_top c) hle).trans h2

lemma ent_ge {B : Type} [Fintype B] (Y : PMF B) (h : ℝ) (hy : ∀ a, (Y a).toReal ≤ (2 : ℝ) ^ (-h)) :
    h ≤ minEntropy Y := by
  obtain ⟨a0, _⟩ := Y.support_nonempty
  haveI : Nonempty B := ⟨a0⟩
  obtain ⟨c, hc⟩ := exists_eq_ciSup_of_finite (f := fun a => Y a)
  have hpos := sup_pos Y c hc
  unfold minEntropy; rw [← hc]
  have := (Real.logb_le_iff_le_rpow (by norm_num) hpos).2 (hy c)
  linarith

open Classical in
lemma filter_toReal {B : Type} [Fintype B] (Y : PMF B) (S : Set B)
    (hS : ∃ a ∈ S, a ∈ Y.support) (a : B) :
    ((Y.filter S hS) a).toReal =
      (if a ∈ S then (Y a).toReal else 0) / (∑ b, if b ∈ S then (Y b).toReal else 0) := by
  rw [PMF.filter_apply, ENNReal.toReal_mul, ENNReal.toReal_inv, tsum_fintype, ENNReal.toReal_sum,
    div_eq_mul_inv]
  · congr 1
    · by_cases h : a ∈ S <;> simp [h]
    · congr 1; refine Finset.sum_congr rfl fun b _ => ?_
      by_cases h : b ∈ S <;> simp [h]
  · intro b _; by_cases h : b ∈ S <;> simp [h, Y.apply_ne_top]

open Classical in
lemma plus {B : Type} [Fintype B] (Y : PMF B) (g : B → ℝ) (h k τ : ℝ) (S : Set B)
    (hSg : ∀ y ∈ S, τ < g y)
    (hyp : ∀ Y' : PMF B, h ≤ minEntropy Y' → ∑ y, (Y' y).toReal * g y ≤ τ)
    (hY : k ≤ minEntropy Y) :
    ∑ y, (if y ∈ S then (Y y).toReal else 0) ≤ (2 : ℝ) ^ (h - k) := by
  by_contra hlt
  push Not at hlt
  have hm0 : 0 < ∑ y, (if y ∈ S then (Y y).toReal else 0) :=
    lt_trans (Real.rpow_pos_of_pos (by norm_num) _) hlt
  have hex : ∃ a ∈ S, a ∈ Y.support := by
    by_contra hne
    push Not at hne
    have : ∑ y, (if y ∈ S then (Y y).toReal else 0) = 0 := by
      apply Finset.sum_eq_zero; intro y _
      by_cases hy : y ∈ S
      · have := hne y hy
        rw [PMF.mem_support_iff, not_not] at this
        simp [hy, this]
      · simp [hy]
    linarith
  obtain ⟨a, haS, hasup⟩ := hex
  have hwa : 0 < (Y a).toReal :=
    ENNReal.toReal_pos ((PMF.mem_support_iff _ _).1 hasup) (Y.apply_ne_top a)
  have hent : h ≤ minEntropy (Y.filter S ⟨a, haS, hasup⟩) := by
    apply ent_ge; intro y
    rw [filter_toReal]
    have h2 : (2 : ℝ) ^ (-k) = 2 ^ (-h) * 2 ^ (h - k) := by
      rw [← Real.rpow_add (by norm_num)]; congr 1; ring
    have hpos : (0 : ℝ) < 2 ^ (-h) := Real.rpow_pos_of_pos (by norm_num) _
    rw [div_le_iff₀ hm0]
    have h3 : (if y ∈ S then (Y y).toReal else 0) ≤ (2 : ℝ) ^ (-k) := by
      split_ifs
      · exact atom_le Y k hY y
      · exact (Real.rpow_pos_of_pos (by norm_num) _).le
    calc (if y ∈ S then (Y y).toReal else 0) ≤ (2 : ℝ) ^ (-k) := h3
      _ = 2 ^ (-h) * 2 ^ (h - k) := h2
      _ ≤ _ := mul_le_mul_of_nonneg_left hlt.le hpos.le
  have hh := hyp _ hent
  simp only [filter_toReal] at hh
  have e : ∑ y, (if y ∈ S then (Y y).toReal else 0) / (∑ y, (if y ∈ S then (Y y).toReal else 0)) * g y
      = (∑ y, (if y ∈ S then (Y y).toReal else 0) * g y) /
        (∑ y, (if y ∈ S then (Y y).toReal else 0)) := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun y _ => by ring
  rw [e, div_le_iff₀ hm0] at hh
  have key : ∑ y, (if y ∈ S then (Y y).toReal else 0) * (g y - τ) ≤ 0 := by
    have : ∑ y, (if y ∈ S then (Y y).toReal else 0) * (g y - τ) =
        (∑ y, (if y ∈ S then (Y y).toReal else 0) * g y) -
          τ * ∑ y, (if y ∈ S then (Y y).toReal else 0) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun y _ => by ring
    linarith
  have hnn : ∀ y ∈ Finset.univ, 0 ≤ (if y ∈ S then (Y y).toReal else 0) * (g y - τ) := by
    intro y _
    by_cases hy : y ∈ S
    · rw [if_pos hy]; exact mul_nonneg ENNReal.toReal_nonneg (sub_nonneg.2 (le_of_lt (hSg y hy)))
    · rw [if_neg hy, zero_mul]
  have hsingle := Finset.single_le_sum hnn (Finset.mem_univ a)
  rw [if_pos haS] at hsingle
  have : 0 < (Y a).toReal * (g a - τ) := mul_pos hwa (sub_pos.2 (hSg a haS))
  linarith

open Classical in
lemma core {B O : Type} [Fintype B] [Fintype O] [Nonempty O] (Y : PMF B) (c : B → O → ℝ)
    (h k η : ℝ) (hc0 : ∀ y z, 0 ≤ c y z) (hc1 : ∀ y z, c y z ≤ 1) (hη : 0 ≤ η)
    (hyp : ∀ Y' : PMF B, h ≤ minEntropy Y' →
      1 / 2 * ∑ z, |∑ y, (Y' y).toReal * c y z - (Fintype.card O : ℝ)⁻¹| ≤ η)
    (hY : k ≤ minEntropy Y) :
    1 / 2 * ∑ z, ∑ y, |(Y y).toReal * c y z - (Fintype.card O : ℝ)⁻¹ * (Y y).toReal| ≤
      (Fintype.card O : ℝ) * (η + (2 : ℝ) ^ (h - k)) := by
  have hN1 : (1 : ℝ) ≤ (Fintype.card O : ℝ) := by exact_mod_cast Fintype.card_pos
  have hi0 : (0 : ℝ) ≤ (Fintype.card O : ℝ)⁻¹ := by positivity
  have hi1 : (Fintype.card O : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hN1
  have hz : ∀ z, ∑ y, |(Y y).toReal * c y z - (Fintype.card O : ℝ)⁻¹ * (Y y).toReal| ≤
      2 * η + 2 * (2 : ℝ) ^ (h - k) := by
    intro z
    have hA : ∀ Y' : PMF B, h ≤ minEntropy Y' →
        |∑ y, (Y' y).toReal * (c y z - (Fintype.card O : ℝ)⁻¹)| ≤ 2 * η := by
      intro Y' hY'
      have h1 := hyp Y' hY'
      have h2 := Finset.single_le_sum
        (f := fun z => |∑ y, (Y' y).toReal * c y z - (Fintype.card O : ℝ)⁻¹|)
        (fun z _ => abs_nonneg _) (Finset.mem_univ z)
      have h3 : ∑ y, (Y' y).toReal * (c y z - (Fintype.card O : ℝ)⁻¹) =
          ∑ y, (Y' y).toReal * c y z - (Fintype.card O : ℝ)⁻¹ := by
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_toReal, one_mul]
      rw [h3]
      linarith
    have hp := plus Y (fun y => c y z - (Fintype.card O : ℝ)⁻¹) h k (2 * η)
      {y | 2 * η < c y z - (Fintype.card O : ℝ)⁻¹} (fun y hy => hy)
      (fun Y' hY' => (le_abs_self _).trans (hA Y' hY')) hY
    have hm := plus Y (fun y => -(c y z - (Fintype.card O : ℝ)⁻¹)) h k (2 * η)
      {y | 2 * η < -(c y z - (Fintype.card O : ℝ)⁻¹)} (fun y hy => hy)
      (fun Y' hY' => by
        have := (neg_abs_le _).trans' (neg_le_neg (hA Y' hY'))
        have e : ∑ y, (Y' y).toReal * -(c y z - (Fintype.card O : ℝ)⁻¹) =
            -∑ y, (Y' y).toReal * (c y z - (Fintype.card O : ℝ)⁻¹) := by
          rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun y _ => by ring
        rw [e]; linarith) hY
    have hterm : ∀ y, |(Y y).toReal * c y z - (Fintype.card O : ℝ)⁻¹ * (Y y).toReal| ≤
        (Y y).toReal * (2 * η) +
          (if y ∈ {y | 2 * η < c y z - (Fintype.card O : ℝ)⁻¹} then (Y y).toReal else 0) +
          (if y ∈ {y | 2 * η < -(c y z - (Fintype.card O : ℝ)⁻¹)} then (Y y).toReal else 0) := by
      intro y
      have hw : 0 ≤ (Y y).toReal := ENNReal.toReal_nonneg
      have e : (Y y).toReal * c y z - (Fintype.card O : ℝ)⁻¹ * (Y y).toReal =
          (Y y).toReal * (c y z - (Fintype.card O : ℝ)⁻¹) := by ring
      rw [e, abs_mul, abs_of_nonneg hw]
      have hg1 : |c y z - (Fintype.card O : ℝ)⁻¹| ≤ 1 := by
        rw [abs_le]; constructor <;> linarith [hc0 y z, hc1 y z]
      have hwη : 0 ≤ (Y y).toReal * (2 * η) := by positivity
      by_cases hp : 2 * η < c y z - (Fintype.card O : ℝ)⁻¹
      · have hn : ¬ (2 * η < -(c y z - (Fintype.card O : ℝ)⁻¹)) := by intro h'; linarith
        simp only [Set.mem_ofPred_eq, if_pos hp, if_neg hn]
        nlinarith
      · by_cases hn : 2 * η < -(c y z - (Fintype.card O : ℝ)⁻¹)
        · simp only [Set.mem_ofPred_eq, if_neg hp, if_pos hn]
          nlinarith
        · simp only [Set.mem_ofPred_eq, if_neg hp, if_neg hn]
          have : |c y z - (Fintype.card O : ℝ)⁻¹| ≤ 2 * η := by
            rw [abs_le]; constructor <;> linarith
          nlinarith
    calc ∑ y, |(Y y).toReal * c y z - (Fintype.card O : ℝ)⁻¹ * (Y y).toReal|
        ≤ ∑ y, ((Y y).toReal * (2 * η) +
          (if y ∈ {y | 2 * η < c y z - (Fintype.card O : ℝ)⁻¹} then (Y y).toReal else 0) +
          (if y ∈ {y | 2 * η < -(c y z - (Fintype.card O : ℝ)⁻¹)} then (Y y).toReal else 0)) :=
          Finset.sum_le_sum fun y _ => hterm y
      _ ≤ 2 * η + 2 * (2 : ℝ) ^ (h - k) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, sum_toReal]
          linarith
  have := Finset.sum_le_sum (fun z (_ : z ∈ (Finset.univ : Finset O)) => hz z)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
  nlinarith

lemma map_toReal {α β : Type} [Fintype α] [DecidableEq β] (P : PMF α) (f : α → β) (b : β) :
    ((P.map f) b).toReal = ∑ a, if f a = b then (P a).toReal else 0 := by
  rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun a _ => ?_
    by_cases h : f a = b
    · simp [h]
    · have : b ≠ f a := fun h' => h h'.symm
      simp [h, this]
  · intro a _; split_ifs <;> simp [P.apply_ne_top]

lemma indep_toReal {α β : Type} [Fintype α] [Fintype β] (X : PMF α) (Y : PMF β) (p : α × β) :
    ((indepPair X Y) p).toReal = (X p.1).toReal * (Y p.2).toReal := by
  classical
  obtain ⟨x, y⟩ := p
  show ((indepPair X Y) (x, y)).toReal = (X x).toReal * (Y y).toReal
  rw [← ENNReal.toReal_mul]
  congr 1
  unfold indepPair
  rw [PMF.bind_apply, tsum_fintype, Finset.sum_eq_single x]
  · congr 1
    rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single y]
    · simp
    · intro y' _ h; simp [h.symm]
    · simp
  · intro x' _ h
    rw [PMF.map_apply, tsum_fintype]
    simp [h.symm]
  · simp

section sums
variable {A B O : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] [DecidableEq O]

lemma out1 (E : A → B → O) (u : A → ℝ) (w : B → ℝ) (z : O) :
    ∑ p : A × B, (if E p.1 p.2 = z then u p.1 * w p.2 else 0) =
      ∑ y, w y * ∑ x, u x * (if E x y = z then 1 else 0) := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs <;> ring

lemma out2 (E : A → B → O) (u : A → ℝ) (w : B → ℝ) (z : O) :
    ∑ p : A × B, (if E p.1 p.2 = z then u p.1 * w p.2 else 0) =
      ∑ x, u x * ∑ y, w y * (if E x y = z then 1 else 0) := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs <;> ring

lemma joint1 (E : A → B → O) (u : A → ℝ) (w : B → ℝ) (z : O) (y' : B) :
    ∑ p : A × B, (if (E p.1 p.2, p.2) = (z, y') then u p.1 * w p.2 else 0) =
      w y' * ∑ x, u x * (if E x y' = z then 1 else 0) := by
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single y']
  · simp only [Prod.mk.injEq, and_true]; split_ifs <;> ring
  · intro y _ hy; simp [hy]
  · simp

lemma joint2 (E : A → B → O) (u : A → ℝ) (w : B → ℝ) (z : O) (x' : A) :
    ∑ p : A × B, (if (E p.1 p.2, p.1) = (z, x') then u p.1 * w p.2 else 0) =
      u x' * ∑ y, w y * (if E x' y = z then 1 else 0) := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single x']
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [Prod.mk.injEq, and_true]; split_ifs <;> ring
  · intro x _ hx; simp [hx]
  · simp

end sums

lemma c_nonneg {A O : Type} [Fintype A] [DecidableEq O] (X : PMF A) (F : A → O) (z : O) :
    0 ≤ ∑ x, (X x).toReal * (if F x = z then 1 else 0) :=
  Finset.sum_nonneg fun x _ => mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num)

lemma c_le_one {A O : Type} [Fintype A] [DecidableEq O] (X : PMF A) (F : A → O) (z : O) :
    ∑ x, (X x).toReal * (if F x = z then 1 else 0) ≤ 1 := by
  refine le_trans (Finset.sum_le_sum fun x _ => ?_) (sum_toReal X).le
  split_ifs
  · rw [mul_one]
  · rw [mul_zero]; exact ENNReal.toReal_nonneg

lemma sd_nonneg {β : Type} [Fintype β] (P Q : PMF β) : 0 ≤ statDist P Q := by
  rw [sd_eq]; positivity

end L46

open L46 in
theorem solution {n d : ℕ} (h k η₀ : ℝ)
    (E : (Fin n → Bool) → (Fin n → Bool) → (Fin d → Bool))
    (hE : IsTwoSourceExtractor h η₀ E) (hk : h < k) :
    IsStrongTwoSourceExtractor k ((2 : ℝ) ^ d * (η₀ + (2 : ℝ) ^ (h - k))) E := by
  intro X Y hX hY
  have hη : 0 ≤ η₀ := (sd_nonneg _ _).trans (hE X Y (hk.le.trans hX) (hk.le.trans hY))
  have hN : ((2 : ℝ) ^ d) = (Fintype.card (Fin d → Bool) : ℝ) := by simp
  have hU : ∀ z : Fin d → Bool, ((PMF.uniformOfFintype (Fin d → Bool)) z).toReal =
      (Fintype.card (Fin d → Bool) : ℝ)⁻¹ := by
    intro z; simp [PMF.uniformOfFintype_apply]
  rw [hN]
  constructor
  · have := core Y (fun y z => ∑ x, (X x).toReal * (if E x y = z then 1 else 0)) h k η₀
      (fun y z => c_nonneg X (fun x => E x y) z) (fun y z => c_le_one X (fun x => E x y) z) hη
      (fun Y' hY' => by
        have h1 := hE X Y' (hk.le.trans hX) hY'
        rw [sd_eq] at h1
        have o := fun z => out1 E (fun x => (X x).toReal) (fun y => (Y' y).toReal) z
        beta_reduce at o
        simp only [map_toReal, indep_toReal, hU, o] at h1
        exact h1) hY
    rw [sd_eq, Fintype.sum_prod_type]
    have o := fun z y' => joint1 E (fun x => (X x).toReal) (fun y => (Y y).toReal) z y'
    beta_reduce at o
    simp only [map_toReal, indep_toReal, hU, o]
    exact this
  · have := core X (fun x z => ∑ y, (Y y).toReal * (if E x y = z then 1 else 0)) h k η₀
      (fun x z => c_nonneg Y (fun y => E x y) z) (fun x z => c_le_one Y (fun y => E x y) z) hη
      (fun X' hX' => by
        have h1 := hE X' Y hX' (hk.le.trans hY)
        rw [sd_eq] at h1
        have o := fun z => out2 E (fun x => (X' x).toReal) (fun y => (Y y).toReal) z
        beta_reduce at o
        simp only [map_toReal, indep_toReal, hU, o] at h1
        exact h1) hX
    rw [sd_eq, Fintype.sum_prod_type]
    have o := fun z x' => joint2 E (fun x => (X x).toReal) (fun y => (Y y).toReal) z x'
    beta_reduce at o
    simp only [map_toReal, indep_toReal, hU, o]
    exact this
