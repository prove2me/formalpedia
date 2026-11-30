-- Prove2me | solution 1 for CyclicForrelation.Even.Supplement.odd_biased_fixed_queries_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T16:38:15.994064+00:00
-- url     : https://prove2.me/submissions/62b01ba8-b74d-42ce-afc7-8ba4a91d491b

import Theorems.hex_70.hex_46.Thm_CyclicForrelation_Even_collision_count_bound
import Theorems.hex_8e.hex_f5.Thm_CyclicForrelation_Even_biased_test_bound
import Theorems.hex_58.hex_8f.Thm_CyclicForrelation_Even_Supplement_odd_answers_factor
import Theorems.hex_b5.hex_3e.Thm_CyclicForrelation_Even_Supplement_odd_planted_trace
import Theorems.hex_a5.hex_18.Thm_CyclicForrelation_Even_Supplement_cap_weight_bounds
import Theorems.hex_d5.hex_f4.Thm_CyclicForrelation_Even_Supplement_cap_constant_ge_half
import Theorems.hex_6b.hex_e8.Thm_CyclicForrelation_Even_Supplement_weighted_biased_chebyshev

namespace CyclicForrelation.Even.Supplement.Aux_obfqb

open CyclicForrelation.Even CyclicForrelation.Even.Supplement

/-- Pointwise split of the success indicator (odd case, centre 8εσc with |c| ≥ 1/2). -/
theorem split_indicator (w a T c ε : ℝ) (hw : 0 ≤ w) (hε : 0 < ε) (hc : 1 / 2 ≤ |c|)
    (σ : Bool) :
    w * (if |a - T| ≤ ε then (1 : ℝ) else 0) ≤
      w * (if 2 * ε ≤ |T - 8 * ε * signValue σ * c| then (1 : ℝ) else 0) +
        w * (if decide (a * c < 0) = σ then (1 : ℝ) else 0) := by
  by_cases hs : |a - T| ≤ ε
  · rw [if_pos hs]
    by_cases hd : 2 * ε ≤ |T - 8 * ε * signValue σ * c|
    · rw [if_pos hd]
      have : 0 ≤ w * (if decide (a * c < 0) = σ then (1 : ℝ) else 0) := by
        apply mul_nonneg hw; split_ifs <;> norm_num
      linarith
    · rw [if_neg hd]
      push Not at hd
      have hab := abs_le.mp hs
      have hTd := abs_lt.mp hd
      have hc0 : 0 < |c| := by linarith
      have hcc : c * c = |c| * |c| := (abs_mul_abs_self c).symm
      set s : ℝ := signValue σ with hsdef
      have hs1 : s = 1 ∨ s = -1 := by
        rw [hsdef]; cases σ <;> simp [signValue]
      have hs2 : s * s = 1 := by rcases hs1 with h | h <;> rw [h] <;> norm_num
      have hd' : |a - 8 * ε * s * c| < 3 * ε := by
        have := abs_add_le (a - T) (T - 8 * ε * s * c)
        have he : a - T + (T - 8 * ε * s * c) = a - 8 * ε * s * c := by ring
        rw [he] at this
        linarith
      have hsc : |s * c| = |c| := by rcases hs1 with h | h <;> rw [h] <;> simp
      have e1 : s * c * a = 8 * ε * (c * c) + (s * c) * (a - 8 * ε * s * c) := by
        linear_combination (8 * ε * c * c) * hs2
      have e2 : -( |c| * (3 * ε)) ≤ (s * c) * (a - 8 * ε * s * c) := by
        have := abs_mul (s * c) (a - 8 * ε * s * c)
        have h3 : |(s * c) * (a - 8 * ε * s * c)| ≤ |c| * (3 * ε) := by
          rw [this, hsc]; exact mul_le_mul_of_nonneg_left hd'.le (abs_nonneg _)
        exact (abs_le.mp h3).1
      have h5 : 0 < ε * |c| * (8 * |c| - 3) := mul_pos (mul_pos hε hc0) (by linarith)
      have h4 : 8 * ε * (|c| * |c|) - |c| * (3 * ε) = ε * |c| * (8 * |c| - 3) := by ring
      have hpos : 0 < s * c * a := by rw [e1, hcc]; linarith
      have htest : decide (a * c < 0) = σ := by
        cases σ with
        | false =>
          simp only [hsdef, signValue] at hpos
          norm_num at hpos
          simp only [decide_eq_false_iff_not, not_lt]
          linarith
        | true =>
          simp only [hsdef, signValue] at hpos
          norm_num at hpos
          simp only [decide_eq_true_eq]
          linarith
      rw [if_pos htest]
      linarith
  · rw [if_neg hs, mul_zero]
    apply add_nonneg <;> apply mul_nonneg hw <;> split_ifs <;> norm_num

theorem weight_nonneg8 (ε : ℝ) (hε : 0 ≤ ε) (h8 : 8 * ε ≤ 1) (σ b : Bool) :
    0 ≤ (1 + 8 * ε * signValue σ * signValue b) / 2 := by
  cases σ <;> cases b <;> simp only [signValue] <;> norm_num <;> linarith

theorem card_shifts (n m : ℕ) :
    (Fintype.card (Fin (m - 1) → Cube n) : ℝ) = (cubeSize n : ℝ) ^ (m - 1) := by
  rw [Fintype.card_fun, Fintype.card_fun, ZMod.card, Fintype.card_fin, Fintype.card_fin]
  simp [cubeSize]

end CyclicForrelation.Even.Supplement.Aux_obfqb

open CyclicForrelation.Even CyclicForrelation.Even.Supplement
  CyclicForrelation.Even.Supplement.Aux_obfqb

theorem solution (n m : ℕ) (hm : 2 ≤ m) (ε : ℝ) (hε : 0 < ε)
    (hε16 : ε ≤ 1 / 16) (hεN : 3 ≤ (cubeSize n : ℝ) * ε ^ 2) (q : ℕ)
    (L : List (Fin (2 * m + 1) × Cube n)) (hL : L.length ≤ q) (g : List Bool → ℝ) :
    ∑ ω : (Fin (m - 1) → Cube n) × (Fin (m - 1) → Cube n → Bool) × (Cube n → Bool) × Bool,
      (∏ y, (1 + 8 * ε * signValue ω.2.2.2 * signValue (ω.2.2.1 y)) / 2) *
        (if |g (L.map (fun p => oddPlantedTuple ω.1 ω.2.1 ω.2.2.1 p.1 p.2)) -
            cyclicTrace (oddPlantedTuple ω.1 ω.2.1 ω.2.2.1)| ≤ ε then 1 else 0) ≤
      (7 / 12 + 4 * ε * Real.sqrt (((q : ℝ) / m) ^ m / (cubeSize n : ℝ) ^ (m - 1))) *
        (2 * (Fintype.card ((Fin (m - 1) → Cube n) × (Fin (m - 1) → Cube n → Bool)) : ℝ)) := by
  classical
  obtain ⟨L', hh, hL'len, hans⟩ := odd_answers_factor n m L
  have hL'q : L'.length ≤ q := hL'len.trans hL
  have h8 : 8 * ε ≤ 1 := by linarith
  have hNpos : (0 : ℝ) < (cubeSize n : ℝ) := by
    have h : 0 < cubeSize n := by unfold cubeSize; positivity
    exact_mod_cast h
  set N : ℝ := (cubeSize n : ℝ) with hN
  obtain ⟨hwb, hwsum⟩ := cap_weight_bounds n
  set c : ℝ := (∑ y, capWeight n y) / N with hcdef
  have hc : 1 / 2 ≤ |c| := by
    have hcN : c = capConstant n := by rw [hcdef, hwsum, ← hN]; field_simp
    rw [hcN]; exact cap_constant_ge_half n
  have hw : ∀ (B : Cube n → Bool) (σ : Bool),
      0 ≤ ∏ y, (1 + 8 * ε * signValue σ * signValue (B y)) / 2 := fun B σ =>
    Finset.prod_nonneg (fun y _ => weight_nonneg8 ε hε.le h8 σ (B y))
  have step1 : ∑ ω : (Fin (m - 1) → Cube n) × (Fin (m - 1) → Cube n → Bool) × (Cube n → Bool) × Bool,
      (∏ y, (1 + 8 * ε * signValue ω.2.2.2 * signValue (ω.2.2.1 y)) / 2) *
        (if |g (L.map (fun p => oddPlantedTuple ω.1 ω.2.1 ω.2.2.1 p.1 p.2)) -
            cyclicTrace (oddPlantedTuple ω.1 ω.2.1 ω.2.2.1)| ≤ ε then 1 else 0) ≤
      ∑ ω : (Fin (m - 1) → Cube n) × (Fin (m - 1) → Cube n → Bool) × (Cube n → Bool) × Bool,
      ((∏ y, (1 + 8 * ε * signValue ω.2.2.2 * signValue (ω.2.2.1 y)) / 2) *
        (if 2 * ε ≤ |(∑ y, capWeight n y * signValue (ω.2.2.1 y)) / N -
            8 * ε * signValue ω.2.2.2 * c| then (1 : ℝ) else 0) +
      (∏ y, (1 + 8 * ε * signValue ω.2.2.2 * signValue (ω.2.2.1 y)) / 2) *
        (if decide (g (hh (L'.map (fun p => plantedTuple ω.1 ω.2.1 ω.2.2.1 p.1 p.2))) * c < 0)
            = ω.2.2.2 then (1 : ℝ) else 0)) := by
    apply Finset.sum_le_sum
    intro ω _
    have h := split_indicator (∏ y, (1 + 8 * ε * signValue ω.2.2.2 * signValue (ω.2.2.1 y)) / 2)
      (g (L.map (fun p => oddPlantedTuple ω.1 ω.2.1 ω.2.2.1 p.1 p.2)))
      (cyclicTrace (oddPlantedTuple ω.1 ω.2.1 ω.2.2.1)) c ε (hw _ _) hε hc ω.2.2.2
    rw [odd_planted_trace n m hm ω.1 ω.2.1 ω.2.2.1] at h
    rw [hans ω.1 ω.2.1 ω.2.2.1] at h ⊢
    rw [odd_planted_trace n m hm ω.1 ω.2.1 ω.2.2.1, ← hN]
    rw [← hN] at h
    exact h
  refine step1.trans ?_
  rw [Finset.sum_add_distrib]
  simp only [Fintype.sum_prod_type]
  set cT : ℝ := (Fintype.card (Fin (m - 1) → Cube n) : ℝ) with hcT
  set cA : ℝ := (Fintype.card (Fin (m - 1) → Cube n → Bool) : ℝ) with hcA
  have hcheb : ∀ (t : Fin (m - 1) → Cube n) (A : Fin (m - 1) → Cube n → Bool),
      ∑ B : Cube n → Bool, ∑ σ : Bool,
        (∏ y, (1 + 8 * ε * signValue σ * signValue (B y)) / 2) *
          (if 2 * ε ≤ |(∑ y, capWeight n y * signValue (B y)) / N -
            8 * ε * signValue σ * c| then (1 : ℝ) else 0) ≤ 2 / 12 := by
    intro t A
    rw [Finset.sum_comm]
    have h12 : 1 / (4 * N * ε ^ 2) ≤ 1 / 12 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have := Finset.sum_le_sum (s := (Finset.univ : Finset Bool)) (fun σ _ =>
      (weighted_biased_chebyshev n (8 * ε) ε (by linarith) h8 hε σ (capWeight n) hwb).trans h12)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool, nsmul_eq_mul] at this
    rw [hcdef]
    linarith
  have hchebSum : ∑ t : Fin (m - 1) → Cube n, ∑ A : Fin (m - 1) → Cube n → Bool,
      ∑ B : Cube n → Bool, ∑ σ : Bool,
        (∏ y, (1 + 8 * ε * signValue σ * signValue (B y)) / 2) *
          (if 2 * ε ≤ |(∑ y, capWeight n y * signValue (B y)) / N -
            8 * ε * signValue σ * c| then (1 : ℝ) else 0) ≤
        cT * (cA * (2 / 12)) := by
    refine (Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun A _ => hcheb t A).trans ?_
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    exact le_refl _
  have htest : ∀ t : Fin (m - 1) → Cube n,
      ∑ A : Fin (m - 1) → Cube n → Bool, ∑ B : Cube n → Bool, ∑ σ : Bool,
        (∏ y, (1 + 8 * ε * signValue σ * signValue (B y)) / 2) *
          (if decide (g (hh (L'.map (fun p => plantedTuple t A B p.1 p.2))) * c < 0) = σ
            then (1 : ℝ) else 0) ≤
        (1 + 8 * ε * Real.sqrt ((((Finset.univ.filter (fun y : Cube n =>
          (⟨2 * m - 1, by omega⟩, y) ∈ L' ∧
          ∀ j : Fin (m - 1), (⟨2 * j.val + 1, by have := j.isLt; omega⟩, y + t j) ∈ L')).card : ℕ) : ℝ))) * cA := by
    intro t
    have := biased_test_bound n m hm (2 * ε) (by linarith) (by linarith) L' t
      (fun a => decide (g (hh a) * c < 0))
    rw [show (4 : ℝ) * (2 * ε) = 8 * ε by ring] at this
    exact this
  have htestSum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (m - 1) → Cube n)))
    (fun t _ => htest t)
  rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum] at htestSum
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at htestSum
  set X : ℝ := ((q : ℝ) / m) ^ m with hX
  have hX0 : 0 ≤ X := by positivity
  have hcs := Real.sum_sqrt_mul_sqrt_le (Finset.univ : Finset (Fin (m - 1) → Cube n))
    (f := fun _ => (1 : ℝ))
    (g := fun t => ((((Finset.univ.filter (fun y : Cube n =>
          (⟨2 * m - 1, by omega⟩, y) ∈ L' ∧
          ∀ j : Fin (m - 1), (⟨2 * j.val + 1, by have := j.isLt; omega⟩, y + t j) ∈ L')).card : ℕ) : ℝ)))
    (fun _ => zero_le_one) (fun t => Nat.cast_nonneg _)
  simp only [Real.sqrt_one, one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one] at hcs
  have hcoll := collision_count_bound n m hm q L' hL'q
  have hsq : Real.sqrt (∑ t : Fin (m - 1) → Cube n, ((((Finset.univ.filter (fun y : Cube n =>
          (⟨2 * m - 1, by omega⟩, y) ∈ L' ∧
          ∀ j : Fin (m - 1), (⟨2 * j.val + 1, by have := j.isLt; omega⟩, y + t j) ∈ L')).card : ℕ) : ℝ)))
      ≤ Real.sqrt X := Real.sqrt_le_sqrt hcoll
  have hcTpos : 0 < cT := by rw [hcT]; exact_mod_cast Fintype.card_pos
  have hcApos : 0 < cA := by rw [hcA]; exact_mod_cast Fintype.card_pos
  have hcTN : cT = N ^ (m - 1) := card_shifts n m
  have hkey : Real.sqrt cT * Real.sqrt X = cT * Real.sqrt (X / N ^ (m - 1)) := by
    rw [← hcTN, Real.sqrt_div' X hcTpos.le]
    have hs := Real.mul_self_sqrt hcTpos.le
    have hspos : 0 < Real.sqrt cT := Real.sqrt_pos.mpr hcTpos
    rw [mul_div_assoc', eq_div_iff hspos.ne']
    linear_combination (Real.sqrt X) * hs
  have hcard : (Fintype.card ((Fin (m - 1) → Cube n) × (Fin (m - 1) → Cube n → Bool)) : ℝ) =
      cT * cA := by rw [Fintype.card_prod]; push_cast; rfl
  rw [hcard]
  have hS0 : 0 ≤ Real.sqrt (X / N ^ (m - 1)) := Real.sqrt_nonneg _
  have hfin : ∑ t : Fin (m - 1) → Cube n, Real.sqrt ((((Finset.univ.filter (fun y : Cube n =>
          (⟨2 * m - 1, by omega⟩, y) ∈ L' ∧
          ∀ j : Fin (m - 1), (⟨2 * j.val + 1, by have := j.isLt; omega⟩, y + t j) ∈ L')).card : ℕ) : ℝ))
      ≤ cT * Real.sqrt (X / N ^ (m - 1)) := by
    rw [← hkey]
    exact hcs.trans (mul_le_mul_of_nonneg_left hsq (Real.sqrt_nonneg _))
  have h4 : 8 * ε * (∑ t : Fin (m - 1) → Cube n, Real.sqrt ((((Finset.univ.filter (fun y : Cube n =>
          (⟨2 * m - 1, by omega⟩, y) ∈ L' ∧
          ∀ j : Fin (m - 1), (⟨2 * j.val + 1, by have := j.isLt; omega⟩, y + t j) ∈ L')).card : ℕ) : ℝ)))
      * cA ≤ 8 * ε * (cT * Real.sqrt (X / N ^ (m - 1))) * cA := by
    apply mul_le_mul_of_nonneg_right _ hcApos.le
    exact mul_le_mul_of_nonneg_left hfin (by linarith)
  rw [← hcT] at htestSum
  nlinarith [hchebSum, htestSum, h4]
