-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intake100.P37.normalized_sector_fidelity
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-04T15:16:39.610819+00:00
-- url     : https://prove2.me/submissions/7f195977-72b7-4ccc-95b0-daf0d9b607db

import Definitions.hex_b7.hex_07.Def_QAlgorithms_Papers_Independent_Intake100_P37

noncomputable section

namespace QAlgorithms.Papers.Independent.Intake100.P37

open QAlgorithms

open scoped Matrix ComplexOrder ComplexConjugate Matrix.Norms.L2Operator

attribute [local instance] Classical.propDecidable Classical.decEq

/-- The basis point carrying the `i`-th term of the sector ket. -/
def esPt (A m l : ℕ) (hlA : l ≤ A) (i : Fin (l + 1)) : OscBasis 2 A m :=
  ⟨(![⟨m + l - i, by omega⟩, ⟨i, by omega⟩],
    ⟨![⟨i, by omega⟩, ⟨l - i, by omega⟩, ⟨A - l, by omega⟩], by
      simp [Fin.sum_univ_three]; omega⟩),
   by simp [Fin.sum_univ_two]; omega⟩

lemma esPt_injective (A m l : ℕ) (hlA : l ≤ A) : Function.Injective (esPt A m l hlA) := by
  intro i j h
  have := congrArg (fun p : OscBasis 2 A m => (p.val.1 1).val) h
  simp [esPt] at this
  exact Fin.ext this

lemma ket_esPt (A m l : ℕ) (hlA : l ≤ A) (i : Fin (l + 1)) :
    emissionSectorKet A m l (esPt A m l hlA i) =
      (-1 : ℂ) ^ (i : ℕ) * (Real.sqrt (Nat.choose (m + l - i) m : ℝ) : ℂ) /
        (Real.sqrt (Nat.choose (m + l + 1) l : ℝ) : ℂ) := by
  have hi := i.isLt
  simp only [emissionSectorKet, esPt]
  rw [if_pos]
  · simp
  · simp; omega

lemma ket_eq_zero (A m l : ℕ) (hlA : l ≤ A) (p : OscBasis 2 A m)
    (hp : p ∉ Finset.univ.image (esPt A m l hlA)) : emissionSectorKet A m l p = 0 := by
  simp only [emissionSectorKet]
  rw [if_neg]
  rintro ⟨-, h1, h2, h3, h4⟩
  apply hp
  refine Finset.mem_image.2 ⟨⟨(p.val.1 1).val, by omega⟩, Finset.mem_univ _, ?_⟩
  obtain ⟨⟨ph, ⟨o, ho⟩⟩, hc⟩ := p
  simp only at h1 h2 h3 h4 ⊢
  apply Subtype.ext
  simp only [esPt]
  refine Prod.ext ?_ (Subtype.ext ?_)
  · funext a; fin_cases a <;> apply Fin.ext <;> simp <;> omega
  · funext a; fin_cases a <;> apply Fin.ext <;> simp <;> omega

lemma weighted_sum (A m l : ℕ) (hlA : l ≤ A) (g : OscBasis 2 A m → ℝ) :
    ∑ p : OscBasis 2 A m, Complex.normSq (emissionSectorKet A m l p) * g p =
      ∑ i : Fin (l + 1), (Nat.choose (m + l - i) m : ℝ) / (Nat.choose (m + l + 1) l : ℝ) *
        g (esPt A m l hlA i) := by
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (esPt A m l hlA)))
      (fun p _ hp => by rw [ket_eq_zero A m l hlA p hp]; simp),
    Finset.sum_image (fun i _ j _ h => esPt_injective A m l hlA h)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ket_esPt]
  congr 1
  rw [Complex.normSq_div, Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_ofReal,
    map_pow, Complex.normSq_neg, Complex.normSq_one, one_pow, one_mul,
    Real.mul_self_sqrt (by positivity), Real.mul_self_sqrt (by positivity)]

lemma hockey (m l : ℕ) :
    ∑ i ∈ Finset.range (l + 1), Nat.choose (m + l - i) m = Nat.choose (m + l + 1) l := by
  rw [← Finset.sum_range_reflect,
    Finset.sum_congr rfl (g := fun i => Nat.choose (m + i) m) (fun i hi => by
      have := Finset.mem_range.1 hi; congr 1; omega)]
  induction l with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, show m + (k + 1) + 1 = (m + k + 1) + 1 by ring,
      Nat.choose_succ_succ, show m + (k + 1) = m + k + 1 by ring,
      Nat.choose_symm_of_eq_add (show m + k + 1 = m + (k + 1) by ring)]

lemma norm_one_ket (A m l : ℕ) (hlA : l ≤ A) : IsState (emissionSectorKet A m l) := by
  unfold IsState
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
  simp_rw [← Complex.normSq_eq_norm_sq]
  have h := weighted_sum A m l hlA (fun _ => 1)
  simp only [mul_one] at h
  rw [h, ← Finset.sum_div,
    Fin.sum_univ_eq_sum_range (fun i => (Nat.choose (m + l - i) m : ℝ)) (l + 1)]
  have hC : (0 : ℝ) < (Nat.choose (m + l + 1) l : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  rw [div_eq_one_iff_eq hC.ne']
  exact_mod_cast hockey m l

lemma fid_sum (A m l : ℕ) (hlA : l ≤ A) :
    sectorFidelity A m l =
      (Nat.choose (m + l + 1) l : ℝ)⁻¹ *
        ∑ i ∈ Finset.range (l + 1),
          (Nat.choose (m + l - i) m : ℝ) * ((m + l - i : ℕ) : ℝ) / (m + l) := by
  unfold sectorFidelity
  simp_rw [mul_div_assoc]
  rw [weighted_sum A m l hlA, Finset.mul_sum,
    ← Fin.sum_univ_eq_sum_range (fun i => (Nat.choose (m + l + 1) l : ℝ)⁻¹ *
      ((Nat.choose (m + l - i) m : ℝ) * (((m + l - i : ℕ) : ℝ) / (m + l)))) (l + 1)]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [esPt]
  ring

/-- `(m + 2) Σ_{i ≤ l} binom(m+l−i, m)(m+l−i) = binom(m+l+1, l)(m(m+2) + l(m+1))`. -/
lemma sum_choose_mul_reflect (m l : ℕ) :
    ((m : ℝ) + 2) * ∑ i ∈ Finset.range (l + 1),
        ((m + l - i).choose m : ℝ) * ((m + l - i : ℕ) : ℝ) =
      ((m + l + 1).choose l : ℝ) * ((m : ℝ) * (m + 2) + l * (m + 1)) := by
  rw [← Finset.sum_range_reflect]
  have : ∀ i ∈ Finset.range (l + 1),
      ((m + l - (l + 1 - 1 - i)).choose m : ℝ) * ((m + l - (l + 1 - 1 - i) : ℕ) : ℝ) =
        ((m + i).choose m : ℝ) * ((m + i : ℕ) : ℝ) := by
    intro i hi
    have := Finset.mem_range.1 hi
    rw [show m + l - (l + 1 - 1 - i) = m + i by omega]
  rw [Finset.sum_congr rfl this]
  clear this
  induction l with
  | zero => simp; ring
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    have h1 := Nat.add_one_mul_choose_eq (m + k + 1) k
    have h2 := Nat.choose_succ_right_eq (m + k + 1) k
    have h3 : (m + (k + 1)).choose m = (m + k + 1).choose (k + 1) := by
      rw [show m + (k + 1) = m + k + 1 by ring]
      exact Nat.choose_symm_of_eq_add (by ring)
    rw [show m + (k + 1) + 1 = m + k + 1 + 1 by ring, h3]
    rw [show m + k + 1 - k = m + 1 by omega] at h2
    have h1' : ((m : ℝ) + k + 1 + 1) * ((m + k + 1).choose k : ℝ) =
        ((m + k + 1 + 1).choose (k + 1) : ℝ) * ((k : ℝ) + 1) := by exact_mod_cast h1
    have h2' : ((m + k + 1).choose (k + 1) : ℝ) * ((k : ℝ) + 1) =
        ((m + k + 1).choose k : ℝ) * ((m : ℝ) + 1) := by exact_mod_cast h2
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    push_cast
    apply mul_right_cancel₀ hk.ne'
    linear_combination ((m : ℝ) * (m + 2) + ((k : ℝ) + 1) * (m + 1)) * h1' +
      ((m : ℝ) + 2) * ((m : ℝ) + k + 1) * h2'

lemma fid_closed (A m l : ℕ) (hlA : l ≤ A) (hM : 0 < m + l) :
    sectorFidelity A m l =
      (((m * (m + 2) + l * (m + 1) : ℕ) : ℝ) / ((m + l : ℕ) * (m + 2) : ℝ)) := by
  rw [fid_sum A m l hlA]
  have hpos : (0 : ℝ) < (m : ℝ) + l := by exact_mod_cast hM
  have hC : (0 : ℝ) < ((m + l + 1).choose l : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  have key := sum_choose_mul_reflect m l
  push_cast
  rw [eq_div_iff (by positivity), ← Finset.sum_div]
  field_simp
  linear_combination key

end QAlgorithms.Papers.Independent.Intake100.P37

open QAlgorithms QAlgorithms.Papers.Independent.Intake100.P37 in
theorem solution (A m l : ℕ) (hlA : l ≤ A) (hM : 0 < m + l) :
    IsState (emissionSectorKet A m l) ∧
    sectorFidelity A m l =
      (Nat.choose (m + l + 1) l : ℝ)⁻¹ *
        ∑ i ∈ Finset.range (l + 1),
          (Nat.choose (m + l - i) m : ℝ) * ((m + l - i : ℕ) : ℝ) / (m + l) ∧
    sectorFidelity A m l =
      (((m * (m + 2) + l * (m + 1) : ℕ) : ℝ) / ((m + l : ℕ) * (m + 2) : ℝ)) ∧
    sectorFidelity A m l = benchmark m (m + l) := by
  refine ⟨norm_one_ket A m l hlA, fid_sum A m l hlA, fid_closed A m l hlA hM, ?_⟩
  rw [fid_closed A m l hlA hM, benchmark]
  congr 2
  ring

end
