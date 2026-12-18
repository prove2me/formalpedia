-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakenext100.P12.atomic_mod_four_QND
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-18T11:35:11.486376+00:00
-- url     : https://prove2.me/submissions/39ee3d77-0faf-4338-a79a-ec597ec986b4

import Definitions.hex_98.hex_19.Def_QAlgorithms_Papers_Independent_Intakenext100_P12
noncomputable section

open scoped BigOperators

open MeasureTheory Matrix ComplexConjugate

open QAlgorithms.Papers.Independent.Dependency50.P10 (Phase sigma)

open QAlgorithms
open QAlgorithms.Papers.Independent.Intakenext100.P12


namespace AtomProof
open Real
lemma phase (k : ℕ) (r : ℕ) (hr : k % 4 = r) :
    cisPhase (-π * k / 4) = cisPhase (π * k / 4) * cisPhase (-π * r / 2) := by
  have he : (k:ℝ) = r + 4 * ((k/4:ℕ):ℝ) := by
    exact_mod_cast (by omega : k = r + 4 * (k / 4))
  have eq : -π * k / 4 = π * k / 4 + -π * r / 2 + 2 * π * ((-((k/4:ℕ):ℤ)):ℝ) := by
    rw [Int.cast_natCast,he]
    ring
  have one : cisPhase (2 * π * ((-((k/4:ℕ):ℤ)):ℝ)) = 1 := by
    rw [cisPhase,Complex.exp_eq_one_iff]
    refine ⟨-((k/4:ℕ):ℤ),?_⟩
    push_cast
    ring
  rw [eq,show ∀ x y, cisPhase (x+y) = cisPhase x * cisPhase y from
    fun x y => by simp [cisPhase,mul_add,Complex.exp_add],one,mul_one]
  simp [cisPhase,mul_add,Complex.exp_add]

lemma branch (psi : ℕ → ℂ) (heven : ∀ k : ℕ, k % 2 = 1 → psi k = 0) (b : Bool) (k : ℕ) :
    atomBranch b psi k = cisPhase (π * k / 4) * numberSector (if b then 2 else 0) psi k := by
  by_cases h : k % 2 = 1
  · simp [atomBranch,numberSector,heven k h]
  rcases (by omega : k % 4 = 0 ∨ k % 4 = 2) with hk|hk
  · have hh := phase k 0 hk
    rw [show cisPhase (-π * (↑(0:ℕ)) / 2) = 1 by simp [cisPhase]] at hh
    rw [atomBranch,hh]
    cases b <;> simp only [numberSector,hk,Bool.false_eq_true,↓reduceIte] <;> norm_num
  · have hh := phase k 2 hk
    have m : cisPhase (-π * (↑(2:ℕ)) / 2) = -1 := by
      rw [cisPhase,show -π * (↑(2:ℕ)) / 2 = -π by norm_num; ring]
      rw [Complex.ofReal_neg,mul_neg,Complex.exp_neg,mul_comm,Complex.exp_pi_mul_I]; simp
    rw [m] at hh
    rw [atomBranch,hh]
    cases b <;> simp only [numberSector,hk,Bool.false_eq_true,↓reduceIte] <;> norm_num

end AtomProof

theorem solution (lambda : ℝ) (hl : 0 < lambda) (psi : ℕ → ℂ)
    (hnorm : HasSum (fun k => ‖psi k‖ ^ 2) 1)
    (heven : ∀ k, k % 2 = 1 → psi k = 0) :
    (∀ k atom, atomEvolution lambda (Real.pi / (4 * lambda))
      (fun ka => psi ka.1 / (Real.sqrt 2 : ℂ)) k atom =
      cisPhase ((if atom then -1 else 1) * Real.pi * k / 4) * psi k / (Real.sqrt 2 : ℂ)) ∧
    (∀ b k, atomBranch b psi k =
      cisPhase (Real.pi * k / 4) * numberSector (if b then 2 else 0) psi k) ∧
    (∀ b k, ‖atomBranch b psi k‖ ^ 2 = ‖numberSector (if b then 2 else 0) psi k‖ ^ 2) ∧
    (∑' k, ‖atomBranch false psi k‖ ^ 2) + (∑' k, ‖atomBranch true psi k‖ ^ 2) = 1 ∧
    (∀ b k, atomBranch (!b) (atomBranch b psi) k = 0) := by
  have hb := AtomProof.branch psi heven
  have hn (b : Bool) (k : ℕ) : ‖atomBranch b psi k‖ ^ 2 =
      ‖numberSector (if b then 2 else 0) psi k‖ ^ 2 := by
    rw [hb,norm_mul]
    simp [cisPhase,Complex.norm_exp]
  refine ⟨?_,hb,hn,?_,?_⟩
  · intro k atom
    unfold atomEvolution
    rw [show -lambda * (Real.pi / (4 * lambda)) * k * (if atom then (1:ℝ) else -1) =
      (if atom then -1 else 1) * Real.pi * k / 4 by
        cases atom <;> simp <;> field_simp]
    ring
  · have hs (b : Bool) : Summable (fun k => ‖atomBranch b psi k‖ ^ 2) :=
       by
        refine Summable.of_nonneg_of_le (fun k => sq_nonneg _) ?_ hnorm.summable
        intro k
        rw [hn,numberSector]
        by_cases ht : k % 4 = (if b then 2 else 0)
        · rw [if_pos ht]
        · rw [if_neg ht,norm_zero]; simp
    rw [← (hs false).tsum_add (hs true),← hnorm.tsum_eq]
    apply tsum_congr
    intro k
    rcases (by omega : k % 4 = 0 ∨ k % 4 = 2 ∨ k % 2 = 1) with h|h|h
    · simp [hn,numberSector,h]
    · simp [hn,numberSector,h]
    · simp [hn,numberSector,heven k h]
  · intro b k
    rw [AtomProof.branch (atomBranch b psi) (fun j hj => by simp [atomBranch,heven j hj])]
    cases b <;> simp [numberSector,hb] <;> intros <;> omega

end
