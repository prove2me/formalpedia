-- Prove2me | solution 1 for CVQKD.Invariant.eval_pairRetraction
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:21:09.612684+00:00
-- url     : https://prove2.me/submissions/577e8c03-aba3-4c09-b589-44f47c5b0a2a

import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_c8.hex_e1.Def_CVQKD_Invariant_Complexification
import Definitions.hex_55.hex_df.Def_CVQKD_Invariant_Configurations
import Definitions.hex_62.hex_0d.Def_CVQKD_Invariant_PairAlgebra

noncomputable section

section
set_option backward.isDefEq.respectTransparency false

open scoped BigOperators ComplexConjugate Classical
namespace CVQKD.Invariant
open CVQKD.Fock CVQKD.Resolution MvPolynomial Matrix

private theorem canonicalColumns_mul (n : ℕ) (M : Matrix (Fin 2) (Fin 2) ℂ)
    (r : Fin n) (j : Fin 2) :
    (canonicalColumns n * M) r j = if h : r.val < 2 then M ⟨r.val,h⟩ j else 0 := by
  by_cases hr : r.val < 2
  · simp only [Matrix.mul_apply, canonicalColumns, ite_mul, one_mul, zero_mul, dif_pos hr]
    rw [Finset.sum_eq_single (⟨r.val,hr⟩ : Fin 2)]
    · simp
    · intro i _ hi
      simp only [ite_eq_right_iff]
      intro h
      exact (hi (Fin.ext h.symm)).elim
    · simp
  · rw [dif_neg hr]
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro i _
    have hri : r.val ≠ i.val := by omega
    simp [canonicalColumns, hri]
end CVQKD.Invariant
end

set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate Classical
open CVQKD
open CVQKD.Invariant
open CVQKD.Fock CVQKD.Resolution MvPolynomial Matrix

theorem solution (n : ℕ) (M : Matrix (Fin 2) (Fin 2) ℂ)
    (p : MvPolynomial (PhysicalModes n) ℂ) :
    eval (fun ij => M ij.1 ij.2) (pairRetraction n p) =
      eval (configuration n (canonicalColumns n) (canonicalColumns n * M)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [pairRetraction]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p m hp =>
    simp only [map_mul, hp]
    congr 1
    cases m with
    | inl ri => simp [pairRetraction, configuration, canonicalColumns, apply_ite]
    | inr rj => simp +contextual [pairRetraction, configuration, canonicalColumns_mul, apply_dite]
