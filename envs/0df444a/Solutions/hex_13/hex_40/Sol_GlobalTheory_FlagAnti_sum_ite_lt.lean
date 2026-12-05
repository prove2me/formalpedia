-- Prove2me | solution 1 for GlobalTheory.FlagAnti.sum_ite_lt
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T07:14:56.146163+00:00
-- url     : https://prove2.me/submissions/d0ffb2af-1ad4-4b78-8419-2c4e39ba4929

import Mathlib
import Definitions.hex_b1.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperFact
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSqColGrLineOfOrthogonal
import Definitions.hex_71.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RenameSwapAtMonomial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.FlagPoly Formalism.DegreeFormula
open GlobalTheory GlobalTheory.FlagAnti
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}
open GlobalTheory.FlagForm
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}
theorem solution (N : ℕ) : ∑ a : Fin N, ∑ b : Fin N, (if a < b then 1 else 0 : ℕ) = N * (N - 1) / 2 := by
  rw [Finset.sum_comm]
  have e (b : Fin N) : ∑ a : Fin N, (if a < b then 1 else 0 : ℕ) = b := by
    rw [Finset.sum_boole, Nat.cast_id, ← Fin.card_Iio b]
    congr 1
    ext a
    simp
  simp only [e]
  rw [Fin.sum_univ_eq_sum_range (fun i => i) N, Finset.sum_range_id]
