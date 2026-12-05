-- Prove2me | solution 1 for GlobalTheory.LeviFactor.Model.neg_mem_generalLinearPart_unitary_one_one
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:18:01.975284+00:00
-- url     : https://prove2.me/submissions/24680d1d-f832-48a6-831c-d7a8e3eb21a1

import Mathlib
import Definitions.hex_2b.hex_33.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_UPartBot
import Definitions.hex_bd.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_NegNotMemSpecialLinearPartUnitaryOneOne
import Theorems.hex_d9.hex_33.Thm_GlobalTheory_LeviFactor_Model_neg_mem_glPart_iff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagLeviGroup GlobalTheory.RealInd GlobalTheory.FlagMeas.Model
open GlobalTheory GlobalTheory.LeviFactor GlobalTheory.LeviFactor.Model
variable {n a : ℕ} {ε : Fin n → Bool} {j : Fin a → ℕ} {W : Flag n a}
theorem solution : neg e2 ∈ glPart e2 W2 := by
  exact neg_mem_glPart_iff.2 fun y hy => by
    have h := hy ![1, 1] (Submodule.subset_span rfl)
    simp [Jm, e2, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.diagonal] at h
    refine Submodule.mem_span_singleton.2 ⟨y 0, ?_⟩
    ext i
    fin_cases i
    · simp
    · simp; linear_combination h
