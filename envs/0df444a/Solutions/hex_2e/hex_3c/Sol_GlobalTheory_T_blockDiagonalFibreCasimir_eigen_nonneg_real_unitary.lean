-- Prove2me | solution 1 for GlobalTheory.T.blockDiagonalFibreCasimir_eigen_nonneg_real_unitary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T10:20:55.533475+00:00
-- url     : https://prove2.me/submissions/e46ed1c5-d487-4f34-9fa1-c63588bf0abd

import Mathlib
import Definitions.hex_69.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockDiagonalFibreCasimirEigenNonnegRealUnitary
import Definitions.hex_b6.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ActAtApply
import Definitions.hex_1d.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockDiagonalFibreCasimirEigenNonnegRealUnitaryStatement
import Theorems.hex_96.hex_32.Thm_GlobalTheory_HoweR_cas_diag_unitOn


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open Formalism.BasicNotions.TH GlobalTheory.FockAlg GlobalTheory.RealLift GlobalTheory.HoweR
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (ι M : Type) [Fintype ι] [DecidableEq ι] [AddCommGroup M] [Module ℂ M] (s : ι → Bool) (F : ι → ι → Module.End ℂ M), ∀ U, UnitOn s F U → (∀ (c : ℂ), ∀ v ∈ U, v ≠ 0 → cas s F v = c • v → c.im = 0 ∧ 0 ≤ c.re) ∧ (U ≠ ⊥ → ∃ (ω : ℝ) (v : M), v ∈ U ∧ v ≠ 0 ∧ cas s F v = (ω : ℂ) • v) := by
  first | exact @GlobalTheory.HoweR.cas_diag_unitOn | exact GlobalTheory.HoweR.cas_diag_unitOn | (intros; apply GlobalTheory.HoweR.cas_diag_unitOn <;> assumption)
end _root_.GlobalTheory.T
