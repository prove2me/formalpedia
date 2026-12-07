-- Prove2me | solution 2 for PI.AprimeInfW.of_cpx_reim
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:18:03.746882+00:00
-- url     : https://prove2.me/submissions/cc225553-78ed-4407-8f77-457b98666204

import Mathlib
import Definitions.hex_79.hex_f2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_NormInvSqrtTwoSq
import Definitions.hex_7f.hex_ac.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PjRows
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.AprimeInfW
open MeasureTheory Matrix
variable {n k m : ℕ} (S : Finset (Fin n)) (eS : Fin k ≃ {i // i ∈ S}) (eU : Fin m ≃ {i // i ∉ S})
theorem solution {a b : ℕ} (X : Matrix (Fin a) (Fin b) ℂ) : Matrix.of (cpx (reim X)) = X := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
