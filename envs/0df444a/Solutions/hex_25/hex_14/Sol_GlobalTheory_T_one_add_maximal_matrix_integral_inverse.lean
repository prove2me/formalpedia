-- Prove2me | solution 1 for GlobalTheory.T.one_add_maximal_matrix_integral_inverse
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:34:23.29908+00:00
-- url     : https://prove2.me/submissions/e22e5d14-da14-432a-b29a-bbc02488b35c

import Mathlib
import Definitions.hex_c5.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_OneAddMaximalMatrixIntegralInverse
import Mathlib
import Definitions.hex_1e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SelfDualOne
import Definitions.hex_83.hex_93.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LatticeModelVacuumTranslateClassesIndependent
import Definitions.hex_a0.hex_da.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_Gam0
import Definitions.hex_09.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_OneAddMaximalMatrixIntegralInverseStatement
import Theorems.hex_79.hex_84.Thm_GlobalTheory_Hk3_one_add_maximal_inv_int
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
set_option maxHeartbeats 1000000
theorem solution : ∀ (L : Type) [Field L] [Valued L (WithZero (Multiplicative ℤ))] (n : ℕ) (X : Matrix (Fin n) (Fin n) L), (∀ i j, Valued.v (X i j) < 1) →
  ∃ k : GL (Fin n) L, (k : Matrix (Fin n) (Fin n) L) = 1 + X ∧ ∀ i j, ((k⁻¹ : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) i j ∈ Formalism.UG.intL L := by
  first | exact @GlobalTheory.Hk3.one_add_maximal_inv_int | exact GlobalTheory.Hk3.one_add_maximal_inv_int | (intros; apply GlobalTheory.Hk3.one_add_maximal_inv_int <;> assumption)
