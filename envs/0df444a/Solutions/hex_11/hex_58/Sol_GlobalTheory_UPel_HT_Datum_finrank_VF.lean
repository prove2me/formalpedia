-- Prove2me | solution 1 for GlobalTheory.UPel.HT.Datum.finrank_VF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T23:07:09.462723+00:00
-- url     : https://prove2.me/submissions/65855a5a-1c87-461e-a5c4-a3bdd5d64896

import Mathlib
import Definitions.hex_31.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemUQptsStarCIff
import Definitions.hex_7c.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSplittingFw

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open scoped TensorProduct
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.HT
variable {p : ℕ} [Fact p.Prime] (D : Datum p)
namespace GlobalTheory.UPel.HT
namespace Datum
theorem _root_.solution : Module.finrank D.F D.VF = D.m * D.n := by
  have h1 : Module.finrank ℚ D.VF = D.m * D.n * Module.finrank ℚ D.F := by
    haveI := D.freeLa; haveI := D.finLa
    show Module.finrank ℚ (ℚ ⊗[ℤ] D.La) = _
    rw [Module.finrank_baseChange, D.rankLa]
  haveI : FiniteDimensional ℚ D.VF := D.finVQ
  haveI : FiniteDimensional D.F D.VF := Module.Finite.of_restrictScalars_finite ℚ D.F D.VF
  rw [← Module.finrank_mul_finrank ℚ D.F D.VF, mul_comm] at h1
  exact Nat.eq_of_mul_eq_mul_right Module.finrank_pos h1
end Datum
end GlobalTheory.UPel.HT
