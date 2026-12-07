-- Prove2me | solution 2 for PI.TrDualLocW.mem_S
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:52:55.41394+00:00
-- url     : https://prove2.me/submissions/1611d05c-c331-4a07-b5ce-180b546f193f

import Mathlib
import Definitions.hex_62.hex_5a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TraceDualLocal_IsIntegralOfTmulMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.TrDualLocW
open NumberField
open scoped TensorProduct
variable (K : Type) [Field K] [NumberField K] (ℓ : ℕ) [Fact ℓ.Prime]
variable {K ℓ}
variable (K ℓ)
variable {K ℓ}
theorem solution {x : ℚ_[ℓ] ⊗[ℚ] K} : x ∈ S K ℓ ↔ ∀ i, (BA K ℓ).repr x i ∈ PadicInt.subring ℓ := by 
  exact Iff.rfl
