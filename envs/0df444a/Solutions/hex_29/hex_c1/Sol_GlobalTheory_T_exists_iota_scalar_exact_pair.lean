-- Prove2me | solution 1 for GlobalTheory.T.exists_iota_scalar_exact_pair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:10:27.109804+00:00
-- url     : https://prove2.me/submissions/e05c3fba-da19-4141-b82a-b270975ce546

import Mathlib
import Definitions.hex_6d.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIotaScalarExactPair
import Mathlib
import Definitions.hex_0f.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IotaScalarOne
import Definitions.hex_76.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIotaScalarExactPairStatement
import Theorems.hex_90.hex_45.Thm_GlobalTheory_DetInv_ScalarEx_exists_iotaScalar


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (C : Type) [Field C] (N : ℕ) (α β : Matrix (Fin N) (Fin N) C), α * β = 0 → β * α = 0 → (∀ x, α *ᵥ x = 0 → ∃ y, x = β *ᵥ y) → ∃ lam : C, lam ≠ 0 ∧ IotaScalar α β β.rank lam := by
  first | exact @GlobalTheory.DetInv.ScalarEx.exists_iotaScalar | exact GlobalTheory.DetInv.ScalarEx.exists_iotaScalar | (intros; apply GlobalTheory.DetInv.ScalarEx.exists_iotaScalar <;> assumption)
end _root_.GlobalTheory.T
