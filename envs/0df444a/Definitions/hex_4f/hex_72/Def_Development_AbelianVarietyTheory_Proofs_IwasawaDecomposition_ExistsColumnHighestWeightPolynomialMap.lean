-- Prove2me | Definitions.hex_4f.hex_72.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsColumnHighestWeightPolynomialMap
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsColumnHighestWeightPolynomialMap
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T18:29:05.816045+00:00
-- url     : https://prove2.me/theorems/4f723eff-1dc1-52e4-b5f9-9cc6601ce736
-- title:
--   Exists Column Highest Weight Polynomial Map
-- statement:
--   Definitions and structural lemmas for Exists Column Highest Weight Polynomial Map, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsColumnHighestWeightPolynomialMap.lean

import Mathlib
import Definitions.hex_96.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ColLieApply
import Definitions.hex_4d.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ColLieOperatorEqSumColUnitaryActionBddDegreeStatement
import Definitions.hex_0f.hex_62.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsJointIntEigenvectorOfStable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
namespace GlobalTheory.DefLift
namespace ColHigh
variable {ι : Type} {m n : ℕ}
def der (m : ℕ) (τ : ι) (k l : Fin n) : Derivation ℂ (Pol ι m n) (Pol ι m n) :=
  ∑ i : Fin m, (X (τ, i, k) : Pol ι m n) • pderiv (τ, i, l)
end ColHigh
end GlobalTheory.DefLift
end


