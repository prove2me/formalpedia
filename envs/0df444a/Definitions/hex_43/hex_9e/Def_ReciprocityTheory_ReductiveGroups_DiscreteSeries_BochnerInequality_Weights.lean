-- Prove2me | Definitions.hex_43.hex_9e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_Weights
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_Weights
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-23T00:44:41.388017+00:00
-- url     : https://prove2.me/theorems/439e6d80-32a2-4249-a8b9-071181d1b7f4
-- title:
--   Weights
-- statement:
--   Definitions and structural lemmas for Weights, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/BochnerInequality/Weights.lean

import Definitions.hex_21.hex_69.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_BigRep
import Definitions.hex_a2.hex_e1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_KhwWeightEqOfIrr
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
namespace ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
section AlternatingWeights
variable {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
end AlternatingWeights
section Weights
variable {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℂ M] {ε : Fin n → Bool}
  {E : Fin n → Fin n → Module.End ℂ M} {V : Submodule ℂ M} {Λ : Fin n → ℝ}
end Weights
end ReciprocityTheory.ChartRestriction.DS


