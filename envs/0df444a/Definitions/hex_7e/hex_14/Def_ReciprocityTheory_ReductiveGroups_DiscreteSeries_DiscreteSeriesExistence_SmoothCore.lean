-- Prove2me | Definitions.hex_7e.hex_14.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SmoothCore
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SmoothCore
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T04:51:54.025052+00:00
-- url     : https://prove2.me/theorems/7e1421f3-55f3-5caf-bf6c-a3b162611fbc
-- title:
--   Smooth Core
-- statement:
--   Definitions and structural lemmas for Smooth Core, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/DiscreteSeriesExistence/SmoothCore.lean

import Definitions.hex_ef.hex_72.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SmoothDefs
import Definitions.hex_89.hex_a9.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_VectorComplexifiedDerivativeCommutator
import Definitions.hex_3a.hex_13.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_LieOperatorConjHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix Filter Topology
open scoped ContDiff
namespace ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
section Alg
variable {ε : Fin n → Bool}
end Alg
section Calc
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {ε : Fin n → Bool} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
end Calc
section Orbit
variable {ε : Fin n → Bool} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
end Orbit
end ReciprocityTheory.ChartRestriction.DS


