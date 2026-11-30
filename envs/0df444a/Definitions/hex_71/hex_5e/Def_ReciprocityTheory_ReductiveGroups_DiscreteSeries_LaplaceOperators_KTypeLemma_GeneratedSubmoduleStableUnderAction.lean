-- Prove2me | Definitions.hex_71.hex_5e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_GeneratedSubmoduleStableUnderAction
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_GeneratedSubmoduleStableUnderAction
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T04:53:30.13686+00:00
-- url     : https://prove2.me/theorems/715eb58e-3151-4307-b49d-def902d8ffa7
-- title:
--   Generated Submodule Stable Under Action
-- statement:
--   Definitions and structural lemmas for Generated Submodule Stable Under Action, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/GeneratedSubmoduleStableUnderAction.lean

import Definitions.hex_b0.hex_df.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_QuotientHighestWeightTensorStandard
import Definitions.hex_60.hex_35.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_AevalMemInvariantSubmodule
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Polynomial
namespace ReciprocityTheory.ChartRestriction.DS.Lap.LemK
open ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
section Alg
variable {M : Type*} [AddCommGroup M] [Module ℂ M] {E : Fin n → Fin n → Module.End ℂ M}
end Alg
section Poly
variable {Y : Type*} [AddCommGroup Y] [Module ℂ Y]
end Poly
end ReciprocityTheory.ChartRestriction.DS.Lap.LemK


