-- Prove2me | Definitions.hex_ff.hex_72.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_TensVdApply
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_TensVdApply
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T04:46:25.117886+00:00
-- url     : https://prove2.me/theorems/ff72f2c1-337d-4f96-8c94-76ad5d0afadf
-- title:
--   Tens Vd Apply
-- statement:
--   Definitions and structural lemmas for Tens Vd Apply, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/LaplaceOperators/KTypeLemma/TensVdApply.lean

import Definitions.hex_d4.hex_3e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_CompRevRev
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
namespace ReciprocityTheory.ChartRestriction.DS.Lap.LemK.TwistedDualLemmas
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.LemK
variable {n : ℕ}
section Tens
variable {M : Type*} [AddCommGroup M] [Module ℂ M]
def twT (ε : Fin n → Bool) : (Fin n → M) →ₗ[ℂ] (Fin n → M) :=
  LinearMap.pi fun c => sg ε (Fin.rev c) • prj (Fin.rev c)
end Tens
section Wt
end Wt
end ReciprocityTheory.ChartRestriction.DS.Lap.LemK.TwistedDualLemmas


