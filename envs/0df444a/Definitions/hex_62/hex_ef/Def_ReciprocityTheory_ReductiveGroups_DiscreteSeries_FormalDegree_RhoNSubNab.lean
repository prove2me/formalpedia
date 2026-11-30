-- Prove2me | Definitions.hex_62.hex_ef.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_RhoNSubNab
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_RhoNSubNab
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T13:28:26.805822+00:00
-- url     : https://prove2.me/theorems/62ef0329-6ba1-5fde-8861-851b54f12235
-- title:
--   Rho NSub Nab
-- statement:
--   Definitions and structural lemmas for Rho NSub Nab, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/RhoNSubNab.lean

import Definitions.hex_c6.hex_39.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_PmatIsHermitian
import Definitions.hex_87.hex_e2.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_Finrank
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
open scoped InnerProductSpace
namespace ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}
def nab (ε : Fin n → Bool) (a b : Fin n) : ℕ := (univ.filter fun c : Fin n => a < c ∧ c < b ∧ ε c ≠ ε a).card
end ReciprocityTheory.ChartRestriction.DS


