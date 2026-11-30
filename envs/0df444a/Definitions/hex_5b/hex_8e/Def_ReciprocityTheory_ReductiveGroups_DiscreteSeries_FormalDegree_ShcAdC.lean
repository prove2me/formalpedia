-- Prove2me | Definitions.hex_5b.hex_8e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_ShcAdC
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_ShcAdC
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T04:30:34.800975+00:00
-- url     : https://prove2.me/theorems/5b8eda18-7c91-4441-ab2b-7b626119ffde
-- title:
--   Shc Ad C
-- statement:
--   Definitions and structural lemmas for Shc Ad C, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/ShcAdC.lean

import Definitions.hex_ab.hex_92.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HasDerivAtMexpCommAddBracket
import Definitions.hex_29.hex_e0.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_DetPbC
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
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
def shcAdC {ε : Fin n → Bool} (y : PCoord ε → ℂ) (w : PCoord ε → ℂ) : PCoord ε → ℂ :=
  fun ab => shcAd y (pmat w) ab.1.1 ab.1.2
end ReciprocityTheory.ChartRestriction.DS


