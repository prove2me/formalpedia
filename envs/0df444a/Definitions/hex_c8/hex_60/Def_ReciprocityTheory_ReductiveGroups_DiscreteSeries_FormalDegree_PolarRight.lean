-- Prove2me | Definitions.hex_c8.hex_60.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_PolarRight
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_PolarRight
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T15:55:44.102124+00:00
-- url     : https://prove2.me/theorems/c860f835-e401-5306-bca3-c653209f3315
-- title:
--   Polar Right
-- statement:
--   Definitions and structural lemmas for Polar Right, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/FormalDegree/PolarRight.lean

import Definitions.hex_15.hex_11.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_CorePInvInUJ
import Definitions.hex_a7.hex_85.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_IntMuCD
import Definitions.hex_94.hex_ba.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_KSchur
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
def rmulPR (G : Matrix (Fin n) (Fin n) ℂ) (A : Fin n → Fin n → ℂ) : Fin n → Fin n → ℂ :=
  (Matrix.of A : Matrix (Fin n) (Fin n) ℂ) * G
def polarPR {ε : Fin n → Bool} (kz : KG ε × (PCoord ε → ℂ)) : Fin n → Fin n → ℂ := polarM kz
end ReciprocityTheory.ChartRestriction.DS


