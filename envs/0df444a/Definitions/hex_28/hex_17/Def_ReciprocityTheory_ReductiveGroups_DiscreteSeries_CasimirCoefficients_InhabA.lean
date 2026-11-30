-- Prove2me | Definitions.hex_28.hex_17.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_InhabA
-- name    : ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_InhabA
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-23T01:03:49.467959+00:00
-- url     : https://prove2.me/theorems/28171921-0844-4d03-9d99-06e1d197008e
-- title:
--   Inhab A
-- statement:
--   Definitions and structural lemmas for Inhab A, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/ReductiveGroups/DiscreteSeries/CasimirCoefficients/InhabA.lean

import Definitions.hex_5a.hex_f9.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_CasimirCoefficients_IsClosedKset
import Definitions.hex_9c.hex_66.Def_Lemmata_MovedPointExistence_ExistsMoved
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
namespace ReciprocityTheory.ChartRestriction.DS.S7.InhabA
open ReciprocityTheory.ChartRestriction.DS
section DetDeriv
open NormedSpace
variable {ι : Type} [Fintype ι] [DecidableEq ι]
end DetDeriv
variable {m : ℕ}
end ReciprocityTheory.ChartRestriction.DS.S7.InhabA


