-- Prove2me | Definitions.hex_95.hex_4d.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_IrreducibleKTypes_KIrreducibleExistenceHolds
-- name    : Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_IrreducibleKTypes_KIrreducibleExistenceHolds
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T08:22:45.233137+00:00
-- url     : https://prove2.me/theorems/954d8b71-cb49-5564-bfc2-d6dd6d052a79
-- title:
--   KIrreducible Existence Holds
-- statement:
--   Definitions and structural lemmas for KIrreducible Existence Holds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/HolomorphicDiscreteSeries/HarishChandraDescent/IrreducibleKTypes/KIrreducibleExistenceHolds.lean

import Definitions.hex_15.hex_70.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_HarishChandraDescent_Descent
import Definitions.hex_03.hex_5f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_BochnerInequality_IsKUnitaryOfIsInfUnitary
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
open scoped InnerProductSpace
namespace PositivityTheory.RgHe3
open ReciprocityTheory.ChartRestriction.DS
namespace KIrreducibleExistence
variable {n : ℕ} {M : Type} [NormedAddCommGroup M] [InnerProductSpace ℂ M] {ε : Fin n → Bool}
  {E : Fin n → Fin n → Module.End ℂ M}
end KIrreducibleExistence
end PositivityTheory.RgHe3


