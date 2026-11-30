-- Prove2me | Definitions.hex_f3.hex_67.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_PvsDimYPos
-- name    : Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_PvsDimYPos
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T11:22:11.155987+00:00
-- url     : https://prove2.me/theorems/f3677753-14e1-50fa-8984-17355bab165a
-- title:
--   Pvs Dim YPos
-- statement:
--   Definitions and structural lemmas for Pvs Dim YPos, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/PvsDimYPos.lean

import Definitions.hex_a6.hex_03.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_WeightedPrimeSumBound
import Definitions.hex_4b.hex_f2.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_QuotientParamNonneg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module
namespace Formalism.MainNotions.Gaps.EtaleWeightGaps
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
end Formalism.MainNotions.Gaps.EtaleWeightGaps


