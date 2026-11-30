-- Prove2me | Definitions.hex_1d.hex_0c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_LeftTranslateSet
-- name    : Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_LeftTranslateSet
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T11:14:30.036172+00:00
-- url     : https://prove2.me/theorems/1d0c7922-e94f-46ce-81ab-a5bcd5de23d2
-- title:
--   Left Translate Set
-- statement:
--   Definitions and structural lemmas for Left Translate Set, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/LeftTranslateSet.lean

import Definitions.hex_b0.hex_11.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_PjFdegAllPos
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.LeviCoordinates
open MeasureTheory TopologicalSpace
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma
section General
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
def leftTranslateSet (W : Set G) (x : G) : Set G := (fun z => x⁻¹ * z) ⁻¹' W
end General
end Formalism.MainNotions.LeviCoordinates
end


