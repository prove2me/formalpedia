-- Prove2me | Definitions.hex_0e.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitStalkTransitionPulledBackFlagFrames
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUnitStalkTransitionPulledBackFlagFrames
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T13:46:05.613326+00:00
-- url     : https://prove2.me/theorems/0e365a1b-bcb7-5d8a-8214-9330d41cc107
-- title:
--   Is Unit Stalk Transition Pulled Back Flag Frames
-- statement:
--   Definitions and structural lemmas for Is Unit Stalk Transition Pulled Back Flag Frames, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsUnitStalkTransitionPulledBackFlagFrames.lean

import Mathlib
import Definitions.hex_73.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsDominantOfSection
import Definitions.hex_34.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapsCompEqOfFunctionFieldMapsAgreeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ZH GlobalTheory.CechPic GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.FlagBundle GlobalTheory.GoodMetric GlobalTheory.FlagPush
open Classical


