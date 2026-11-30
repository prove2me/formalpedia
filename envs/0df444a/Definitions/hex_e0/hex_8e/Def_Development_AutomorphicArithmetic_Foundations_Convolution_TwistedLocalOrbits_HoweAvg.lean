-- Prove2me | Definitions.hex_e0.hex_8e.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_HoweAvg
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_HoweAvg
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T15:13:44.42346+00:00
-- url     : https://prove2.me/theorems/e08e8672-b252-5c0b-8da3-540e44402eda
-- title:
--   Howe Avg
-- statement:
--   Definitions and structural lemmas for Howe Avg, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/TwistedLocalOrbits/HoweAvg.lean

import Definitions.hex_96.hex_d4.Def_Development_AutomorphicArithmetic_Foundations_Convolution_TwistedLocalOrbits_HoweSpace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep MeasureTheory
namespace UpperTheory.ConvolutionTheory.Loc
variable {G V : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [AddCommGroup V] [Module ℂ V]
end UpperTheory.ConvolutionTheory.Loc


