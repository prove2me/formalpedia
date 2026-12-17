-- Prove2me | Definitions.hex_2b.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedFrameParahoricTransition
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedFrameParahoricTransition
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T11:31:37.995638+00:00
-- url     : https://prove2.me/theorems/2b6b3297-46a9-56b7-a20d-0b44eb298630
-- title:
--   Adapted Frame Parahoric Transition
-- statement:
--   Definitions and structural lemmas for Adapted Frame Parahoric Transition, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedFrameParahoricTransition.lean

import Mathlib
import Definitions.hex_d0.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFramePullbackSections
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.VB GlobalTheory.FlagBundle GlobalTheory.ProjVar GlobalTheory.FlagCell GlobalTheory.CovTest GlobalTheory.FlagOverField
open scoped Classical
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.FlagOverField
open GlobalTheory.Cartier
variable {F : Type} [Field F] {Y : Var F}
end GlobalTheory.FlagOverField


