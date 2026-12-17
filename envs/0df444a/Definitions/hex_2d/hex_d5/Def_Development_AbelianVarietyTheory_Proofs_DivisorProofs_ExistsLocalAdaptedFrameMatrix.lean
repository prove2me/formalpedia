-- Prove2me | Definitions.hex_2d.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalAdaptedFrameMatrix
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalAdaptedFrameMatrix
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T11:25:24.516707+00:00
-- url     : https://prove2.me/theorems/2dd5857d-fd80-5fa5-bc04-5d0297cd686a
-- title:
--   Exists Local Adapted Frame Matrix
-- statement:
--   Definitions and structural lemmas for Exists Local Adapted Frame Matrix, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLocalAdaptedFrameMatrix.lean

import Mathlib
import Definitions.hex_d0.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFramePullbackSections
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.VB GlobalTheory.FlagBundle GlobalTheory.ProjVar GlobalTheory.FlagCell GlobalTheory.FlagConnect GlobalTheory.CovTest GlobalTheory.FlagOverField
open GlobalTheory.Cartier
open scoped Classical
open GlobalTheory.Twist (resM resM_resM resM_self resM_smul app_resM)
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.FlagOverField
end GlobalTheory.FlagOverField


