-- Prove2me | Definitions.hex_5e.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRootDivisorsOfFrameBundle
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRootDivisorsOfFrameBundle
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T11:32:41.367717+00:00
-- url     : https://prove2.me/theorems/5ed21c24-92cb-555d-9644-4cee12c2129f
-- title:
--   Exists Root Divisors Of Frame Bundle
-- statement:
--   Definitions and structural lemmas for Exists Root Divisors Of Frame Bundle, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRootDivisorsOfFrameBundle.lean

import Mathlib
import Definitions.hex_d0.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFramePullbackSections
import Theorems.hex_a9.hex_ff.Thm_GlobalTheory_FlagMod_resG_resG
import Theorems.hex_d2.hex_ed.Thm_GlobalTheory_KS_VertReg_resG_resG
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_58.hex_00.Thm_GlobalTheory_resG_resG

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.VB GlobalTheory.FlagBundle GlobalTheory.ProjVar GlobalTheory.FlagCell GlobalTheory.FlagConnect GlobalTheory.CovTest GlobalTheory.FlagOverField
open scoped Classical
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.FlagOverField
open GlobalTheory.Cartier
open GlobalTheory.Twist (resM resM_resM resM_self resM_smul app_resM)
open GlobalTheory.LB (resG_resG)
end GlobalTheory.FlagOverField


