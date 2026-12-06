-- Prove2me | Definitions.hex_f2.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedSecondIsometricO1
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedSecondIsometricO1
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T05:05:54.121941+00:00
-- url     : https://prove2.me/theorems/f257bb53-aae3-592e-aaa2-2dd410094f26
-- title:
--   Graded Second Isometric O1
-- statement:
--   Definitions and structural lemmas for Graded Second Isometric O1, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GradedSecondIsometricO1.lean

import Mathlib
import Definitions.hex_09.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TautologicalInnerProductLift
import Definitions.hex_95.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemSmallSecTrivShift
import Theorems.hex_9f.hex_c0.Thm_GlobalTheory_Cartier_resG_self
import Theorems.hex_58.hex_00.Thm_GlobalTheory_resG_resG

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.HermFrame GlobalTheory.ProjSpace GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.ChartGlue GlobalTheory.Points
open GlobalTheory.LB (resG_resG resG_self toMod)
open GlobalTheory.Twist (resM)
namespace GlobalTheory.TautFlag
variable {σ : ℤ →+* ℂ}
end GlobalTheory.TautFlag


