-- Prove2me | Definitions.hex_82.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ProjZeroPullbackNeZero
-- name    : Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ProjZeroPullbackNeZero
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T16:06:24.818928+00:00
-- url     : https://prove2.me/theorems/82a08a3e-b205-53e1-8cd4-b185ef68dfe2
-- title:
--   Proj Zero Pullback Ne Zero
-- statement:
--   Definitions and structural lemmas for Proj Zero Pullback Ne Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ProjZeroPullbackNeZero.lean

import Mathlib
import Definitions.hex_16.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_BaseFacts
import Definitions.hex_3c.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_IsAffineSplitTorusLeft
import Definitions.hex_08.hex_41.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_CompanionTheory
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_38.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsThetaPtOverOfSubsingleton
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Out GlobalTheory.ZH Classical
namespace GlobalTheory.ThetaInvPart
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {S : ThetaSys o Ω}
end GlobalTheory.ThetaInvPart
namespace GlobalTheory
open ThetaInvPart
end GlobalTheory


