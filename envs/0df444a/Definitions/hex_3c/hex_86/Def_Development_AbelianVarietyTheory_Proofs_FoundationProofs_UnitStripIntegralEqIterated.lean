-- Prove2me | Definitions.hex_3c.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitStripIntegralEqIterated
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitStripIntegralEqIterated
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T15:47:25.747339+00:00
-- url     : https://prove2.me/theorems/3c86e8df-e2a7-49cd-9769-b8ff27abad6a
-- title:
--   Unit Strip Integral Eq Iterated
-- statement:
--   Definitions and structural lemmas for Unit Strip Integral Eq Iterated, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/UnitStripIntegralEqIterated.lean

import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetIPSmulRight
import Definitions.hex_8a.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RepL
import Definitions.hex_c4.hex_0f.Def_CompanionTheory_EightfoldTheory_VariationTheory_AutomorphicForms_Newform
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane Complex MeasureTheory CongruenceSubgroup GlobalTheory.EisM UpperTheory.V.Af Filter Topology
open scoped MatrixGroups Real ComplexConjugate Manifold ModularForm
noncomputable section
namespace GlobalTheory.EisM
def ptXY (p : ℝ × ℝ) : ℍ := ofComplex ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)
end GlobalTheory.EisM
end


