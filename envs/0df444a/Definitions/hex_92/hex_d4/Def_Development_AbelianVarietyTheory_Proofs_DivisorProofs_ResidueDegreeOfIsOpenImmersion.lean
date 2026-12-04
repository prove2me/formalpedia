-- Prove2me | Definitions.hex_92.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResidueDegreeOfIsOpenImmersion
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResidueDegreeOfIsOpenImmersion
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T09:23:17.664271+00:00
-- url     : https://prove2.me/theorems/92d45630-0fd5-5cdf-9904-b630d845e24c
-- title:
--   Residue Degree Of Is Open Immersion
-- statement:
--   Definitions and structural lemmas for Residue Degree Of Is Open Immersion, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ResidueDegreeOfIsOpenImmersion.lean

import Mathlib
import Definitions.hex_1c.hex_82.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_DegreeAdditiveFrobenius
import Definitions.hex_e3.hex_46.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_FiniteDegreeMorphisms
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
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.QCoh (IsFiniteQC)
open GlobalTheory.VB GlobalTheory.IndefiniteRowSideFullHecke
namespace GlobalTheory.CurveDegreesCompare
section Clauses
variable (k : Type) [Field k] (C : Scheme.{0}) [Algebra k Γ(C, ⊤)] [IsIntegral C]
variable {C}
end Clauses
end GlobalTheory.CurveDegreesCompare


