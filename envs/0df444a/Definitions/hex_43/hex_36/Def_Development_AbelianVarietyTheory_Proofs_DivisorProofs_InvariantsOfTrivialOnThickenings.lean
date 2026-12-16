-- Prove2me | Definitions.hex_43.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantsOfTrivialOnThickenings
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantsOfTrivialOnThickenings
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T07:52:16.349189+00:00
-- url     : https://prove2.me/theorems/43362ad7-9ac3-511c-a93f-1aa49ddbd64c
-- title:
--   Invariants Of Trivial On Thickenings
-- statement:
--   Definitions and structural lemmas for Invariants Of Trivial On Thickenings, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InvariantsOfTrivialOnThickenings.lean

import Mathlib
import Definitions.hex_eb.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiCompact
import Definitions.hex_e1.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteTypeInvariantsFiniteGroupAndFiniteStatement
import Definitions.hex_81.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitApproximationAdicCompletionStatement
import Definitions.hex_bc.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompletionGaloisInvariantsAgreeModMaxIdealPowStatement
import Definitions.hex_ba.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorQuotientOntoAndInjectiveModIdealPowStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
namespace GlobalTheory.InvAlg
end GlobalTheory.InvAlg


