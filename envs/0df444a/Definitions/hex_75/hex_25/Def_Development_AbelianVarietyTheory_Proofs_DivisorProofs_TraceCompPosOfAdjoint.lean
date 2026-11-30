-- Prove2me | Definitions.hex_75.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceCompPosOfAdjoint
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceCompPosOfAdjoint
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T23:01:56.100332+00:00
-- url     : https://prove2.me/theorems/7525e849-483d-557b-b85a-ccb96f8666ae
-- title:
--   Trace Comp Pos Of Adjoint
-- statement:
--   Definitions and structural lemmas for Trace Comp Pos Of Adjoint, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TraceCompPosOfAdjoint.lean

import Mathlib
import Definitions.hex_02.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotCompactOfMEqOne
import Definitions.hex_88.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorOrderFaithfulLatticeStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT
open scoped TensorProduct InnerProductSpace
namespace GlobalTheory.UPel.HT
end GlobalTheory.UPel.HT


