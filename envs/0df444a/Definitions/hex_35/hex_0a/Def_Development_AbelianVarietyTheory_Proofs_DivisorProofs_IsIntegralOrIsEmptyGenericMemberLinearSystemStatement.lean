-- Prove2me | Definitions.hex_35.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralOrIsEmptyGenericMemberLinearSystemStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralOrIsEmptyGenericMemberLinearSystemStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T20:32:29.406134+00:00
-- url     : https://prove2.me/theorems/350a767a-71da-5f3a-9abb-cdeb2a7f9b95
-- title:
--   Is Integral Or Is Empty Generic Member Linear System Statement
-- statement:
--   Definitions and structural lemmas for Is Integral Or Is Empty Generic Member Linear System Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIntegralOrIsEmptyGenericMemberLinearSystemStatement.lean

import Mathlib
import Definitions.hex_10.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralOrIsEmptyGenericMemberLinearSystem
import Definitions.hex_dd.hex_e0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsAlgClosedBaseChange_f3cff642965d7767
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.CechPic
open GlobalTheory.ThickeningDetermines (secIdeal)
open scoped TensorProduct


