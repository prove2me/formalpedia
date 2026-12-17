-- Prove2me | Definitions.hex_76.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedArchRestrictedEqZeroOfNoComplexPointsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedArchRestrictedEqZeroOfNoComplexPointsStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T09:18:51.430486+00:00
-- url     : https://prove2.me/theorems/76874b41-8078-5fa1-b4de-a4d659557738
-- title:
--   Mixed Arch Restricted Eq Zero Of No Complex Points Statement
-- statement:
--   Definitions and structural lemmas for Mixed Arch Restricted Eq Zero Of No Complex Points Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MixedArchRestrictedEqZeroOfNoComplexPointsStatement.lean

import Mathlib
import Definitions.hex_97.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedArchRestrictedEqZeroOfNoComplexPoints
import Definitions.hex_81.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAmbOfIsArithVar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.ArInt GlobalTheory.MixHt


