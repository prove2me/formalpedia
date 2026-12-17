-- Prove2me | Definitions.hex_ec.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAffineNhdsAvoidingImagesOfSpecializationsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAffineNhdsAvoidingImagesOfSpecializationsStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T00:23:03.258814+00:00
-- url     : https://prove2.me/theorems/ec309716-ccfe-559d-9c90-8baf194cdff8
-- title:
--   Exists Affine Nhds Avoiding Images Of Specializations Statement
-- statement:
--   Definitions and structural lemmas for Exists Affine Nhds Avoiding Images Of Specializations Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAffineNhdsAvoidingImagesOfSpecializationsStatement.lean

import Mathlib
import Definitions.hex_a6.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAffineNhdsAvoidingImagesOfSpecializations
import Definitions.hex_12.hex_0a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentreAtOfIsAt
import Definitions.hex_d8.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLogMult
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open GlobalTheory GlobalTheory.CechPic GlobalTheory.Cartier GlobalTheory.TopForm GlobalTheory.QCoh GlobalTheory.Discrepancy GlobalTheory.PairStep


