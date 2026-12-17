-- Prove2me | Definitions.hex_26.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMixedDiscriminantFunctionalStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMixedDiscriminantFunctionalStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T08:02:47.06901+00:00
-- url     : https://prove2.me/theorems/26608cd1-84f4-5b35-bef2-b36361f43d82
-- title:
--   Exists Mixed Discriminant Functional Statement
-- statement:
--   Definitions and structural lemmas for Exists Mixed Discriminant Functional Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsMixedDiscriminantFunctionalStatement.lean

import Mathlib
import Definitions.hex_f3.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMixedDiscriminantFunctional
import Definitions.hex_37.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseLApply
import Definitions.hex_4c.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjacentPullPull
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Theorems.hex_2e.hex_d4.Thm_ReciprocityTheory_L2DbarEstimates_F_dens

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MeasureTheory Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Points GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.HermFrame GlobalTheory.ArInt GlobalTheory.MixDens GlobalTheory.CovTest
open GlobalTheory.FlagFibre (Low uni dens)
open ReciprocityTheory.L2DbarEstimates (V cHess)
open scoped ContDiff ComplexOrder Classical


