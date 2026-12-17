-- Prove2me | Definitions.hex_e8.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernMatrixLeviFormLogStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernMatrixLeviFormLogStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T07:39:11.509993+00:00
-- url     : https://prove2.me/theorems/e89599df-cc57-54a7-8a1c-6fb5eff351c1
-- title:
--   Chern Matrix Levi Form Log Statement
-- statement:
--   Definitions and structural lemmas for Chern Matrix Levi Form Log Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ChernMatrixLeviFormLogStatement.lean

import Mathlib
import Definitions.hex_84.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernMatrixLeviFormLog
import Mathlib
import Definitions.hex_eb.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotalEqCurve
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


