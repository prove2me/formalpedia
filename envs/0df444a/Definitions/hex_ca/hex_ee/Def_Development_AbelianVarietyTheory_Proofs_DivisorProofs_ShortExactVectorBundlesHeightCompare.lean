-- Prove2me | Definitions.hex_ca.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShortExactVectorBundlesHeightCompare
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShortExactVectorBundlesHeightCompare
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T10:33:15.194138+00:00
-- url     : https://prove2.me/theorems/caee2a06-ec7d-5f9a-bdd0-335f06898a06
-- title:
--   Short Exact Vector Bundles Height Compare
-- statement:
--   Definitions and structural lemmas for Short Exact Vector Bundles Height Compare, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ShortExactVectorBundlesHeightCompare.lean

import Mathlib
import Definitions.hex_eb.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotalEqCurve
import Definitions.hex_4c.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjacentPullPull
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_05.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernMatrixIsFormStatement
import Definitions.hex_23.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsC1DensityForLinePair
import Definitions.hex_96.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinePairExtensionCosSqBound
import Definitions.hex_8a.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAngleFormReEq
import Definitions.hex_33.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleWeightChartFormsStatement
import Definitions.hex_6d.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubbundleChartFormsExistStatement
import Definitions.hex_b2.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianMixZeroOfRealPartZeroStatement
import Definitions.hex_a3.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarHermitianFormLineFrameBoundStatement
import Definitions.hex_e8.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChernMatrixLeviFormLogStatement
import Definitions.hex_ca.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AngleFormDbarHermitianStatement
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
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.MixDens
open GlobalTheory.Twist (resM)
open GlobalTheory.CurveDens (angleForm IsCosSq)
end GlobalTheory.MixDens


