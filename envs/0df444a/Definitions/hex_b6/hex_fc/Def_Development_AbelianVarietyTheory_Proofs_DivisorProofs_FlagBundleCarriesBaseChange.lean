-- Prove2me | Definitions.hex_b6.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleCarriesBaseChange
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagBundleCarriesBaseChange
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T09:41:12.883522+00:00
-- url     : https://prove2.me/theorems/b6fc2082-4ea5-503e-9f2a-7c01624a7171
-- title:
--   Flag Bundle Carries Base Change
-- statement:
--   Definitions and structural lemmas for Flag Bundle Carries Base Change, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlagBundleCarriesBaseChange.lean

import Mathlib
import Definitions.hex_eb.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TotalEqCurve
import Definitions.hex_4c.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjacentPullPull
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_45.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniREqUni
import Definitions.hex_00.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFlagBundleIff
import Definitions.hex_2b.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagLocallyAdaptedAffineFrame
import Definitions.hex_81.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnipotentTriangularFactorStatement
import Definitions.hex_98.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeadingMinorsUnipotentMulStatement
import Definitions.hex_e5.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CarriedFlagTriangularFrameStatement
import Definitions.hex_3c.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagFramesTriangularChangeStatement
import Definitions.hex_37.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TriangularChangeSpansFlagStatement
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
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
open GlobalTheory.FlagCell GlobalTheory.FlagConnect
set_option autoImplicit false
noncomputable section
open GlobalTheory.Twist (resM resM_resM resM_self resM_smul app_resM)
namespace GlobalTheory.FlagCell.CellOpen
end GlobalTheory.FlagCell.CellOpen
namespace GlobalTheory.FlagCell.CellOpen
end GlobalTheory.FlagCell.CellOpen


