-- Prove2me | Definitions.hex_87.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumSecondChernHodgeVanishes
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumSecondChernHodgeVanishes
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T14:50:39.763635+00:00
-- url     : https://prove2.me/theorems/87027412-1f71-57fb-92c5-cbeb0b4426cd
-- title:
--   Sum Second Chern Hodge Vanishes
-- statement:
--   Definitions and structural lemmas for Sum Second Chern Hodge Vanishes, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumSecondChernHodgeVanishes.lean

import Mathlib
import Definitions.hex_51.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondChernDensity
import Definitions.hex_cc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_L2DbarLocalChartEstimate
import Definitions.hex_18.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ToroidalBoundaryMetricData
import Definitions.hex_e7.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsLinearEquivLift
import Definitions.hex_77.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdcExtensionTraceChernForms
import Definitions.hex_bb.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockModelPosFrameBound
import Definitions.hex_9e.hex_c0.Def_Development_AbelianVarietyTheory_BlockTheory_PoincareCuspForms_PluriharmonicHolomorphic
import Definitions.hex_ae.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChTwoInvOfIsSymm
import Definitions.hex_6c.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockCurvaturePeriodFormulaStatement
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MeasureTheory Matrix NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Points GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.HermFrame GlobalTheory.ArInt GlobalTheory.CovTest GlobalTheory.VdmRec GlobalTheory.ArchLim
open GlobalTheory.MixDens (part IsDens chernMat emb)
open GlobalTheory.FlagFibre (Low uni)
open ReciprocityTheory.L2DbarEstimates (V cHess bas)
open ReciprocityTheory.AnForm.M (LocPot FinHolAtlas IsPotential IsSection)
open GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions (IsProjective IsIrreducibleAnalytic IsIrreducibleComponent regularLocus regIntegral normSec absLogNorm boundary rFun poincarePot IsBoundarySetting)
open Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Hor GlobalTheory.Mean4O
open scoped ContDiff ComplexOrder ENNReal Classical
namespace GlobalTheory.HodgeChTwo
end GlobalTheory.HodgeChTwo


