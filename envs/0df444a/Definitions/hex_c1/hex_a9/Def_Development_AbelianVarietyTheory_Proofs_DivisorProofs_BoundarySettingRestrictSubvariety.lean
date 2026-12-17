-- Prove2me | Definitions.hex_c1.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundarySettingRestrictSubvariety
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundarySettingRestrictSubvariety
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T10:23:23.605048+00:00
-- url     : https://prove2.me/theorems/c1a9c1f0-ee51-5c0f-853b-f3dc2b770f03
-- title:
--   Boundary Setting Restrict Subvariety
-- statement:
--   Definitions and structural lemmas for Boundary Setting Restrict Subvariety, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundarySettingRestrictSubvariety.lean

import Mathlib
import Definitions.hex_51.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondChernDensity
import Definitions.hex_9a.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToroidalChartBoundaryRegularStatement
import Definitions.hex_bc.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundarySettingHeightLowerStatement
import Definitions.hex_88.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundarySettingHeightUpperStatement
import Definitions.hex_ae.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundarySettingHeightComparisonStatement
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
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ArchLim
end GlobalTheory.ArchLim
end


