-- Prove2me | Definitions.hex_98.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHolomorphicFrameNearBoundary
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHolomorphicFrameNearBoundary
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-18T06:53:58.963165+00:00
-- url     : https://prove2.me/theorems/988a57a3-1d05-573e-a031-0dd77d824489
-- title:
--   Exists Holomorphic Frame Near Boundary
-- statement:
--   Definitions and structural lemmas for Exists Holomorphic Frame Near Boundary, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHolomorphicFrameNearBoundary.lean

import Mathlib
import Definitions.hex_51.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondChernDensity
import Definitions.hex_4b.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramChangeBlockDiagonalFrameStatement
import Definitions.hex_ff.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicFrameInChartTargetStatement
import Definitions.hex_e0.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicFrameCurvatureLimitStatement
import Definitions.hex_2f.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetMetricChernCurvaturePullbackStatement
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
namespace GlobalTheory.ArchLim
end GlobalTheory.ArchLim


