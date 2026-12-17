-- Prove2me | Definitions.hex_e0.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxDoubledTransfer
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxDoubledTransfer
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T10:52:20.496896+00:00
-- url     : https://prove2.me/theorems/e0c1779b-1da6-56af-8025-2b5586b33ec6
-- title:
--   Darboux Doubled Transfer
-- statement:
--   Definitions and structural lemmas for Darboux Doubled Transfer, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DarbouxDoubledTransfer.lean

import Definitions.hex_91.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousOnOfHoloOn
import Definitions.hex_2d.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraicChartHolomorphicEmbeddingStatement
import Definitions.hex_ab.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraicChartAnalyticRegularFunctionsStatement
import Definitions.hex_5d.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrreducibleClosedAffinePrimeIdealStatement
import Definitions.hex_89.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffinePrimeComplexCoordinateRingStatement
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
open GlobalTheory.IrrAn
open scoped GlobalTheory.AffinePoints
namespace GlobalTheory.IrrAn
end GlobalTheory.IrrAn


