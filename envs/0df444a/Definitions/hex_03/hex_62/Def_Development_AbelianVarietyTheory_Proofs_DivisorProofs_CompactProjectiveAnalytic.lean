-- Prove2me | Definitions.hex_03.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactProjectiveAnalytic
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactProjectiveAnalytic
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T09:16:33.278489+00:00
-- url     : https://prove2.me/theorems/03628642-2b95-587b-81ee-0265e9d04442
-- title:
--   Compact Projective Analytic
-- statement:
--   Definitions and structural lemmas for Compact Projective Analytic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CompactProjectiveAnalytic.lean

import Mathlib
import Definitions.hex_51.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondChernDensity
import Definitions.hex_34.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AnalyticOnNhdFinChartIff
import Definitions.hex_a9.hex_09.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_BoundaryPolynomialFunctions
import Definitions.hex_95.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveChartHolomorphicRatioStatement
import Definitions.hex_62.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInjectiveProjectiveEmbeddingStatement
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
open scoped LinearAlgebra.Projectivization
namespace GlobalTheory.ProjEmbed
end GlobalTheory.ProjEmbed


