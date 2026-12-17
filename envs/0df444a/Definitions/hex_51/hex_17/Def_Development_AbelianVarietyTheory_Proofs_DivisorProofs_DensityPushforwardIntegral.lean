-- Prove2me | Definitions.hex_51.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DensityPushforwardIntegral
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DensityPushforwardIntegral
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T13:14:11.015477+00:00
-- url     : https://prove2.me/theorems/5117dc22-75dc-5230-b3a4-22c6fe8e756e
-- title:
--   Density Pushforward Integral
-- statement:
--   Definitions and structural lemmas for Density Pushforward Integral, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DensityPushforwardIntegral.lean

import Mathlib
import Definitions.hex_51.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondChernDensity
import Definitions.hex_a0.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasureLeOfLocalLeStatement
import Definitions.hex_8e.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DensityNullOffChartsStatement
import Definitions.hex_e0.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreDensityNullOffChartsStatement
import Definitions.hex_2d.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreIntegralDensityFormulaStatement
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
namespace GlobalTheory.ArchLim
end GlobalTheory.ArchLim


