-- Prove2me | Definitions.hex_e1.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreIntegralDensityFormula
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreIntegralDensityFormula
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T12:03:39.557411+00:00
-- url     : https://prove2.me/theorems/e17193f6-a5d7-57f3-a6b8-2ed076fb8d87
-- title:
--   Fibre Integral Density Formula
-- statement:
--   Definitions and structural lemmas for Fibre Integral Density Formula, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FibreIntegralDensityFormula.lean

import Mathlib
import Definitions.hex_51.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondChernDensity
import Definitions.hex_a7.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArithmeticDensityPushforwardIntegral
import Definitions.hex_3e.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedSubsetPartitionNull
import Definitions.hex_18.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsChartOffClosedSubsetStatement
import Definitions.hex_ae.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralFibreOverCellStatement
import Definitions.hex_fc.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralDensityChartStatement
import Definitions.hex_b0.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LintegralPositiveNegativePartsStatement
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
namespace GlobalTheory.FubIdent
end GlobalTheory.FubIdent
namespace GlobalTheory.FubIdent
end GlobalTheory.FubIdent


