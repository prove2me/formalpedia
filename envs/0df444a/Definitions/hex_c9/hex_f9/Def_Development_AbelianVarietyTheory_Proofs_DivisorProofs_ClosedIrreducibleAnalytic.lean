-- Prove2me | Definitions.hex_c9.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedIrreducibleAnalytic
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedIrreducibleAnalytic
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T11:57:17.835314+00:00
-- url     : https://prove2.me/theorems/c9f91025-5565-57c9-9ad5-2dfc8c390346
-- title:
--   Closed Irreducible Analytic
-- statement:
--   Definitions and structural lemmas for Closed Irreducible Analytic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ClosedIrreducibleAnalytic.lean

import Mathlib
import Definitions.hex_51.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondChernDensity
import Definitions.hex_91.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousOnOfHoloOn
import Definitions.hex_80.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionPointsEqOfLocalStatement
import Definitions.hex_a1.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteFreeNeighbourhoodStatement
import Definitions.hex_f5.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingPairCompatibleEmbeddingStatement
import Definitions.hex_7c.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxDoubledTransferStatement
import Definitions.hex_1d.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabiliserFiniteGenerationVectorStatement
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


