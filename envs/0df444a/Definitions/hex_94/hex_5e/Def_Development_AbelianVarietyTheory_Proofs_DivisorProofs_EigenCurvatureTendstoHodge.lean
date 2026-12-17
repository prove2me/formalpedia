-- Prove2me | Definitions.hex_94.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenCurvatureTendstoHodge
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenCurvatureTendstoHodge
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T10:12:48.508706+00:00
-- url     : https://prove2.me/theorems/945e5ea8-752e-5449-8c67-ae66d21ee96e
-- title:
--   Eigen Curvature Tendsto Hodge
-- statement:
--   Definitions and structural lemmas for Eigen Curvature Tendsto Hodge, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EigenCurvatureTendstoHodge.lean

import Mathlib
import Definitions.hex_51.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondChernDensity
import Definitions.hex_06.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenGramSmoothStatement
import Definitions.hex_8f.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundaryDistanceSmoothInteriorStatement
import Definitions.hex_e8.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GradedMixCurvatureLimitStatement
import Definitions.hex_40.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HodgeMetricSmoothOffBoundary
import Definitions.hex_02.hex_68.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MulPowLeRpow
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


