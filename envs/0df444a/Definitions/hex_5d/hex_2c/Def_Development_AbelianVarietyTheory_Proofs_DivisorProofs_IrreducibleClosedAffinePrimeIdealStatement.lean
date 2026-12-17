-- Prove2me | Definitions.hex_5d.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrreducibleClosedAffinePrimeIdealStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrreducibleClosedAffinePrimeIdealStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T10:13:45.358488+00:00
-- url     : https://prove2.me/theorems/5d2cae7e-7b9e-5085-920e-34adeb2dd40d
-- title:
--   Irreducible Closed Affine Prime Ideal Statement
-- statement:
--   Definitions and structural lemmas for Irreducible Closed Affine Prime Ideal Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IrreducibleClosedAffinePrimeIdealStatement.lean

import Mathlib
import Definitions.hex_eb.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IrreducibleClosedAffinePrimeIdeal
import Definitions.hex_91.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousOnOfHoloOn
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


