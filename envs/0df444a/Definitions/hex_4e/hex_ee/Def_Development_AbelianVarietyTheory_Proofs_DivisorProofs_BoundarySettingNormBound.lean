-- Prove2me | Definitions.hex_4e.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundarySettingNormBound
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundarySettingNormBound
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T16:20:51.247507+00:00
-- url     : https://prove2.me/theorems/4eeebb2b-30f1-57c0-8407-38c8af0fa232
-- title:
--   Boundary Setting Norm Bound
-- statement:
--   Definitions and structural lemmas for Boundary Setting Norm Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundarySettingNormBound.lean

import Definitions.hex_51.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondChernDensity
import Definitions.hex_0f.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PoincareFormStatementStatement
import Definitions.hex_5a.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProperToroidalModelStructureMap
import Definitions.hex_bb.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundaryDataToroidalSectionStatement
import Definitions.hex_bf.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPositivePotentialCompactStatement
import Definitions.hex_a2.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialsBoundedByPositiveStatement
import Definitions.hex_ac.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundarySectionDiagonalInteriorEmptyStatement
import Definitions.hex_f5.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisorNormContinuousStatement
import Definitions.hex_fb.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundarySettingOfPositivePotentialStatement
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
namespace GlobalTheory.PoinBase
open GlobalTheory.IndefiniteRowSideFullHecke.BoundaryPolynomialFunctions (IsAdmissibleConst)
end GlobalTheory.PoinBase


