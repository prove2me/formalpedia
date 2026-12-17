-- Prove2me | Definitions.hex_d2.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaximalIrreducibleAbelianLocusComponent
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaximalIrreducibleAbelianLocusComponent
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T10:08:25.451616+00:00
-- url     : https://prove2.me/theorems/d21664f0-c12b-5602-8848-6373adfc784a
-- title:
--   Maximal Irreducible Abelian Locus Component
-- statement:
--   Definitions and structural lemmas for Maximal Irreducible Abelian Locus Component, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MaximalIrreducibleAbelianLocusComponent.lean

import Mathlib
import Definitions.hex_74.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpMapCompSpMap
import Definitions.hex_29.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClosedImmersionGenericComplexFibre
import Definitions.hex_08.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightEqOfMemMinimalPrimesMap
import Definitions.hex_36.hex_71.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsUniqueLbIsoPullEqOfCoheightLeOne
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
open GlobalTheory.HorComp
set_option autoImplicit false
namespace GlobalTheory.HorComp
section Algebra
open TensorProduct ReciprocityTheory.CA
attribute [local instance] MvPolynomial.algebraMvPolynomial
end Algebra
end GlobalTheory.HorComp


