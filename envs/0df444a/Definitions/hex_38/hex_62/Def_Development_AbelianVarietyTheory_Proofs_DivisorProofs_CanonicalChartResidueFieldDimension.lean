-- Prove2me | Definitions.hex_38.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CanonicalChartResidueFieldDimension
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CanonicalChartResidueFieldDimension
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-18T01:55:03.832711+00:00
-- url     : https://prove2.me/theorems/3862b71d-edf1-524f-9d00-e93fbe9fe682
-- title:
--   Canonical Chart Residue Field Dimension
-- statement:
--   Definitions and structural lemmas for Canonical Chart Residue Field Dimension, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CanonicalChartResidueFieldDimension.lean

import Mathlib
import Definitions.hex_5a.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidCoords
import Definitions.hex_77.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingIntegralClosure
import Definitions.hex_10.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingKrullDimAddTrdegCompletionPolynomialStatement
import Definitions.hex_c4.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankBalancedSymmIntBilinFormsEqStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.UChart GlobalTheory.UCanon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.UCanon
end GlobalTheory.UCanon


