-- Prove2me | Definitions.hex_28.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RechartingsThetaSetupSameGeometricFibreAtTraitStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RechartingsThetaSetupSameGeometricFibreAtTraitStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T00:21:55.590315+00:00
-- url     : https://prove2.me/theorems/28758fe8-a4cc-5e40-8189-a58da3a2c3fb
-- title:
--   Rechartings Theta Setup Same Geometric Fibre At Trait Statement
-- statement:
--   Definitions and structural lemmas for Rechartings Theta Setup Same Geometric Fibre At Trait Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RechartingsThetaSetupSameGeometricFibreAtTraitStatement.lean

import Mathlib
import Definitions.hex_e4.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RechartingsThetaSetupSameGeometricFibreAtTrait
import Mathlib
import Definitions.hex_b6.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LabRange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc
open MonObj
attribute [local instance] Over.cartesianMonoidalCategory


