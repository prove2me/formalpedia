-- Prove2me | Definitions.hex_1d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAffineChartLiftToModuliScheme
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAffineChartLiftToModuliScheme
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T11:21:53.972488+00:00
-- url     : https://prove2.me/theorems/1df5b84d-9466-54e7-a876-40af059d0b46
-- title:
--   Exists Affine Chart Lift To Moduli Scheme
-- statement:
--   Definitions and structural lemmas for Exists Affine Chart Lift To Moduli Scheme, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAffineChartLiftToModuliScheme.lean

import Mathlib
import Definitions.hex_b6.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LabRange
import Definitions.hex_7e.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnivBasis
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
open GlobalTheory.Points
namespace GlobalTheory.Poinc.ChartAt
end GlobalTheory.Poinc.ChartAt


