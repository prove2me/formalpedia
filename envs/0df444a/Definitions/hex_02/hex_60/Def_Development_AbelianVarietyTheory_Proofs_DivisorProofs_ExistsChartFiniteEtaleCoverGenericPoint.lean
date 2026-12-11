-- Prove2me | Definitions.hex_02.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsChartFiniteEtaleCoverGenericPoint
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsChartFiniteEtaleCoverGenericPoint
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-11T05:36:39.078077+00:00
-- url     : https://prove2.me/theorems/0260a5fe-35d7-5e2f-8953-98cfcb72751e
-- title:
--   Exists Chart Finite Etale Cover Generic Point
-- statement:
--   Definitions and structural lemmas for Exists Chart Finite Etale Cover Generic Point, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsChartFiniteEtaleCoverGenericPoint.lean

import Mathlib
import Definitions.hex_6e.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ThetaSetupStructureMapComp
import Definitions.hex_2b.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResidueFieldMapFiniteOfQuasiFinite
import Definitions.hex_2e.hex_37.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SmoothProjectiveStalkFactorial
import Definitions.hex_13.hex_39.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSemiAbelianTripleOfFiniteQuotient
import Definitions.hex_cf.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteTypeCycAway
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
noncomputable section
namespace GlobalTheory.Poinc.Chart
end GlobalTheory.Poinc.Chart


