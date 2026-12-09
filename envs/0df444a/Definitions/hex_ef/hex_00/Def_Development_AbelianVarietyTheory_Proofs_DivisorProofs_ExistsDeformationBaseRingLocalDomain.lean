-- Prove2me | Definitions.hex_ef.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDeformationBaseRingLocalDomain
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDeformationBaseRingLocalDomain
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-09T20:58:42.925394+00:00
-- url     : https://prove2.me/theorems/ef0079f9-4899-5ea5-94be-ce3cdba85df1
-- title:
--   Exists Deformation Base Ring Local Domain
-- statement:
--   Definitions and structural lemmas for Exists Deformation Base Ring Local Domain, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDeformationBaseRingLocalDomain.lean

import Mathlib
import Definitions.hex_95.hex_37.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KeyPBIff
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_06.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffTopMonEqZero
import Definitions.hex_ff.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedPowerSeriesEvaluationDivisibilityStatement
import Definitions.hex_f3.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPuncturedDiscInjectiveEvalAtPointStatement
import Definitions.hex_22.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNoetherianLocalOfOrderFunctionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory GlobalTheory.LieHt GlobalTheory.Cartier GlobalTheory.ThetaOnto GlobalTheory.MBModel GlobalTheory.KeyCl GlobalTheory.Ex GlobalTheory.MBLow GlobalTheory.SecJet
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.MBLow
end GlobalTheory.MBLow


