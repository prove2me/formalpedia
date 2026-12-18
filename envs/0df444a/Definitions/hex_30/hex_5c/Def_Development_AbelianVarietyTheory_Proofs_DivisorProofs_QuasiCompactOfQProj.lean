-- Prove2me | Definitions.hex_30.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiCompactOfQProj
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuasiCompactOfQProj
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-17T22:41:45.143833+00:00
-- url     : https://prove2.me/theorems/305c7f83-b220-5994-b4e5-62ca6483886b
-- title:
--   Quasi Compact Of QProj
-- statement:
--   Definitions and structural lemmas for Quasi Compact Of QProj, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/QuasiCompactOfQProj.lean

import Mathlib
import Definitions.hex_73.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_Uniformised
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_53.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowEqOneOfIsGrpPullback
import Definitions.hex_73.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorRelDimAndDiagonalIsLineBundleStatement
import Definitions.hex_d0.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexPointsClassifyMarkedPeriodsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.PELU
open scoped Matrix
open GlobalTheory.UPel.HT
noncomputable section
namespace GlobalTheory.UPel.HT
end GlobalTheory.UPel.HT


