-- Prove2me | Definitions.hex_ce.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsogenyInducesPDivisibleGroupIsogenyPPartDegreeStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsogenyInducesPDivisibleGroupIsogenyPPartDegreeStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T23:54:31.430332+00:00
-- url     : https://prove2.me/theorems/cec01b79-bd26-53f0-a705-34551acfd465
-- title:
--   Isogeny Induces PDivisible Group Isogeny PPart Degree Statement
-- statement:
--   Definitions and structural lemmas for Isogeny Induces PDivisible Group Isogeny PPart Degree Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsogenyInducesPDivisibleGroupIsogenyPPartDegreeStatement.lean

import Mathlib
import Definitions.hex_b1.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsogenyInducesPDivisibleGroupIsogenyPPartDegree
import Definitions.hex_37.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RedSurjective
import Definitions.hex_9e.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsionTowersOfDivisibleGroup
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_8e.hex_80.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_FrobFieldExists
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Dieu GlobalTheory.AV GlobalTheory.AV.AbVar
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] CategoryTheory.Over.cartesianMonoidalCategory


