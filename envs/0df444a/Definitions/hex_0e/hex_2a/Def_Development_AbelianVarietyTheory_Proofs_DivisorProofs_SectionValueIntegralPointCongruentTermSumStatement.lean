-- Prove2me | Definitions.hex_0e.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionValueIntegralPointCongruentTermSumStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionValueIntegralPointCongruentTermSumStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T13:11:12.706407+00:00
-- url     : https://prove2.me/theorems/0e2abb51-82a4-51cf-afd3-f38232cc9353
-- title:
--   Section Value Integral Point Congruent Term Sum Statement
-- statement:
--   Definitions and structural lemmas for Section Value Integral Point Congruent Term Sum Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SectionValueIntegralPointCongruentTermSumStatement.lean

import Mathlib
import Definitions.hex_31.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionValueIntegralPointCongruentTermSum
import Mathlib
import Definitions.hex_04.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HRedFst
import Definitions.hex_a2.hex_25.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ValueAtOrigin
import Definitions.hex_79.hex_05.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpansionValueZero
import Definitions.hex_db.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdmissibleBaseOfCompleteNormalLocalCharZero
import Definitions.hex_67.hex_62.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SectionValueAtTorsionPointEqSumTerms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg
open scoped CategoryTheory.Obj
open ReciprocityTheory.AnForm.R GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.Poinc.Sep
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT ReciprocityTheory.ChartRestriction.G.DVR


