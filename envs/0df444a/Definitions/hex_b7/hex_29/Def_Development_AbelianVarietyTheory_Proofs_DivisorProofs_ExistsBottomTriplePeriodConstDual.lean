-- Prove2me | Definitions.hex_b7.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBottomTriplePeriodConstDual
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBottomTriplePeriodConstDual
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T17:48:29.318695+00:00
-- url     : https://prove2.me/theorems/b72909a1-44b1-59f2-b407-d9032d354fa4
-- title:
--   Exists Bottom Triple Period Const Dual
-- statement:
--   Definitions and structural lemmas for Exists Bottom Triple Period Const Dual, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBottomTriplePeriodConstDual.lean

import Mathlib
import Definitions.hex_82.hex_5c.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_NormSmall
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_8f.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinPt
import Definitions.hex_a9.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteAdelicPointUnitaryGroupGramOne
import Definitions.hex_0c.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BottomTriangleNonzeroConstantFirstStatement
import Definitions.hex_1c.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BottomTriangleNonzeroConstantSecondStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Theta IsDedekindDomain NumberField Finset MeasureTheory
open Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 Formalism.L2.Indef.Tree.ArchimedeanLeafBounds.Cuts
open Formalism.DivisionValues (vw)
open GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.FunObj.SqNum GlobalTheory.RowTest
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri)
open GlobalTheory.NormSum (Pair Tup)
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar


