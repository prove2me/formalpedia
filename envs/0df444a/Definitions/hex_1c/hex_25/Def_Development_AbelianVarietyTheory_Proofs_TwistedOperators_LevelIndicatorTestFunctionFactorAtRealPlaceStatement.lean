-- Prove2me | Definitions.hex_1c.hex_25.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LevelIndicatorTestFunctionFactorAtRealPlaceStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_LevelIndicatorTestFunctionFactorAtRealPlaceStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-09T20:59:24.022997+00:00
-- url     : https://prove2.me/theorems/1c25b8f2-2a8e-51c2-95cc-22c5a2889ac0
-- title:
--   Level Indicator Test Function Factor At Real Place Statement
-- statement:
--   Definitions and structural lemmas for Level Indicator Test Function Factor At Real Place Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/LevelIndicatorTestFunctionFactorAtRealPlaceStatement.lean

import Mathlib
import Definitions.hex_f9.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LevelIndicatorTestFunctionFactorAtRealPlace
import Definitions.hex_1c.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemOffP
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.Grow
open GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup (coefPlus Cols SizeRows)
open GlobalTheory.ChainFr GlobalTheory.SepRows GlobalTheory.SepPer Matrix
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar


