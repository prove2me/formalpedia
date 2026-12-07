-- Prove2me | Definitions.hex_c0.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasDerivAtLevelIndicatorCoefficientTestOneParamStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasDerivAtLevelIndicatorCoefficientTestOneParamStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-07T21:06:05.063586+00:00
-- url     : https://prove2.me/theorems/c0bf8d27-ef66-5a9a-81f3-18773dddb17c
-- title:
--   Has Deriv At Level Indicator Coefficient Test One Param Statement
-- statement:
--   Definitions and structural lemmas for Has Deriv At Level Indicator Coefficient Test One Param Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HasDerivAtLevelIndicatorCoefficientTestOneParamStatement.lean

import Mathlib
import Definitions.hex_02.hex_64.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasDerivAtLevelIndicatorCoefficientTestOneParam
import Mathlib
import Definitions.hex_f6.hex_16.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_DepthPays
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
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
open Classical


