-- Prove2me | Definitions.hex_b3.hex_82.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselPeriodHandedFunctionConvergesContinuousStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselPeriodHandedFunctionConvergesContinuousStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-10T12:34:52.251398+00:00
-- url     : https://prove2.me/theorems/b3821857-9d9f-55a7-9f18-ab3044b3ef7a
-- title:
--   Bessel Period Handed Function Converges Continuous Statement
-- statement:
--   Definitions and structural lemmas for Bessel Period Handed Function Converges Continuous Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/BesselPeriodHandedFunctionConvergesContinuousStatement.lean

import Mathlib
import Definitions.hex_51.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselPeriodHandedFunctionConvergesContinuous
import Definitions.hex_18.hex_56.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_PartFixed
import Definitions.hex_9c.hex_88.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsVacFOfIsVacVec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Asc


