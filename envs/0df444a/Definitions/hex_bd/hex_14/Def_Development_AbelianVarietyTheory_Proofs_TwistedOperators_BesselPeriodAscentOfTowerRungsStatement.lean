-- Prove2me | Definitions.hex_bd.hex_14.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselPeriodAscentOfTowerRungsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselPeriodAscentOfTowerRungsStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-07T21:59:07.173887+00:00
-- url     : https://prove2.me/theorems/bd1405bd-1822-54e4-a042-9293d1779255
-- title:
--   Bessel Period Ascent Of Tower Rungs Statement
-- statement:
--   Definitions and structural lemmas for Bessel Period Ascent Of Tower Rungs Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/BesselPeriodAscentOfTowerRungsStatement.lean

import Mathlib
import Definitions.hex_c7.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselPeriodAscentOfTowerRungs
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


