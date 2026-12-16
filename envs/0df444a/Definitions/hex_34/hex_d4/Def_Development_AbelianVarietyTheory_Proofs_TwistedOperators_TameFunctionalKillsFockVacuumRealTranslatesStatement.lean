-- Prove2me | Definitions.hex_34.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TameFunctionalKillsFockVacuumRealTranslatesStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_TameFunctionalKillsFockVacuumRealTranslatesStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T04:31:25.38953+00:00
-- url     : https://prove2.me/theorems/34d496e7-30d6-5d1a-be93-ffec7002fd3c
-- title:
--   Tame Functional Kills Fock Vacuum Real Translates Statement
-- statement:
--   Definitions and structural lemmas for Tame Functional Kills Fock Vacuum Real Translates Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/TameFunctionalKillsFockVacuumRealTranslatesStatement.lean

import Mathlib
import Definitions.hex_89.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TameFunctionalKillsFockVacuumRealTranslates
import Definitions.hex_18.hex_56.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_PartFixed
import Definitions.hex_9c.hex_88.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsVacFOfIsVacVec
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Asc


