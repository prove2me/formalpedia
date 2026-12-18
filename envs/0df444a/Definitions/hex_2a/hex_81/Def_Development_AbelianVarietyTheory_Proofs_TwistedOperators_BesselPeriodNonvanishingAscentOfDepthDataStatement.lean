-- Prove2me | Definitions.hex_2a.hex_81.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselPeriodNonvanishingAscentOfDepthDataStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselPeriodNonvanishingAscentOfDepthDataStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-18T04:19:52.075069+00:00
-- url     : https://prove2.me/theorems/2a813148-f0d8-53a9-8bcb-a7e4d1e3af78
-- title:
--   Bessel Period Nonvanishing Ascent Of Depth Data Statement
-- statement:
--   Definitions and structural lemmas for Bessel Period Nonvanishing Ascent Of Depth Data Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/BesselPeriodNonvanishingAscentOfDepthDataStatement.lean

import Mathlib
import Definitions.hex_51.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselPeriodNonvanishingAscentOfDepthData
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


