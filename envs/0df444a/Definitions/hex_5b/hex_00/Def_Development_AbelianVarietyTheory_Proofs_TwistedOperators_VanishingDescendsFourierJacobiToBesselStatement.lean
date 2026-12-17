-- Prove2me | Definitions.hex_5b.hex_00.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_VanishingDescendsFourierJacobiToBesselStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_VanishingDescendsFourierJacobiToBesselStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T09:38:01.120626+00:00
-- url     : https://prove2.me/theorems/5b0067e4-1268-5516-969e-d2f1d2704ce4
-- title:
--   Vanishing Descends Fourier Jacobi To Bessel Statement
-- statement:
--   Definitions and structural lemmas for Vanishing Descends Fourier Jacobi To Bessel Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/VanishingDescendsFourierJacobiToBesselStatement.lean

import Mathlib
import Definitions.hex_61.hex_86.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_VanishingDescendsFourierJacobiToBessel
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


