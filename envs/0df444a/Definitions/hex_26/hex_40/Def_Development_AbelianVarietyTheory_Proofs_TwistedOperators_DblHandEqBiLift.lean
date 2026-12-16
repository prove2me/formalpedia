-- Prove2me | Definitions.hex_26.hex_40.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DblHandEqBiLift
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_DblHandEqBiLift
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T04:39:52.510601+00:00
-- url     : https://prove2.me/theorems/26408667-27ac-517c-bcb3-fdc2e91fd303
-- title:
--   Dbl Hand Eq Bi Lift
-- statement:
--   Definitions and structural lemmas for Dbl Hand Eq Bi Lift, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DblHandEqBiLift.lean

import Mathlib
import Definitions.hex_18.hex_92.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TopOrthEmb
import Definitions.hex_5d.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DblHandOfChars
import Definitions.hex_79.hex_78.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaGridLastRowColumnCharactersDifferStatement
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.IndefR Formalism.IndefR.Links GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.ChiGrid GlobalTheory.Unf GlobalTheory.FunObj GlobalTheory.RowUnf GlobalTheory.RowChain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.RowChain
end GlobalTheory.RowChain


