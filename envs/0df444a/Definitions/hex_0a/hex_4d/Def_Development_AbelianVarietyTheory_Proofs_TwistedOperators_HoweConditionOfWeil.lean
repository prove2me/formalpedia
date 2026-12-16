-- Prove2me | Definitions.hex_0a.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HoweConditionOfWeil
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_HoweConditionOfWeil
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T08:21:02.868944+00:00
-- url     : https://prove2.me/theorems/0a4d70de-ad10-5ece-a49a-7ada9ceb352d
-- title:
--   Howe Condition Of Weil
-- statement:
--   Definitions and structural lemmas for Howe Condition Of Weil, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/HoweConditionOfWeil.lean

import Mathlib
import Definitions.hex_25.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasInfExpDiv
import Definitions.hex_34.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsLocalModelsWeilExponentsStatement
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
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open GlobalTheory.Grid GlobalTheory.Doubling GlobalTheory.ChainFr GlobalTheory.IndefiniteRowSideFullHecke.MatchingAdjoints
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SquareComm
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun
namespace GlobalTheory.HoweFockReal
end GlobalTheory.HoweFockReal


