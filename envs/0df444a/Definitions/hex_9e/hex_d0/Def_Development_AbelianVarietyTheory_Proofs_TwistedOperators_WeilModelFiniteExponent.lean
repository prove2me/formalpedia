-- Prove2me | Definitions.hex_9e.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilModelFiniteExponent
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilModelFiniteExponent
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-08T01:38:53.436159+00:00
-- url     : https://prove2.me/theorems/9ed02523-195a-591d-93ca-c536a5db7f61
-- title:
--   Weil Model Finite Exponent
-- statement:
--   Definitions and structural lemmas for Weil Model Finite Exponent, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/WeilModelFiniteExponent.lean

import Mathlib
import Definitions.hex_25.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasInfExpDiv
import Definitions.hex_63.hex_51.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsPairReading
import Definitions.hex_fe.hex_26.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SkewSpaceLineOneParamFockDerivativeStatement
import Definitions.hex_ba.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RealDictionaryPrintHypothesesStatement
import Definitions.hex_2a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThOInjective
import Definitions.hex_6f.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RestrictionTransfer
import Definitions.hex_84.hex_35.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EqOfTensEq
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
open scoped ComplexConjugate
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun
noncomputable section
namespace GlobalTheory.RealDict.LineStab
end GlobalTheory.RealDict.LineStab
end


