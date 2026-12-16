-- Prove2me | Definitions.hex_f9.hex_34.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsLocalModelsWeilExponents
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsLocalModelsWeilExponents
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T07:05:12.094869+00:00
-- url     : https://prove2.me/theorems/f934fa09-ca9f-5f1d-bc90-ffe010562d77
-- title:
--   Exists Local Models Weil Exponents
-- statement:
--   Definitions and structural lemmas for Exists Local Models Weil Exponents, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsLocalModelsWeilExponents.lean

import Mathlib
import Definitions.hex_25.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasInfExpDiv
import Definitions.hex_63.hex_51.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsPairReading
import Definitions.hex_be.hex_23.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilModelRationalStructureStatement
import Definitions.hex_b0.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilModelFrameCompatStatement
import Definitions.hex_a4.hex_97.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilModelCharacterMatchStatement
import Definitions.hex_5e.hex_33.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilModelFiniteExponentStatement
import Definitions.hex_f9.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilModelArchimedeanExponentStatement
import Definitions.hex_34.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsWeilModelOfExponentsStatement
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
open scoped ComplexConjugate
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun
noncomputable section
namespace GlobalTheory.RealDict
end GlobalTheory.RealDict
end


