-- Prove2me | Definitions.hex_7c.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilTripleMatchingExists
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilTripleMatchingExists
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T08:16:15.001359+00:00
-- url     : https://prove2.me/theorems/7c7ad1c0-22d3-5062-98d3-c66ac42c9c54
-- title:
--   Weil Triple Matching Exists
-- statement:
--   Definitions and structural lemmas for Weil Triple Matching Exists, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/WeilTripleMatchingExists.lean

import Mathlib
import Definitions.hex_69.hex_84.Def_Development_AbelianVarietyTheory_Statements_HeckeThetaIntegrals_ThetaIntegralsAgree
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_27.hex_c3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HoweDualityReal_e92bbcc59ed05d18
import Definitions.hex_a9.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsReading
import Definitions.hex_79.hex_53.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeilRepresentationsForTripleStatement
import Definitions.hex_5d.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TripleFrameBaseExistsStatement
import Definitions.hex_a5.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TripleFrameCompatibilityStatement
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
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open GlobalTheory.Grid GlobalTheory.Doubling GlobalTheory.ChainFr GlobalTheory.IndefiniteRowSideFullHecke.MatchingAdjoints
open scoped TensorProduct ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SquareComm
namespace GlobalTheory.TripleRead
end GlobalTheory.TripleRead
end


