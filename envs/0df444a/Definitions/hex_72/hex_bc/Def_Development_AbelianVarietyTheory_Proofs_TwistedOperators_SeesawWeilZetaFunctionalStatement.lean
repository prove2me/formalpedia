-- Prove2me | Definitions.hex_72.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SeesawWeilZetaFunctionalStatement
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_SeesawWeilZetaFunctionalStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T23:02:50.95225+00:00
-- url     : https://prove2.me/theorems/72bcb08e-6a01-5d68-8f0c-31d352bcaf23
-- title:
--   Seesaw Weil Zeta Functional Statement
-- statement:
--   Definitions and structural lemmas for Seesaw Weil Zeta Functional Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SeesawWeilZetaFunctionalStatement.lean

import Mathlib
import Definitions.hex_38.hex_95.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SeesawWeilZetaFunctional
import Mathlib
import Definitions.hex_3b.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsRtensOp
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
open scoped TensorProduct ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SquareComm
open scoped GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels


