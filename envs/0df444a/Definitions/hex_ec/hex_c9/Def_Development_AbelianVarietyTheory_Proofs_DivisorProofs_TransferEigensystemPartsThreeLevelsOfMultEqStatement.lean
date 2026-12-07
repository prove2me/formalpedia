-- Prove2me | Definitions.hex_ec.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransferEigensystemPartsThreeLevelsOfMultEqStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransferEigensystemPartsThreeLevelsOfMultEqStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T08:47:41.980161+00:00
-- url     : https://prove2.me/theorems/ecc9ff20-e944-5bf4-a58c-c20ced2c3bdd
-- title:
--   Transfer Eigensystem Parts Three Levels Of Mult Eq Statement
-- statement:
--   Definitions and structural lemmas for Transfer Eigensystem Parts Three Levels Of Mult Eq Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TransferEigensystemPartsThreeLevelsOfMultEqStatement.lean

import Mathlib
import Definitions.hex_02.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransferEigensystemPartsThreeLevelsOfMultEq
import Definitions.hex_9c.hex_b6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TwistedPlacesOfCondition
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
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.L2.Pj Formalism.IndefR.FWT
open scoped TensorProduct InnerProductSpace Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.PrimIn


