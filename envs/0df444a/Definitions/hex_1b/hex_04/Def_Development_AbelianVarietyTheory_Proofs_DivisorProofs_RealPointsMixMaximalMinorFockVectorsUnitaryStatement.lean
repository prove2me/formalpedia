-- Prove2me | Definitions.hex_1b.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealPointsMixMaximalMinorFockVectorsUnitaryStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealPointsMixMaximalMinorFockVectorsUnitaryStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T17:01:27.8437+00:00
-- url     : https://prove2.me/theorems/1b04406b-2188-586c-a9ed-9060cccfa1f9
-- title:
--   Real Points Mix Maximal Minor Fock Vectors Unitary Statement
-- statement:
--   Definitions and structural lemmas for Real Points Mix Maximal Minor Fock Vectors Unitary Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RealPointsMixMaximalMinorFockVectorsUnitaryStatement.lean

import Mathlib
import Definitions.hex_fa.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealPointsMixMaximalMinorFockVectorsUnitary
import Mathlib
import Definitions.hex_55.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VacTheta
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
open NumberField MeasureTheory
open scoped Classical
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum
open GlobalTheory.NormSum (Pair Tup minorPol ratG intG Cls gam)
open GlobalTheory.NormDict
attribute [local instance] Formalism.BasicNotions.Host.cmStar


