-- Prove2me | Definitions.hex_d8.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormPairRealPointsSmulAdelicVacuumDetPowStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormPairRealPointsSmulAdelicVacuumDetPowStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-05T20:51:00.450729+00:00
-- url     : https://prove2.me/theorems/d8b2166f-95e2-5b1b-a79c-7f041f884591
-- title:
--   Norm Pair Real Points Smul Adelic Vacuum Det Pow Statement
-- statement:
--   Definitions and structural lemmas for Norm Pair Real Points Smul Adelic Vacuum Det Pow Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormPairRealPointsSmulAdelicVacuumDetPowStatement.lean

import Mathlib
import Definitions.hex_28.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormPairRealPointsSmulAdelicVacuumDetPow
import Mathlib
import Definitions.hex_55.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VacTheta
import Definitions.hex_62.hex_97.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TotalDegreeSubstFLe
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


