-- Prove2me | Definitions.hex_c8.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBLocalEigenTripleStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBLocalEigenTripleStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-18T11:58:52.89591+00:00
-- url     : https://prove2.me/theorems/c8c84947-f66b-5064-b012-0806dcbfa84c
-- title:
--   Config BLocal Eigen Triple Statement
-- statement:
--   Definitions and structural lemmas for Config BLocal Eigen Triple Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBLocalEigenTripleStatement.lean

import Mathlib
import Definitions.hex_c6.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBLocalEigenTriple
import Mathlib
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)


