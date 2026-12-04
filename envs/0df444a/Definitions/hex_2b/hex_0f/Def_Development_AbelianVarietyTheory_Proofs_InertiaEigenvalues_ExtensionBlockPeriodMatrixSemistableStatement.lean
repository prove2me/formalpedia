-- Prove2me | Definitions.hex_2b.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExtensionBlockPeriodMatrixSemistableStatement
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExtensionBlockPeriodMatrixSemistableStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T02:51:10.832236+00:00
-- url     : https://prove2.me/theorems/2b0f545d-6418-5939-8eb5-47e465908092
-- title:
--   Extension Block Period Matrix Semistable Statement
-- statement:
--   Definitions and structural lemmas for Extension Block Period Matrix Semistable Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExtensionBlockPeriodMatrixSemistableStatement.lean

import Mathlib
import Definitions.hex_8b.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExtensionBlockPeriodMatrixSemistable
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_0d.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_KroneckerTransposeMulVec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst GlobalTheory.PMon TensorProduct
open scoped Formalism.Per


