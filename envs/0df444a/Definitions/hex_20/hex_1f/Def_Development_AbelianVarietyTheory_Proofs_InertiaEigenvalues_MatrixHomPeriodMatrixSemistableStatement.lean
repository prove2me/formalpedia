-- Prove2me | Definitions.hex_20.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MatrixHomPeriodMatrixSemistableStatement
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MatrixHomPeriodMatrixSemistableStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T02:25:24.773632+00:00
-- url     : https://prove2.me/theorems/201ff13c-ae01-567e-861b-659de9e334c7
-- title:
--   Matrix Hom Period Matrix Semistable Statement
-- statement:
--   Definitions and structural lemmas for Matrix Hom Period Matrix Semistable Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/MatrixHomPeriodMatrixSemistableStatement.lean

import Mathlib
import Definitions.hex_86.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MatrixHomPeriodMatrixSemistable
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


