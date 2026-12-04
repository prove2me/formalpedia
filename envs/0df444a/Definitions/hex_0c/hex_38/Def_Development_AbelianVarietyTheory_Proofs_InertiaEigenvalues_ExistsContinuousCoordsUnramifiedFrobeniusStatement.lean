-- Prove2me | Definitions.hex_0c.hex_38.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsContinuousCoordsUnramifiedFrobeniusStatement
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsContinuousCoordsUnramifiedFrobeniusStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T02:15:00.205761+00:00
-- url     : https://prove2.me/theorems/0c3864aa-434f-5fa7-94c5-26634f61720f
-- title:
--   Exists Continuous Coords Unramified Frobenius Statement
-- statement:
--   Definitions and structural lemmas for Exists Continuous Coords Unramified Frobenius Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsContinuousCoordsUnramifiedFrobeniusStatement.lean

import Mathlib
import Definitions.hex_d0.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsContinuousCoordsUnramifiedFrobenius
import Mathlib
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_90.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FiltrationZeroMembership
import Definitions.hex_05.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ToMatrixRepOf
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


