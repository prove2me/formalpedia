-- Prove2me | Definitions.hex_68.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlockTriangularExtensionCocycleTrivialDeRham
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlockTriangularExtensionCocycleTrivialDeRham
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T01:03:30.216793+00:00
-- url     : https://prove2.me/theorems/683e4e10-6221-5d49-8361-9b4740d3bfa8
-- title:
--   Block Triangular Extension Cocycle Trivial De Rham
-- statement:
--   Definitions and structural lemmas for Block Triangular Extension Cocycle Trivial De Rham, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BlockTriangularExtensionCocycleTrivialDeRham.lean

import Mathlib
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_15.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamPeriodRingFieldTPowFiltrationUnitsStatement
import Definitions.hex_a4.hex_98.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvariantRightInverseOfRightInverseStatement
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


