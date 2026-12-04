-- Prove2me | Definitions.hex_da.hex_70.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfFrobeniusPeriodicMemDeRhamFilZeroStatement
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfFrobeniusPeriodicMemDeRhamFilZeroStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T00:20:19.500163+00:00
-- url     : https://prove2.me/theorems/da7068bf-9d57-5e15-867d-da459aaf961f
-- title:
--   Eq Zero Of Frobenius Periodic Mem De Rham Fil Zero Statement
-- statement:
--   Definitions and structural lemmas for Eq Zero Of Frobenius Periodic Mem De Rham Fil Zero Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/EqZeroOfFrobeniusPeriodicMemDeRhamFilZeroStatement.lean

import Mathlib
import Definitions.hex_cf.hex_08.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfFrobeniusPeriodicMemDeRhamFilZero
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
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


