-- Prove2me | Definitions.hex_d7.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeilRestrictionUnramifiedFrobeniusConjugatesStatement
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeilRestrictionUnramifiedFrobeniusConjugatesStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T23:43:34.010382+00:00
-- url     : https://prove2.me/theorems/d7a6fe55-0ab3-5d96-a4df-e98a9edfbbb2
-- title:
--   Weil Restriction Unramified Frobenius Conjugates Statement
-- statement:
--   Definitions and structural lemmas for Weil Restriction Unramified Frobenius Conjugates Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WeilRestrictionUnramifiedFrobeniusConjugatesStatement.lean

import Mathlib
import Definitions.hex_f5.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeilRestrictionUnramifiedFrobeniusConjugates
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


