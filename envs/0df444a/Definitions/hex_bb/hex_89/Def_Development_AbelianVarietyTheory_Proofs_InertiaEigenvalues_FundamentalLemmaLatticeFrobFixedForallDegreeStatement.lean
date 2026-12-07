-- Prove2me | Definitions.hex_bb.hex_89.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FundamentalLemmaLatticeFrobFixedForallDegreeStatement
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FundamentalLemmaLatticeFrobFixedForallDegreeStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T09:55:50.723616+00:00
-- url     : https://prove2.me/theorems/bb89e78c-b47d-5e36-ac10-39a8fc7963f7
-- title:
--   Fundamental Lemma Lattice Frob Fixed Forall Degree Statement
-- statement:
--   Definitions and structural lemmas for Fundamental Lemma Lattice Frob Fixed Forall Degree Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/FundamentalLemmaLatticeFrobFixedForallDegreeStatement.lean

import Mathlib
import Definitions.hex_03.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FundamentalLemmaLatticeFrobFixedForallDegree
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


