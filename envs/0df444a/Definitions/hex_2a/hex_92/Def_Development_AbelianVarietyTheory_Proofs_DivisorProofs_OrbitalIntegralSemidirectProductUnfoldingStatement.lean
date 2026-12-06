-- Prove2me | Definitions.hex_2a.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrbitalIntegralSemidirectProductUnfoldingStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrbitalIntegralSemidirectProductUnfoldingStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-05T18:58:43.442507+00:00
-- url     : https://prove2.me/theorems/2a922bf1-7a8f-5ccd-ba07-94b3af6a7abe
-- title:
--   Orbital Integral Semidirect Product Unfolding Statement
-- statement:
--   Definitions and structural lemmas for Orbital Integral Semidirect Product Unfolding Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrbitalIntegralSemidirectProductUnfoldingStatement.lean

import Mathlib
import Definitions.hex_36.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrbitalIntegralSemidirectProductUnfolding
import Mathlib
import Definitions.hex_66.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ParP
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField


