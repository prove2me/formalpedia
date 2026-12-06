-- Prove2me | Definitions.hex_46.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralizerInfConjIntegralGLProdLeCptPartStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralizerInfConjIntegralGLProdLeCptPartStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-05T18:59:57.109809+00:00
-- url     : https://prove2.me/theorems/46119cad-5052-53c6-9ffd-5be139bb7947
-- title:
--   Centralizer Inf Conj Integral GLProd Le Cpt Part Statement
-- statement:
--   Definitions and structural lemmas for Centralizer Inf Conj Integral GLProd Le Cpt Part Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CentralizerInfConjIntegralGLProdLeCptPartStatement.lean

import Mathlib
import Definitions.hex_35.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralizerInfConjIntegralGLProdLeCptPart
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


