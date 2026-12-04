-- Prove2me | Definitions.hex_00.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentConjLeviEqBlockUpperTwistedSylvester
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentConjLeviEqBlockUpperTwistedSylvester
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T10:45:35.01182+00:00
-- url     : https://prove2.me/theorems/0045c9a0-18ce-53b6-8bc8-ab9f1caa8979
-- title:
--   Unipotent Conj Levi Eq Block Upper Twisted Sylvester
-- statement:
--   Definitions and structural lemmas for Unipotent Conj Levi Eq Block Upper Twisted Sylvester, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentConjLeviEqBlockUpperTwistedSylvester.lean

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
noncomputable section
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace GlobalTheory.LeviDesc.LeviBlockConjugation
end GlobalTheory.LeviDesc.LeviBlockConjugation


