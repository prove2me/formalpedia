-- Prove2me | Definitions.hex_a7.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBlockUpperParabolicLeviProjectionUnipotentStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBlockUpperParabolicLeviProjectionUnipotentStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-05T19:46:56.869655+00:00
-- url     : https://prove2.me/theorems/a7e851ac-6356-5c2a-a7d3-afcd08893414
-- title:
--   Exists Block Upper Parabolic Levi Projection Unipotent Statement
-- statement:
--   Definitions and structural lemmas for Exists Block Upper Parabolic Levi Projection Unipotent Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBlockUpperParabolicLeviProjectionUnipotentStatement.lean

import Mathlib
import Definitions.hex_26.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBlockUpperParabolicLeviProjectionUnipotent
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


