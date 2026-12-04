-- Prove2me | Definitions.hex_5b.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexRestrictedProductComponentwiseEqProdStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexRestrictedProductComponentwiseEqProdStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T20:50:53.178428+00:00
-- url     : https://prove2.me/theorems/5b7df174-84fd-5804-bacd-4618a8930ec2
-- title:
--   Rel Index Restricted Product Componentwise Eq Prod Statement
-- statement:
--   Definitions and structural lemmas for Rel Index Restricted Product Componentwise Eq Prod Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RelIndexRestrictedProductComponentwiseEqProdStatement.lean

import Mathlib
import Definitions.hex_d5.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexRestrictedProductComponentwiseEqProd
import Definitions.hex_1c.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_T2SpaceFiniteAdeleRing
import Definitions.hex_da.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwOrbEqFinsumTwTerm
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


