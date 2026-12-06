-- Prove2me | Definitions.hex_c6.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitalTermEqFinprodLocalTermsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitalTermEqFinprodLocalTermsStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-05T21:21:58.155922+00:00
-- url     : https://prove2.me/theorems/c6e83971-fdd4-593d-aec9-643553a91f3a
-- title:
--   Twisted Orbital Term Eq Finprod Local Terms Statement
-- statement:
--   Definitions and structural lemmas for Twisted Orbital Term Eq Finprod Local Terms Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedOrbitalTermEqFinprodLocalTermsStatement.lean

import Mathlib
import Definitions.hex_7d.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitalTermEqFinprodLocalTerms
import Definitions.hex_1c.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_T2SpaceFiniteAdeleRing
import Definitions.hex_da.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwOrbEqFinsumTwTerm
import Definitions.hex_9e.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemTwistedCentralizerRestrictedProductIffStatement
import Definitions.hex_ab.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemCompactPartRestrictedProductIffForallStatement
import Definitions.hex_5b.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexRestrictedProductComponentwiseEqProdStatement
import Definitions.hex_07.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GroupAverageRestrictedProductMaxCompactProdStatement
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


