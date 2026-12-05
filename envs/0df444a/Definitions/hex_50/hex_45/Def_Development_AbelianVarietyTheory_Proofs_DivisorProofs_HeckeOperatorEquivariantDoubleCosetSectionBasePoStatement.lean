-- Prove2me | Definitions.hex_50.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeOperatorEquivariantDoubleCosetSectionBasePoStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeOperatorEquivariantDoubleCosetSectionBasePoStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T23:10:14.970429+00:00
-- url     : https://prove2.me/theorems/5045110c-2405-5b64-b8d4-4e785975a4d2
-- title:
--   Hecke Operator Equivariant Double Coset Section Base Po Statement
-- statement:
--   Definitions and structural lemmas for Hecke Operator Equivariant Double Coset Section Base Po Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeckeOperatorEquivariantDoubleCosetSectionBasePoStatement.lean

import Mathlib
import Definitions.hex_4c.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeOperatorEquivariantDoubleCosetSectionBasePoint
import Mathlib
import Definitions.hex_04.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinPtHomApply
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT GlobalTheory.BCT.TraceBlocks
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField


