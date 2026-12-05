-- Prove2me | Definitions.hex_1a.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EquivariantDoubleCosetSectionMemEquivariantStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EquivariantDoubleCosetSectionMemEquivariantStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-04T23:24:31.726274+00:00
-- url     : https://prove2.me/theorems/1a369050-7614-50c3-8f94-306c9a45708a
-- title:
--   Equivariant Double Coset Section Mem Equivariant Statement
-- statement:
--   Definitions and structural lemmas for Equivariant Double Coset Section Mem Equivariant Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EquivariantDoubleCosetSectionMemEquivariantStatement.lean

import Mathlib
import Definitions.hex_21.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EquivariantDoubleCosetSectionMemEquivariant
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


