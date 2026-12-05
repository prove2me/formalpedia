-- Prove2me | Definitions.hex_4c.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeOperatorEquivariantDoubleCosetSectionBasePoint
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeOperatorEquivariantDoubleCosetSectionBasePoint
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T22:48:57.411829+00:00
-- url     : https://prove2.me/theorems/4c1bf1de-9366-581d-a8ef-47de0d9bdbb5
-- title:
--   Hecke Operator Equivariant Double Coset Section Base Point
-- statement:
--   Definitions and structural lemmas for Hecke Operator Equivariant Double Coset Section Base Point, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeckeOperatorEquivariantDoubleCosetSectionBasePoint.lean

import Mathlib
import Definitions.hex_04.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinPtHomApply
import Definitions.hex_ad.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelIndexProd
import Definitions.hex_21.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SmoothPartStable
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
namespace GlobalTheory.BCT.TraceBlocks
end GlobalTheory.BCT.TraceBlocks


