-- Prove2me | Definitions.hex_e1.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimitiveRootTiltLatticeBound
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimitiveRootTiltLatticeBound
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T11:26:58.335666+00:00
-- url     : https://prove2.me/theorems/e1c85389-9dcc-588b-95ef-5b68838cc36f
-- title:
--   Primitive Root Tilt Lattice Bound
-- statement:
--   Definitions and structural lemmas for Primitive Root Tilt Lattice Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PrimitiveRootTiltLatticeBound.lean

import Mathlib
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_22.hex_e8.Def_ReciprocityTheory_DualLattices_CyclicRecursionStatement
import Definitions.hex_8c.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_XiMulNu
import Definitions.hex_d5.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FontaineAinfLocalDomainXiAdicOrder
import Definitions.hex_3b.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MuCoeffZeroNeZero
import Definitions.hex_5c.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRepBasisCharpolyStatement
import Definitions.hex_6b.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharpolyEqOfIntertwined
import Definitions.hex_5f.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittRepReductionStructureStatement
import Definitions.hex_47.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanTopOfResidueSpanTop
import Definitions.hex_18.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsResidueFieldTiltStatement
import Definitions.hex_1a.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SandwichDatumScalarActionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.PGsh.Up GlobalTheory.Sandwich Matrix
namespace GlobalTheory.DetInv
end GlobalTheory.DetInv


