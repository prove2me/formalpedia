-- Prove2me | Definitions.hex_e9.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DelSqIrreducibleUnitary
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_DelSqIrreducibleUnitary
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T10:26:55.929078+00:00
-- url     : https://prove2.me/theorems/e99e1eca-c788-4107-924c-95da58cecdac
-- title:
--   Del Sq Irreducible Unitary
-- statement:
--   Definitions and structural lemmas for Del Sq Irreducible Unitary, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/DelSqIrreducibleUnitary.lean

import Mathlib
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_1b.hex_67.Def_Formalism_LocalToGlobal_HermitianForms_IsLocBasis
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_41.hex_96.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsIrreducibleSmallRepUnitary
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.Forms Formalism.UG Matrix NumberField IsDedekindDomain
open scoped InnerProductSpace TensorProduct
namespace GlobalTheory.WeylUnitary
end GlobalTheory.WeylUnitary


