-- Prove2me | Definitions.hex_2a.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdelicGLProjectionsUpperUnitriangularGenericChar
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdelicGLProjectionsUpperUnitriangularGenericChar
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T00:29:24.943499+00:00
-- url     : https://prove2.me/theorems/2ae5db27-d7a4-5309-b799-70c8461ec713
-- title:
--   Adelic GLProjections Upper Unitriangular Generic Char
-- statement:
--   Definitions and structural lemmas for Adelic GLProjections Upper Unitriangular Generic Char, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AdelicGLProjectionsUpperUnitriangularGenericChar.lean

import Mathlib
import Definitions.hex_b9.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIdempotentElemIdemSf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.SchurExt
open scoped ContDiff Topology
namespace GlobalTheory.SchurExt
variable {E : Type} [Field E] [NumberField E]
end GlobalTheory.SchurExt


