-- Prove2me | Definitions.hex_26.hex_9d.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_ComplexWhittaker_KTypeExist
-- name    : GroundTheory_AutomorphicForms_ArchimedeanWhittaker_ComplexWhittaker_KTypeExist
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T08:44:54.805387+00:00
-- url     : https://prove2.me/theorems/269dbdd2-f9d4-4363-8e45-f6194c4970ef
-- title:
--   KType Exist
-- statement:
--   Definitions and structural lemmas for KType Exist, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ArchimedeanWhittaker/ComplexWhittaker/KTypeExist.lean

import Mathlib
import Definitions.hex_31.hex_20.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_ComplexWhittaker_MultOneC
import Definitions.hex_6b.hex_31.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_ComplexWhittaker_PeterWeyl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GroundTheory.Automorphic.ArchWhittakerC
namespace KT
open Matrix MeasureTheory Complex Finset
open scoped Matrix.Norms.L2Operator InnerProductSpace ComplexConjugate
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (σ : UnitaryRep GL2C H)
end KT
end GroundTheory.Automorphic.ArchWhittakerC


