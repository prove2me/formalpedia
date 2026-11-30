-- Prove2me | Definitions.hex_0d.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraMapQuotBijective
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraMapQuotBijective
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T11:46:46.850039+00:00
-- url     : https://prove2.me/theorems/0d741872-70b7-49ed-b78d-5a28d90b6222
-- title:
--   Algebra Map Quot Bijective
-- statement:
--   Definitions and structural lemmas for Algebra Map Quot Bijective, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlgebraMapQuotBijective.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
namespace GlobalTheory
namespace DedekindCodimG
variable {k A : Type} [Field k] [IsAlgClosed k] [CommRing A] [IsDedekindDomain A] [Algebra k A]
  [Algebra.FiniteType k A]
end DedekindCodimG
end GlobalTheory
namespace GlobalTheory
namespace DedekindCodimG
variable {k A : Type} [Field k] [IsAlgClosed k] [CommRing A] [IsDedekindDomain A] [Algebra k A]
  [Algebra.FiniteType k A]
end DedekindCodimG
end GlobalTheory


