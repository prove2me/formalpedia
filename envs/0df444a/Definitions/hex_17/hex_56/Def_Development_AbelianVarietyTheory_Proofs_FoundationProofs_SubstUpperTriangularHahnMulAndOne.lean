-- Prove2me | Definitions.hex_17.hex_56.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SubstUpperTriangularHahnMulAndOne
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_SubstUpperTriangularHahnMulAndOne
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T11:29:39.143667+00:00
-- url     : https://prove2.me/theorems/1756d056-26c7-5ece-a72e-3caeeb71a3d3
-- title:
--   Subst Upper Triangular Hahn Mul And One
-- statement:
--   Definitions and structural lemmas for Subst Upper Triangular Hahn Mul And One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/SubstUpperTriangularHahnMulAndOne.lean

import Mathlib
import Definitions.hex_6c.hex_f3.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsRootOfIsAlgClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.KZ GlobalTheory.CyclotomicQExpansion
namespace GlobalTheory.CyclotomicQExpansion
section Character
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosed Ω] (ε : Ω →+* ℂ)
end Character
section Coeff
variable {R : Type*} [CommRing R]
end Coeff
end GlobalTheory.CyclotomicQExpansion


