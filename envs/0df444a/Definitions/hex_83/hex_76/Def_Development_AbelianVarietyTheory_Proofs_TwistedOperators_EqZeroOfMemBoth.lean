-- Prove2me | Definitions.hex_83.hex_76.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EqZeroOfMemBoth
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_EqZeroOfMemBoth
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-27T09:40:39.767425+00:00
-- url     : https://prove2.me/theorems/8376f9fc-5230-4f03-a082-7082190c3441
-- title:
--   Eq Zero Of Mem Both
-- statement:
--   Definitions and structural lemmas for Eq Zero Of Mem Both, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/EqZeroOfMemBoth.lean

import Mathlib
import Definitions.hex_41.hex_60.Def_Formalism_LocalToGlobal_IndefiniteReal_NormalDecomposition_DecompOfNormalStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped InnerProductSpace
noncomputable section
namespace GlobalTheory.OntoLinAlg
open Formalism.IndefR.U2
variable {I A B : Type} [NormedAddCommGroup A] [InnerProductSpace ℂ A] [FiniteDimensional ℂ A]
  [NormedAddCommGroup B] [InnerProductSpace ℂ B] [FiniteDimensional ℂ B]
end GlobalTheory.OntoLinAlg


