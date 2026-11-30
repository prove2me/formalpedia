-- Prove2me | Definitions.hex_c6.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqOfEqOnCoprime
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqOfEqOnCoprime
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T08:01:48.610747+00:00
-- url     : https://prove2.me/theorems/c60b71fa-444b-4f3f-adfe-c4f23d1705d9
-- title:
--   Eq Of Eq On Coprime
-- statement:
--   Definitions and structural lemmas for Eq Of Eq On Coprime, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EqOfEqOnCoprime.lean

import Mathlib
import Definitions.hex_17.hex_19.Def_Formalism_GL3MeanSquares_PrimeCountAsymptoticInProgressions
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_30.hex_e9.Def_Formalism_CyclotomicNorms_StatementI
import Definitions.hex_e8.hex_73.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RayPrimes
import Definitions.hex_6b.hex_84.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KroneckerTwoNegEqJacobiSymTwo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset ArithmeticFunction NumberField IsDedekindDomain Filter Topology GlobalTheory.Mem.An Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab
open scoped nonZeroDivisors
namespace GlobalTheory.QuadPrim
def IsPrimQuad (L : ℕ) (f : ℕ → ℂ) : Prop :=
  (∃ ψ : DirichletCharacter ℂ L, ψ.IsPrimitive ∧ ∀ a : ℕ, ψ (a : ZMod L) = f a) ∧
    ∀ a : ℕ, f a = 0 ∨ f a = 1 ∨ f a = -1
end GlobalTheory.QuadPrim


