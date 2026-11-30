-- Prove2me | Definitions.hex_b8.hex_33.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_NormDetLeFactorialMulProd
-- name    : Development_AutomorphicSpectrum_Proofs_TwistedProofs_NormDetLeFactorialMulProd
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T10:42:19.886475+00:00
-- url     : https://prove2.me/theorems/b833fe52-9e89-407b-a200-46aea27e2094
-- title:
--   Norm Det Le Factorial Mul Prod
-- statement:
--   Definitions and structural lemmas for Norm Det Le Factorial Mul Prod, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/TwistedProofs/NormDetLeFactorialMulProd.lean

import Mathlib
import Definitions.hex_0e.hex_65.Def_Formalism_LatticeRigidity_HeightMinimum_PackingCountGeometricMean
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ENNReal
namespace GlobalTheory.CompanionTheory.Twist.FullRank
variable {E : Type} [Field E] {ι : Type} [Fintype ι] {a : ℕ}
noncomputable def rowMap (ε : ι → E →+* ℂ) (A : ι → Matrix (Fin a) (Fin a) ℂ) (v : Fin a → E) :
    ι → Fin a → ℂ :=
  fun i => (fun j => ε i (v j)) ᵥ* A i
end GlobalTheory.CompanionTheory.Twist.FullRank


