-- Prove2me | Definitions.hex_68.hex_20.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnramifiedLocalDualPairSwapHermitianAdjoint
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_UnramifiedLocalDualPairSwapHermitianAdjoint
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T11:57:53.831473+00:00
-- url     : https://prove2.me/theorems/68203ad0-6ab7-54b9-a868-8fcff3a09b2b
-- title:
--   Unramified Local Dual Pair Swap Hermitian Adjoint
-- statement:
--   Definitions and structural lemmas for Unramified Local Dual Pair Swap Hermitian Adjoint, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/UnramifiedLocalDualPairSwapHermitianAdjoint.lean

import Mathlib
import Definitions.hex_f5.hex_5e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HoweUnram_eefddb7069b11965
import Definitions.hex_42.hex_37.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemIntMat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
namespace GlobalTheory.Hk3.HoweSwap
variable {L : Type} [Field L]
def adj (σ : L →+* L) {n n' : ℕ} (JS : GL (Fin n) L) (JT : GL (Fin n') L) (X : Matrix (Fin n) (Fin n') L) :
    Matrix (Fin n') (Fin n) L :=
  ((JT⁻¹ : GL (Fin n') L) : Matrix (Fin n') (Fin n') L) * Formalism.UG.cT σ X * (JS : Matrix (Fin n) (Fin n) L)
end GlobalTheory.Hk3.HoweSwap
namespace GlobalTheory.Hk3.HoweSwap
variable {L : Type} [Field L]
variable [Valued L (WithZero (Multiplicative ℤ))]
end GlobalTheory.Hk3.HoweSwap
namespace GlobalTheory.Hk3.HoweSwap
end GlobalTheory.Hk3.HoweSwap


