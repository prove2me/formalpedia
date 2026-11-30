-- Prove2me | Definitions.hex_73.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimitiveDerivationPairing
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimitiveDerivationPairing
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T09:51:35.219167+00:00
-- url     : https://prove2.me/theorems/73f3a6d2-531b-4393-bd66-7111a1c013af
-- title:
--   Primitive Derivation Pairing
-- statement:
--   Definitions and structural lemmas for Primitive Derivation Pairing, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/PrimitiveDerivationPairing.lean

import Mathlib
import Definitions.hex_b8.hex_16.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_MemPrimitiveTensorsIffIsPrimitiveElem
import Definitions.hex_72.hex_30.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FrobeniusStableSubspaceElementStatement
import Definitions.hex_15.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SubspaceContainsUnitStatement
import Definitions.hex_0d.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_NilpotentDerivationRankStatement
import Definitions.hex_e7.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MultiplicativeDerivationRankStatement
import Definitions.hex_41.hex_03.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimitiveElementPowersIndepStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
namespace GlobalTheory.CompanionTheory.Ar.HopfCount
open Coalgebra GlobalTheory WithConv
section dual
variable {k : Type} [Field k] {A : Type} [CommRing A] [HopfAlgebra k A] [Coalgebra.IsCocomm k A]
  [Module.Finite k A]
noncomputable def dualDer (f : A) (hf : comul (R := k) f = f ⊗ₜ[k] (1 : A) + (1 : A) ⊗ₜ[k] f) :
    Derivation k (CartierDual k A) (CartierDual k A) :=
  Derivation.mk' (CartierDual.transpose (LinearMap.mulLeft k f)) (by
    intro a b
    refine CartierDual.ext_apply fun c => ?_
    have h : ∀ t : A ⊗[k] A, CartierDual.pair k A A (a ⊗ₜ b) ((f ⊗ₜ[k] (1 : A) + (1 : A) ⊗ₜ[k] f) * t) =
        CartierDual.pair k A A ((CartierDual.transpose (LinearMap.mulLeft k f) a) ⊗ₜ b) t +
        CartierDual.pair k A A (a ⊗ₜ (CartierDual.transpose (LinearMap.mulLeft k f) b)) t := by
      intro t
      induction t with
      | zero => simp
      | add x y hx hy => simp only [mul_add, map_add, hx, hy]; ring
      | tmul c d => simp [add_mul]
    have h2 := h (comul (R := k) c)
    rw [← hf, ← Bialgebra.comul_mul] at h2
    change (a * b) (f * c) = (a * CartierDual.transpose (LinearMap.mulLeft k f) b +
      b * CartierDual.transpose (LinearMap.mulLeft k f) a) c
    rw [mul_comm b, CartierDual.mul_apply a b (f * c), h2, ← CartierDual.mul_apply, ← CartierDual.mul_apply]
    simp [add_comm])
end dual
end GlobalTheory.CompanionTheory.Ar.HopfCount
namespace GlobalTheory.CompanionTheory.Ar.HopfCount
open Coalgebra
section
variable {k : Type} [Field k] {A : Type} [CommRing A] [HopfAlgebra k A]
end
end GlobalTheory.CompanionTheory.Ar.HopfCount


