-- Prove2me | Definitions.hex_7f.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KummerAlgebraZmodTorsorBijective
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_KummerAlgebraZmodTorsorBijective
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T12:07:42.094607+00:00
-- url     : https://prove2.me/theorems/7ffd23b4-cb21-41c6-abf1-46923fce6786
-- title:
--   Kummer Algebra Zmod Torsor Bijective
-- statement:
--   Definitions and structural lemmas for Kummer Algebra Zmod Torsor Bijective, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KummerAlgebraZmodTorsorBijective.lean

import Mathlib
import Definitions.hex_ec.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlgebraMapEqMk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.KummerTorsor
open GlobalTheory.KummerAlg
section
variable {B : Type} [CommRing B] {L : Type} [AddCommGroup L] [Module B L] {n : ℕ}
  (φ : MultilinearMap B (fun _ : Fin (n + 1) => L) B)
def T (c : L →₀ B) (j : ℕ) : Alg φ ⊗[B] Alg φ :=
  c.sum fun f a => a • ((gen φ f ^ (n + 1 - j)) ⊗ₜ[B] (gen φ f ^ j))
end
section
variable {B : Type} [CommRing B] {L : Type} [AddCommGroup L] [Module B L] {n : ℕ}
  (φ : MultilinearMap B (fun _ : Fin (n + 1) => L) B)
def ev (ζ : B) (hζ : ζ ^ (n + 1) = 1) (g : Multiplicative (ZMod (n + 1))) :
    Alg φ ⊗[B] Alg φ →ₐ[B] Alg φ :=
  Algebra.TensorProduct.productMap (AlgHom.id B (Alg φ)) (act φ ζ hζ g).toAlgHom
def E (c : L →₀ B) (s w : B) : Alg φ ⊗[B] Alg φ :=
  s • ∑ j ∈ Finset.range (n + 1), w ^ j • T φ c j
end
section
variable {B : Type} [CommRing B] {L : Type} [AddCommGroup L] [Module B L] {n : ℕ}
  (φ : MultilinearMap B (fun _ : Fin (n + 1) => L) B)
end
section
variable {B : Type} [CommRing B] {L : Type} [AddCommGroup L] [Module B L] {n : ℕ}
  (φ : MultilinearMap B (fun _ : Fin (n + 1) => L) B)
end
end GlobalTheory.KummerTorsor


