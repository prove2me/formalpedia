-- Prove2me | Definitions.hex_37.hex_33.Def_Development_DiscreteGroups_GlobalIrreducibility_DzStickDefs
-- name    : Development_DiscreteGroups_GlobalIrreducibility_DzStickDefs
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T14:00:35.906286+00:00
-- url     : https://prove2.me/theorems/3733eb54-d234-5d84-89a7-b5346e134ffd
-- title:
--   Dz Stick Defs
-- statement:
--   Definitions and structural lemmas for Dz Stick Defs, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzStickDefs.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace DiscreteGroups.sglob.Stick
open NumberField IsDedekindDomain nonZeroDivisors
universe u
def dsum (p a : ℕ) : ℕ := (Nat.digits p a).sum
def psi (p : ℕ) [Fact p.Prime] (k : Type*) [Field k] [Algebra (ZMod p) k] {A : Type*} [CommRing A]
    (ζ : A) (hζ : ζ ^ p = 1) : AddChar k A :=
  (AddChar.zmodChar p hζ).compAddMonoidHom (Algebra.trace (ZMod p) k).toAddMonoidHom
structure GSDatum (p f : ℕ) [Fact p.Prime] (k : Type*) [Field k] [Fintype k] [Algebra (ZMod p) k]
    (A : Type*) [CommRing A] [IsDedekindDomain A] (Q : HeightOneSpectrum A) where
  card_eq : Fintype.card k = p ^ f
  ι : k →+* A ⧸ Q.asIdeal
  ω : MulChar k A
  mk_ω : ∀ x, Ideal.Quotient.mk Q.asIdeal (ω x) = ι x
  ζ : A
  prim : IsPrimitiveRoot ζ p
namespace GSDatum
variable {p f : ℕ} [Fact p.Prime] {k : Type*} [Field k] [Fintype k] [Algebra (ZMod p) k]
  {A : Type*} [CommRing A] [IsDedekindDomain A] {Q : HeightOneSpectrum A}
def ψ (D : GSDatum p f k A Q) : AddChar k A := psi p k D.ζ D.prim.pow_eq_one
def g (D : GSDatum p f k A Q) (a : ℕ) : A := gaussSum (D.ω ^ a)⁻¹ D.ψ
end GSDatum
end DiscreteGroups.sglob.Stick


