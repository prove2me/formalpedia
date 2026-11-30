-- Prove2me | Definitions.hex_8c.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlatOfFlatSpecialFibre
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlatOfFlatSpecialFibre
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T09:51:35.475945+00:00
-- url     : https://prove2.me/theorems/8cf48838-6c5d-4ccc-8896-13f88763fba0
-- title:
--   Flat Of Flat Special Fibre
-- statement:
--   Definitions and structural lemmas for Flat Of Flat Special Fibre, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FlatOfFlatSpecialFibre.lean

import Mathlib
import Definitions.hex_6a.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ModuleFlatOfFlatAndFibreFlatStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
namespace GlobalTheory.CompanionTheory.FinAlgFlat
noncomputable abbrev fibreMap (R k A B : Type*) [CommRing R] [CommRing k] [CommRing A] [CommRing B]
    [Algebra R k] [Algebra R A] [Algebra R B] [Algebra A B] [IsScalarTower R A B] :
    k ⊗[R] A →+* k ⊗[R] B :=
  (Algebra.TensorProduct.map (AlgHom.id R k) (IsScalarTower.toAlgHom R A B)).toRingHom
end GlobalTheory.CompanionTheory.FinAlgFlat
namespace GlobalTheory.CompanionTheory.FinAlgFlat
end GlobalTheory.CompanionTheory.FinAlgFlat


