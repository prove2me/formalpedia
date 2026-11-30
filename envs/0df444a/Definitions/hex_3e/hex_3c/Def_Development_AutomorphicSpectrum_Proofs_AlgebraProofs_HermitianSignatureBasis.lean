-- Prove2me | Definitions.hex_3e.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HermitianSignatureBasis
-- name    : Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HermitianSignatureBasis
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T10:28:05.131878+00:00
-- url     : https://prove2.me/theorems/3e3ca706-99d5-40cd-b388-eb38adc9cdec
-- title:
--   Hermitian Signature Basis
-- statement:
--   Definitions and structural lemmas for Hermitian Signature Basis, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/HermitianSignatureBasis.lean

import Mathlib
import Definitions.hex_e8.hex_74.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LinearIndependentEigProj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Flat.AdaptedEx
section Main
variable {E : Type} [Field E] [NumberField E] {K W : Type} [Field K] [AddCommGroup W] [Module K W]
  {ρ : 𝓞 E →+* Module.End K W} {ρH : 𝓞 E →+* Module.End K (W × Module.Dual K W)}
end Main
end GlobalTheory.CompanionTheory.Ar.Flat.AdaptedEx


