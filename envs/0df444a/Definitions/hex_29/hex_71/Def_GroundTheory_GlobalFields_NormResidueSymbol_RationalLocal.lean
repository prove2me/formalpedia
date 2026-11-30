-- Prove2me | Definitions.hex_29.hex_71.Def_GroundTheory_GlobalFields_NormResidueSymbol_RationalLocal
-- name    : GroundTheory_GlobalFields_NormResidueSymbol_RationalLocal
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T14:20:10.711007+00:00
-- url     : https://prove2.me/theorems/29718dcb-4d52-5db5-a5e7-d339846eb9e4
-- title:
--   Rational Local
-- statement:
--   Definitions and structural lemmas for Rational Local, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/NormResidueSymbol/RationalLocal.lean

import Mathlib
import Definitions.hex_8e.hex_e1.Def_GroundTheory_GlobalFields_NormResidueSymbol_RangeFiniteLocalNormLeKerLocalSymbol
import Definitions.hex_8d.hex_5a.Def_GroundTheory_LocalFields_ExplicitQp
import Definitions.hex_3d.hex_07.Def_GroundTheory_LocalFields_LocalArtinTransport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
namespace GroundTheory.Global
open IsDedekindDomain NumberField
noncomputable section
namespace RationalSymbol
abbrev prime (v : HeightOneSpectrum (𝓞 ℚ)) : ℕ := Rat.HeightOneSpectrum.primesEquiv v
instance (v : HeightOneSpectrum (𝓞 ℚ)) : Fact (prime v).Prime :=
  ⟨(Rat.HeightOneSpectrum.primesEquiv v).2⟩
variable (v : HeightOneSpectrum (𝓞 ℚ))
abbrev padicRingEquiv : v.adicCompletion ℚ ≃+* ℚ_[prime v] :=
  RingEquivClass.toRingEquiv (Rat.HeightOneSpectrum.adicCompletion.padicEquiv v)
def closureEquiv :
    AlgebraicClosure (v.adicCompletion ℚ) ≃+* AlgebraicClosure ℚ_[prime v] :=
  IsAlgClosure.equivOfEquiv _ _ (padicRingEquiv v)
section Symbol
open SemiLocal
variable (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L] [IsMulCommutative (L ≃ₐ[ℚ] L)]
end Symbol
end RationalSymbol
end
end GroundTheory.Global


