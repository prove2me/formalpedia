-- Prove2me | Definitions.hex_15.hex_71.Def_GroundTheory_GlobalFields_GlobalReciprocity_PrimesAbove
-- name    : GroundTheory_GlobalFields_GlobalReciprocity_PrimesAbove
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T09:22:34.907482+00:00
-- url     : https://prove2.me/theorems/1571b22a-46c5-51ce-96f5-d4da04a21ec2
-- title:
--   Primes Above
-- statement:
--   Definitions and structural lemmas for Primes Above, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/GlobalReciprocity/PrimesAbove.lean

import Mathlib
import Definitions.hex_82.hex_7c.Def_GroundTheory_GlobalFields_GlobalReciprocity_NormSquare
import Definitions.hex_1e.hex_57.Def_GroundTheory_GlobalFields_CyclotomicCharacters_DegreeDecomposition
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
open IsDedekindDomain NumberField IntermediateField
open scoped Pointwise
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
namespace FiniteSubfield
variable (P : Ideal (𝓞 ℚ̄)) [P.IsPrime] (hP : P ≠ ⊥)
def placeBelow (F : FiniteSubfield) : HeightOneSpectrum (𝓞 F.1) where
  asIdeal := P.comap (algebraMap (𝓞 F.1) (𝓞 ℚ̄))
  isPrime := Ideal.comap_isPrime _ _
  ne_bot := fun h ↦ hP (Ideal.eq_bot_of_comap_eq_bot h)
theorem placeBelow_asIdeal (F : FiniteSubfield) :
    (placeBelow P hP F).asIdeal = P.comap (algebraMap (𝓞 F.1) (𝓞 ℚ̄)) :=
  rfl
instance liesOver_placeBelow {F E : FiniteSubfield} [Fact (F ≤ E)] :
    (placeBelow P hP E).asIdeal.LiesOver (placeBelow P hP F).asIdeal :=
  ⟨by
    rw [Ideal.under, placeBelow_asIdeal, placeBelow_asIdeal, Ideal.comap_comap]
    rfl⟩
variable {P}
variable (P)
end FiniteSubfield
end
end GroundTheory.Global


