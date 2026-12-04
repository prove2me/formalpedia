-- Prove2me | Definitions.hex_2f.hex_e8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_HcGalIdx
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_HcGalIdx
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T23:56:34.896853+00:00
-- url     : https://prove2.me/theorems/2fe88e88-bdde-5273-b9f7-d78c8632a528
-- title:
--   Hc Gal Idx
-- statement:
--   Definitions and structural lemmas for Hc Gal Idx, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LevelCohomology/HcGalIdx.lean

import Definitions.hex_32.hex_98.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LevelCohomology_HcDefs
import Definitions.hex_15.hex_4a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_Places
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module UpperTheory.V UpperTheory.V.X
namespace UpperTheory.V.X.GaloisIndexPlaces
theorem prime_p {l : ℕ} (hl : l.Prime) : Prime ((l : ℕ) : 𝓞 ℚ) := by
  have h : Prime (l : ℤ) := Nat.prime_iff_prime_int.mp hl
  rw [← MulEquiv.prime_iff Rat.ringOfIntegersEquiv, map_natCast]
  exact h
noncomputable def vQ (l : ℕ) (hl : l.Prime) : HeightOneSpectrum (𝓞 ℚ) where
  asIdeal := Ideal.span {((l : ℕ) : 𝓞 ℚ)}
  isPrime := (Ideal.span_singleton_prime (prime_p hl).ne_zero).mpr (prime_p hl)
  ne_bot := by rw [Ne, Ideal.span_singleton_eq_bot]; exact (prime_p hl).ne_zero
end UpperTheory.V.X.GaloisIndexPlaces


