-- Prove2me | Definitions.hex_5f.hex_dc.Def_GroundTheory_GlobalFields_TateThesis_PrimeSumBounded
-- name    : GroundTheory_GlobalFields_TateThesis_PrimeSumBounded
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T22:56:51.404011+00:00
-- url     : https://prove2.me/theorems/5fdc6645-5949-522e-bfe7-4ae9220ba656
-- title:
--   Prime Sum Bounded
-- statement:
--   Definitions and structural lemmas for Prime Sum Bounded, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/PrimeSumBounded.lean

import Mathlib
import Definitions.hex_72.hex_2f.Def_GroundTheory_GlobalFields_TateThesis_Nonvanishing
import Definitions.hex_b6.hex_60.Def_GroundTheory_GlobalFields_TateThesis_NonvanishingPrimes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Complex Topology Filter Set
namespace GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup
namespace HeckeCharacter
variable (χ : HeckeCharacter K)
def primeSum (s : ℝ) : ℂ :=
  ∑' v : HeightOneSpectrum (𝓞 K), χ.coeffTerm (s : ℂ) v.asIdeal
def primeLogSum (s : ℝ) : ℂ :=
  ∑' v : HeightOneSpectrum (𝓞 K), -Complex.log (1 - χ.coeffTerm (s : ℂ) v.asIdeal)
end HeckeCharacter
end
end GroundTheory.Global


