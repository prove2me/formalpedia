-- Prove2me | Definitions.hex_1d.hex_20.Def_GroundTheory_GlobalFields_TateThesis_NonvanishingLandau
-- name    : GroundTheory_GlobalFields_TateThesis_NonvanishingLandau
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T22:35:47.332595+00:00
-- url     : https://prove2.me/theorems/1d205ffc-2d60-565e-ae52-3944b0bb0516
-- title:
--   Nonvanishing Landau
-- statement:
--   Definitions and structural lemmas for Nonvanishing Landau, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/NonvanishingLandau.lean

import Mathlib
import Definitions.hex_b6.hex_60.Def_GroundTheory_GlobalFields_TateThesis_NonvanishingPrimes
import Definitions.hex_55.hex_a8.Def_GroundTheory_GlobalFields_TateThesis_NonvanishingDivisorSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField InfinitePlace IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Complex Topology
  Filter Ideal
open scoped ComplexOrder
namespace GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup
namespace HeckeCharacter
variable (χ : HeckeCharacter K)
def twistCoeff (t : ℝ) (J : Ideal (𝓞 K)) : ℂ :=
  χ.coeff J * (absNorm J : ℂ) ^ (-((t : ℂ) * I))
def twistCoeffRe (t : ℝ) (J : Ideal (𝓞 K)) : ℝ :=
  (χ.twistCoeff t J).re
end HeckeCharacter
end
end GroundTheory.Global


