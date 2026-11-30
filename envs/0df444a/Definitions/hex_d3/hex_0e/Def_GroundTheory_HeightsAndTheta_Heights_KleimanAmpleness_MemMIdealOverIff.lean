-- Prove2me | Definitions.hex_d3.hex_0e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_MemMIdealOverIff
-- name    : GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_MemMIdealOverIff
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T23:43:03.017395+00:00
-- url     : https://prove2.me/theorems/d30ed825-5828-55e4-8395-3b551aece3cf
-- title:
--   Mem MIdeal Over Iff
-- statement:
--   Definitions and structural lemmas for Mem MIdeal Over Iff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/MemMIdealOverIff.lean

import Mathlib
import Definitions.hex_5a.hex_f8.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTerSide
import Definitions.hex_ae.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PPrimeFiltrationPoint
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mConeMapOver mIdealOver)
noncomputable section
section Homog
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω]
end Homog
end
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization


