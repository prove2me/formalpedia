-- Prove2me | Definitions.hex_3b.hex_f5.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsScalarMulMemChartRingOver
-- name    : GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsScalarMulMemChartRingOver
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T00:19:52.614617+00:00
-- url     : https://prove2.me/theorems/3bf5ba09-66ad-5de7-af41-55f096313baa
-- title:
--   Exists Scalar Mul Mem Chart Ring Over
-- statement:
--   Definitions and structural lemmas for Exists Scalar Mul Mem Chart Ring Over, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ExistsScalarMulMemChartRingOver.lean

import Mathlib
import Definitions.hex_b5.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsMoreRest
import Definitions.hex_9e.hex_7b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ChartRingOverOneBlockEqChartRing
import Definitions.hex_7e.hex_28.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ZpowMemSubringOfInvMem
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
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver)
section GenericFibre
variable {S : Type} [CommRing S] {F : Type} [Field F] [Algebra S F] {Ω : Type} [Field Ω] [Algebra S Ω]
  [Algebra F Ω] [IsScalarTower S F Ω]
end GenericFibre
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization


