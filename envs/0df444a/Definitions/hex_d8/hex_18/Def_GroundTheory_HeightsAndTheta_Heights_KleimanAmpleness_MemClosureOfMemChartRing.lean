-- Prove2me | Definitions.hex_d8.hex_18.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_MemClosureOfMemChartRing
-- name    : GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_MemClosureOfMemChartRing
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T23:47:32.158916+00:00
-- url     : https://prove2.me/theorems/d8181a92-ac02-44b2-add4-bdfa4611dec1
-- title:
--   Mem Closure Of Mem Chart Ring
-- statement:
--   Definitions and structural lemmas for Mem Closure Of Mem Chart Ring, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/MemClosureOfMemChartRing.lean

import Mathlib
import Definitions.hex_bf.hex_00.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_IsGraphGenTwistBundleZero
import Definitions.hex_2a.hex_4b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsExtraTer
import Definitions.hex_47.hex_07.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsTerAlt
import Definitions.hex_47.hex_ac.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsRestAlt
import Definitions.hex_ca.hex_29.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsExtraTail
import Definitions.hex_79.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsLastRest
import Definitions.hex_c6.hex_47.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsMoreTer
import Definitions.hex_ce.hex_e7.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ObjectsAlt
import Definitions.hex_2b.hex_26.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsLastTer
import Definitions.hex_39.hex_ca.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsLastSide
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
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver)
noncomputable section
section Points
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω] {N : ℕ}
end Points
end
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization


