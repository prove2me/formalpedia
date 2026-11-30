-- Prove2me | Definitions.hex_cf.hex_10.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_MIdealOverOneBlockEq
-- name    : GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_MIdealOverOneBlockEq
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T23:55:34.053369+00:00
-- url     : https://prove2.me/theorems/cf10b9a2-a9a0-50e6-9144-50f3c8ea1fa9
-- title:
--   MIdeal Over One Block Eq
-- statement:
--   Definitions and structural lemmas for MIdeal Over One Block Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/MIdealOverOneBlockEq.lean

import Mathlib
import Definitions.hex_31.hex_a2.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_OneBlockPnPt
import Definitions.hex_d3.hex_0e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_MemMIdealOverIff
import Definitions.hex_9e.hex_7b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ChartRingOverOneBlockEqChartRing
import Definitions.hex_7f.hex_1a.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PPointDegreePos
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
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (mConeMapOver mIdealOver chartRingOver)
noncomputable section
section Units
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω]
end Units
end
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization


