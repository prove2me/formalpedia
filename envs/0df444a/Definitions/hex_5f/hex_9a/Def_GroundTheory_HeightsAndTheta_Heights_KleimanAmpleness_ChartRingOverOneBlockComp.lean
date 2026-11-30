-- Prove2me | Definitions.hex_5f.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ChartRingOverOneBlockComp
-- name    : GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ChartRingOverOneBlockComp
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T00:49:12.932907+00:00
-- url     : https://prove2.me/theorems/5f9a685b-af54-5186-a17d-cbf692f26910
-- title:
--   Chart Ring Over One Block Comp
-- statement:
--   Definitions and structural lemmas for Chart Ring Over One Block Comp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/ChartRingOverOneBlockComp.lean

import Mathlib
import Definitions.hex_15.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsLastExtra
import Definitions.hex_79.hex_7c.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsLastRest
import Definitions.hex_38.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_OneMemSecOverZero
import Definitions.hex_23.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsSumEqOneOfMulEqOne
import Definitions.hex_08.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_AssemblyBase
import Definitions.hex_e6.hex_84.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PGraphClosed
import Definitions.hex_de.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ChartRingOverOneBlockEqAlt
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
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver secOver GeneratesOver)
section Points
variable {F : Type} [Field F] {Ω : Type} [Field Ω] [Algebra F Ω]
end Points
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization


