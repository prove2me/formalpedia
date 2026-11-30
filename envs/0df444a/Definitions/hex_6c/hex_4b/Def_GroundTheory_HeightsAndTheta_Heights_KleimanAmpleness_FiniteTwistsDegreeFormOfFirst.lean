-- Prove2me | Definitions.hex_6c.hex_4b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_FiniteTwistsDegreeFormOfFirst
-- name    : GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_FiniteTwistsDegreeFormOfFirst
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T23:32:04.024134+00:00
-- url     : https://prove2.me/theorems/6c4bbabe-f4df-5105-8d4a-cad03c06f2e8
-- title:
--   Finite Twists Degree Form Of First
-- statement:
--   Definitions and structural lemmas for Finite Twists Degree Form Of First, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/FiniteTwistsDegreeFormOfFirst.lean

import Mathlib
import Definitions.hex_ff.hex_20.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_GenericPointSectionHypotheses
import Definitions.hex_08.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_AssemblyBase
import Definitions.hex_e9.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_SegreJoin
import Definitions.hex_21.hex_a3.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsBisLast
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
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (secOver GeneratesOver)
noncomputable section
section Graded
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω]
end Graded
end
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization


