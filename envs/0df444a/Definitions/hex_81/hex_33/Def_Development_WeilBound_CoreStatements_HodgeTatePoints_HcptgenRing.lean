-- Prove2me | Definitions.hex_81.hex_33.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HcptgenRing
-- name    : Development_WeilBound_CoreStatements_HodgeTatePoints_HcptgenRing
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T08:39:36.426222+00:00
-- url     : https://prove2.me/theorems/81331051-df59-5824-ad02-79422f8b7481
-- title:
--   Hcptgen Ring
-- statement:
--   Definitions and structural lemmas for Hcptgen Ring, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/HcptgenRing.lean

import Mathlib
import Definitions.hex_d0.hex_18.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TrivFlagMod
import Definitions.hex_60.hex_6c.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PGenericProjClosureDivisor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PositivityTheory.HtPt.Hcptgen
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles
variable {o : Type} [CommRing o] {Ω : Type} [Field Ω] [Algebra o Ω] {K : Type} [Fintype K] {J : K → Type}
end PositivityTheory.HtPt.Hcptgen


