-- Prove2me | Definitions.hex_73.hex_62.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_MatchingNotVacuous
-- name    : Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_MatchingNotVacuous
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T11:54:02.199064+00:00
-- url     : https://prove2.me/theorems/7362d750-6321-5eaa-8b7c-8c2dccad309b
-- title:
--   Matching Not Vacuous
-- statement:
--   Definitions and structural lemmas for Matching Not Vacuous, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/HeightSurvey/MatchingNotVacuous.lean

import Mathlib
import Definitions.hex_d1.hex_8b.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThetaFramePf
import Definitions.hex_20.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_CubePullbacks_CubePull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.ThetaFrameCheck
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
variable (Xo : Moduli Dw l) (c : Coeff l)
variable {Xo}
end GlobalTheory.ThetaFrameCheck


