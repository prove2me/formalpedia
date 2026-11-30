-- Prove2me | Definitions.hex_9b.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_FrameSymmetryIffPullback
-- name    : Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_FrameSymmetryIffPullback
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T04:48:55.508956+00:00
-- url     : https://prove2.me/theorems/9b5b7ca2-c1a1-4e07-a63f-7936c15e360a
-- title:
--   Frame Symmetry Iff Pullback
-- statement:
--   Definitions and structural lemmas for Frame Symmetry Iff Pullback, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FormalGroupCharts/FrameSymmetryIffPullback.lean

import Mathlib
import Definitions.hex_39.hex_12.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermCut
import Definitions.hex_b5.hex_70.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_GermBGen
import Definitions.hex_04.hex_74.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ChartPrimTrPfA
import Definitions.hex_16.hex_06.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_IntChartPf
import Definitions.hex_90.hex_86.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ExistsTruncatedIntegralChart
import Definitions.hex_c3.hex_8c.Def_Formalism_LocalToGlobal_ProjectiveLattices_PlaceBelow
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS Pt ev pt comp1 FGLaw)
open MvPolynomial (X)
noncomputable section
namespace GlobalTheory.FrameSym
section Val
variable {X X' Y : Scheme.{0}} {L : LB X} {L' : LB X'} {F : X' ⟶ X} {K K₁ : Type} [Fintype K] [Fintype K₁]
def scale (φ : K → (Y ⟶ X)) (ε : K → ℤ) (u : Γ(Y, ⊤)ˣ) (g : LB.Gen (LB.LinComb L φ ε)) : LB.Gen (LB.LinComb L φ ε) :=
  ⟨fun j => res le_top u * g.s j⟩
end Val
end GlobalTheory.FrameSym


