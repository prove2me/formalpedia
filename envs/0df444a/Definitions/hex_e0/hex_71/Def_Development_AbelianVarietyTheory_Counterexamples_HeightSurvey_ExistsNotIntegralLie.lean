-- Prove2me | Definitions.hex_e0.hex_71.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_ExistsNotIntegralLie
-- name    : Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_ExistsNotIntegralLie
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T23:20:11.982594+00:00
-- url     : https://prove2.me/theorems/e0717eaa-43a6-5715-9520-d6dd27cd9c2e
-- title:
--   Exists Not Integral Lie
-- statement:
--   Definitions and structural lemmas for Exists Not Integral Lie, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/HeightSurvey/ExistsNotIntegralLie.lean

import Mathlib
import Definitions.hex_88.hex_6a.Def_Formalism_LocalToGlobal_ProjectiveLattices_IntFrames
import Definitions.hex_da.hex_f5.Def_Formalism_LocalToGlobal_ProjectiveLattices_LieFreePf
import Definitions.hex_d1.hex_8b.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThetaFramePf
import Definitions.hex_20.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_CubePullbacks_CubePull
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_a3.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FramedPointFieldFromTestRing
import Definitions.hex_6f.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IntegralLatticeStructureUnique
import Definitions.hex_7d.hex_36.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ThetaFrameAllOfThetaFrame
import Definitions.hex_e0.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsTanAtOfGenericFibre
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_c3.hex_89.Thm_GlobalTheory_ThetaFrameCompare_isGenAt_scalSec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace GlobalTheory.NonIntegralFrameExample
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.ThetaFrameCompare
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  (Xo : Moduli Dw l) (c : Coeff l)
variable {Xo c}
def rescale {S : Type} [Field S] [Algebra c.F S] (y : FrPt Xo c S) (a : Sˣ) : FrPt Xo c S :=
  { y with s := scalSec y.x (a : S) y.s, gen := isGenAt_scalSec y.gen a }
end GlobalTheory.NonIntegralFrameExample


