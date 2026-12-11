-- Prove2me | solution 1 for GlobalTheory.Poinc.ThetaOne.fe_from_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-11T18:08:02.718338+00:00
-- url     : https://prove2.me/submissions/42113b4a-60c2-4601-8147-015bc96e276f

import Mathlib
import Definitions.hex_5f.hex_d4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsChartMember
import Definitions.hex_94.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExpansionBijectiveOverFields
import Definitions.hex_93.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TwistedPrincipalPolarisationSectionsBaseChange
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_dd.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueScalar
import Theorems.hex_94.hex_d3.Thm_ReciprocityTheory_ChartRestriction_G_DVR_gen_fe


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.TorRef
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.Poinc GlobalTheory.Poinc.ThetaOne
open GlobalTheory.FieldBaseChange ReciprocityTheory.ChartRestriction.G.DVR
variable {V₁ : Type} [CommRing V₁] [IsDomain V₁]
namespace GlobalTheory.Poinc.ThetaOne
theorem _root_.solution (hG : GlobalFnsSt) (D : DegPre V₁) (F : Type) [Field F] [Algebra (FractionRing V₁) F]
    (th : Fam D F 1) (mu : D.X) :
    ∃ u : LB.Gen (LB.LinComb D.P.L (DegPre.deltaφ D F 1 0 mu) (DegPre.deltaε 1)), u.IsGen ∧
      LB.Gen.Corr D.P.L _ _ _ _ (LB.pullGen D.P.L _ _ u (DegPre.zF D F).left) (DegPre.famMult D F 1 mu 0) ∧
      GeneratorPullback.SecRel D.P.L (DegPre.famφ D F (0 + 1 • mu)) (DegPre.famε 1) (th.s (0 + 1 • mu))
        (DegPre.famφ D F 0) (DegPre.famε 1) (th.s 0) (DegPre.trF D F mu).left
        (DegPre.deltaφ D F 1 0 mu) (DegPre.deltaε 1) u := by
  obtain ⟨u, hu, hc⟩ := (gen_fe (D := D) (F := F) hG 1 mu 0).1
  exact ⟨u, hu, hc, th.fe mu 0 u hu hc⟩
end GlobalTheory.Poinc.ThetaOne
