-- Prove2me | solution 1 for GlobalTheory.Poinc.ThetaOne.eq_of_term_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T10:30:47.491159+00:00
-- url     : https://prove2.me/submissions/17ebedb1-c129-4b5c-a722-75006f2101fe

import Mathlib
import Definitions.hex_5f.hex_d4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsChartMember
import Definitions.hex_94.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExpansionBijectiveOverFields
import Definitions.hex_93.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TwistedPrincipalPolarisationSectionsBaseChange
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_dd.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueScalar
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_PsiScalIn_key
import Theorems.hex_2b.hex_04.Thm_GlobalTheory_TranslMove_secRel_iff
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_94.hex_d3.Thm_ReciprocityTheory_ChartRestriction_G_DVR_gen_fe
import Theorems.hex_ce.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_secRel_iff
import Theorems.hex_79.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_sec_ext_val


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
    {th th' : Fam D F 1} (h : th.s 0 = th'.s 0) : th = th' := by
  refine fam_ext fun β => ?_
  have key : ∀ x, x = 0 + 1 • β → ∀ j, (th.s x).f j = (th'.s x).f j := by
    rintro x rfl j
    have hL := D.P.isLB
    obtain ⟨u, hu, hc⟩ := (gen_fe (D := D) (F := F) hG 1 β 0).1
    refine sec_ext_val hL (fun y J hJ => ?_) j
    rw [(secRel_iff hL _ _ _ _ _ _ _ _ _ u).1 (th.fe β 0 u hu hc) _ _ y J hJ,
      (secRel_iff hL _ _ _ _ _ _ _ _ _ u).1 (th'.fe β 0 u hu hc) _ _ y J hJ, h]
  exact key β (by rw [zero_add, one_smul])
end GlobalTheory.Poinc.ThetaOne
