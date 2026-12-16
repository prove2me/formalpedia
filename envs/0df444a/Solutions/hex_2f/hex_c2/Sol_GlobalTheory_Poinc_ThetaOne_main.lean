-- Prove2me | solution 1 for GlobalTheory.Poinc.ThetaOne.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T12:08:44.720451+00:00
-- url     : https://prove2.me/submissions/24a1c06c-21de-46d7-9ecf-f7afb2a9ed8c

import Mathlib
import Definitions.hex_5f.hex_d4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsChartMember
import Definitions.hex_94.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExpansionBijectiveOverFields
import Definitions.hex_93.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_TwistedPrincipalPolarisationSectionsBaseChange
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_dd.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueScalar
import Theorems.hex_c1.hex_82.Thm_GlobalTheory_Poinc_ThetaOne_isPullSecLC_pullTo
import Theorems.hex_a0.hex_40.Thm_GlobalTheory_Poinc_ThetaOne_exists_theta
import Theorems.hex_b7.hex_53.Thm_GlobalTheory_Poinc_ThetaOne_exists_ne_zero
import Theorems.hex_19.hex_40.Thm_GlobalTheory_Poinc_ThetaOne_existsUnique_scalar
import Theorems.hex_40.hex_3e.Thm_GlobalTheory_Poinc_ThetaOne_fe_from_zero
import Theorems.hex_3c.hex_ef.Thm_GlobalTheory_Poinc_ThetaOne_eq_of_term_zero
import Theorems.hex_e5.hex_29.Thm_GlobalTheory_BoxTheta_exists_theta
import Theorems.hex_24.hex_ed.Thm_GlobalTheory_DescentPairing_exists_theta
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_9e.hex_39.Thm_GlobalTheory_Ex_CoordSeries_exists_theta
import Theorems.hex_dd.hex_72.Thm_GlobalTheory_Ex_StepInh_exists_theta
import Theorems.hex_8d.hex_0d.Thm_GlobalTheory_FibreAmple_exists_ne_zero
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_dc.hex_c3.Thm_GlobalTheory_GoodPol_exists_ne_zero
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_8e.hex_0d.Thm_GlobalTheory_KerPow_exists_theta
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_55.hex_fe.Thm_GlobalTheory_ThetaInValues_exists_theta
import Theorems.hex_5e.hex_89.Thm_GlobalTheory_ThetaIntegral_exists_theta
import Theorems.hex_e4.hex_b1.Thm_GlobalTheory_ThetaLarge_exists_theta
import Theorems.hex_86.hex_a9.Thm_GlobalTheory_ThetaScalar_exists_theta
import Theorems.hex_25.hex_33.Thm_GlobalTheory_ThetaUnit_exists_theta
import Theorems.hex_b3.hex_80.Thm_GlobalTheory_TorsionTheta_exists_theta
import Theorems.hex_0a.hex_9d.Thm_GlobalTheory_WeilCube_exists_theta
import Theorems.hex_33.hex_b8.Thm_GlobalTheory_WeilDown_exists_theta
import Theorems.hex_95.hex_28.Thm_GlobalTheory_ZH_ThetaData_exists_theta
import Theorems.hex_04.hex_2b.Thm_GlobalTheory_abelianSchemeLaws_all
import Theorems.hex_43.hex_fb.Thm_ReciprocityTheory_ChartRestriction_G_DVR_exists_ne_zero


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
theorem _root_.solution [IsLocalRing V₁] (hV : IsCN V₁) (D : DegPre V₁) :
    ∃ θ : SecOver D.P.A.hom (LB.LinComb D.P.L (D.famφB 0) (DegPre.famε 1)),
      (∀ (R' : Type) [CommRing R'] (f : V₁ →+* R') θ',
        IsPullSecLC D.P.L (D.famφB 0) (DegPre.famε 1) (snd (Over.mk (Spec.map (CommRingCat.ofHom f))) D.P.A).left θ θ' →
        OneBasisAt D f θ') ∧
      (∀ (K : Type) [Field K] (f : V₁ →+* K), ∃ j, (pullTo D f θ).f j ≠ 0) ∧
      (∀ (F : Type) [Field F] [Algebra (FractionRing V₁) F] (th : Fam D F 1),
        ∃! c : F, famProj D F 1 0 th = c • termF D F 1 0 θ) ∧
      (∀ (F : Type) [Field F] [Algebra (FractionRing V₁) F] (th : Fam D F 1) (mu : D.X),
        ∃ u : LB.Gen (LB.LinComb D.P.L (DegPre.deltaφ D F 1 0 mu) (DegPre.deltaε 1)), u.IsGen ∧
          LB.Gen.Corr D.P.L _ _ _ _ (LB.pullGen D.P.L _ _ u (DegPre.zF D F).left) (DegPre.famMult D F 1 mu 0) ∧
          GeneratorPullback.SecRel D.P.L (DegPre.famφ D F (0 + 1 • mu)) (DegPre.famε 1) (th.s (0 + 1 • mu))
            (DegPre.famφ D F 0) (DegPre.famε 1) (th.s 0) (DegPre.trF D F mu).left
            (DegPre.deltaφ D F 1 0 mu) (DegPre.deltaε 1) u) ∧
      (∀ (F : Type) [Field F] [Algebra (FractionRing V₁) F] (th th' : Fam D F 1), th.s 0 = th'.s 0 → th = th') := by
  have hG : GlobalFnsSt := GlobalTheory.abelianSchemeLaws_all.1.globalFns
  obtain ⟨θ, hθ⟩ := exists_theta hV D
  exact ⟨θ, hθ, fun K _ f => exists_ne_zero D f _ (hθ K f _ (isPullSecLC_pullTo D f θ)),
    fun F _ _ th => existsUnique_scalar D θ hθ F th, fun F _ _ th mu => fe_from_zero hG D F th mu,
    fun F _ _ _ _ h => eq_of_term_zero hG D F h⟩
end GlobalTheory.Poinc.ThetaOne
