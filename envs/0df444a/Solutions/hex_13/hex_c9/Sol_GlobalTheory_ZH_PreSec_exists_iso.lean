-- Prove2me | solution 1 for GlobalTheory.ZH.PreSec.exists_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T11:51:17.577698+00:00
-- url     : https://prove2.me/submissions/0310c731-bbf7-4e24-9970-0557014fc901

import Mathlib
import Definitions.hex_a8.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_LocTheta
import Definitions.hex_ca.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ImmByOfSpans
import Definitions.hex_8f.hex_43.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsGenOfAssociated
import Definitions.hex_e4.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsSectionsSpanAffine
import Definitions.hex_43.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeometricallyIntegralIffGeometricallyConnectedOf
import Definitions.hex_a9.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_SurjectiveOfComplexPointsLiftOfUniversallyClosed
import Definitions.hex_db.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_IsReducedSchemeOfSmoothOfIsIntegrallyClosed
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Definitions.hex_2b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueSpecializes
import Definitions.hex_a4.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExpandsFSum
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_8c.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ISupNonzeroLocusSecComb
import Theorems.hex_df.hex_b8.Thm_P2M_GlobalTheory_ZH_PreSec_u__eq_f2ea22017109
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_94.hex_df.Thm_GlobalTheory_Specialise_Specializes_inv
import Theorems.hex_a2.hex_5d.Thm_GlobalTheory_Specialise_Specializes_of_isPullback
import Theorems.hex_68.hex_fa.Thm_GlobalTheory_lbIso_of_chartPull
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_ca.hex_11.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_chartPull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_a9.hex_70.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_pull


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ZH ReciprocityTheory.ChartRestriction.G.Out Classical
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.PreSec
open GlobalTheory.Points GlobalTheory.ExpansionLinear
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {S : ThetaSys o Ω} {ρ : S.Real}
  [Algebra.FiniteType o S.R] [IsFractionRing S.R Ω]
namespace GlobalTheory.ZH.PreSec
theorem _root_.solution (Q : ZHPre ρ (RatModel.ofAffine o Ω S.R) ⊤) : ∃ ψ : Q.G.left ⟶ ρ.P.A.left, IsIso ψ ∧
    ψ ≫ ρ.P.A.hom = Q.G.hom ∧ Q.φ ≫ ψ = pullback.fst _ _ ∧ LBIso Q.L.L (ρ.P.L.pull ψ) := by
  have h₀ : IsIso (⊤ : (Sp S.R).Opens).ι := inferInstanceAs (IsIso (Sp S.R).topIso.hom)
  have h₁ : IsIso Q.φ := MorphismProperty.of_isPullback (P := .isomorphisms _) Q.cart.1.flip h₀
  have h₂ : IsIso Q.u₀ := by rw [u₀_eq]; exact h₀
  refine ⟨inv Q.φ ≫ pullback.fst _ _, inferInstance, ?_, IsIso.hom_inv_id_assoc _ _, ?_⟩
  · refine (Category.assoc _ _ _).trans ((IsIso.inv_comp_eq _).2 (pullback.condition.trans ?_))
    exact (congrArg (pullback.snd ρ.P.A.hom Q.u₀ ≫ ·) (u₀_eq Q)).trans Q.cart.1.w.symm
  · refine LBIso.trans Q.L.isLB (LB.isLB_pull Q.L.isLB (𝟙 _)) (LB.isLB_pull ρ.P.isLB _)
      (lbIso_of_chartPull (chartPullUnpull Q.L.L _ rfl) (LB.isLB_pull Q.L.isLB (𝟙 _))) ?_
    exact LBIso.chartPull (chartPullSame Q.L.L _ _ _ (inv Q.φ) fun _ => (IsIso.inv_hom_id _).symm)
      (chartPullSame ρ.P.L _ _ _ (inv Q.φ) fun _ => rfl) ⟨Q.w, Q.w_gen⟩
end GlobalTheory.ZH.PreSec
