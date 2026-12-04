-- Prove2me | solution 1 for GlobalTheory.HkIntegral.PullScalar.exists_gen_of_rep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T09:58:50.074017+00:00
-- url     : https://prove2.me/submissions/dcedd457-0419-40e5-a354-2a40e1f5052d

import Mathlib
import Definitions.hex_43.hex_40.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsTranslSum
import Definitions.hex_66.hex_69.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ValVEqOneIntegralGenerators
import Definitions.hex_50.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_SabMapOfIsoOfExtendGen
import Definitions.hex_c2.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsDiscreteValuationRingStalkGeneric
import Definitions.hex_21.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsIntegralOfSmoothFieldOfConnectedSpace
import Definitions.hex_f2.hex_19.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_FormallyUnramifiedOfTangentMapInjective
import Definitions.hex_fc.hex_3d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_NuExtA
import Definitions.hex_29.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralScalarOfPulledBackGeneratorExtendsModel
import Theorems.hex_d9.hex_ec.Thm_GlobalTheory_AmpleLocal_IsLoc_unit
import Theorems.hex_9a.hex_55.Thm_GlobalTheory_KuennethOne_glue
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_ac.hex_88.Thm_GlobalTheory_SymLiftOdd_isGen_of_gm
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_4c.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGeo_pull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_91.hex_81.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_glue_unit
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_a3.hex_86.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_self
import Theorems.hex_46.hex_32.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_of_gm
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_4a.hex_f3.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_glue


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.ThetaTrace GlobalTheory.HeckeFrCompare GlobalTheory.PlaceInt
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.HkIntegral
open GlobalTheory GlobalTheory.HkIntegral GlobalTheory.HkIntegral.PullScalar
open TopologicalSpace IsLocalRing
variable {A X : Scheme.{0}} {W : A.Opens} {v w : PtUnit A}
namespace GlobalTheory.HkIntegral.PullScalar
theorem _root_.solution {M : LB X} (hM : M.IsLB) (d : A ⟶ X) {Λ : Type} (W : Λ → A.Opens) (hW : ∀ x, ∃ κ, x ∈ W κ)
    (v : M.ι → Λ → PtUnit A) (hv : ∀ i κ, Rep (d ⁻¹ᵁ M.U i ⊓ W κ) (v i κ))
    (ht : ∀ (y : A) i i' κ κ', d y ∈ M.U i → d y ∈ M.U i' → y ∈ W κ → y ∈ W κ' →
      v i κ _ (𝟙 A) y = gm d y _ (M.g i i') * v i' κ' _ (𝟙 A) y) :
    ∃ r : LB.Gen (M.pull d), r.IsGen ∧ ∀ (Y : Scheme.{0}) (f : Y ⟶ A) (y : Y) i κ, d (f y) ∈ M.U i → f y ∈ W κ →
      gm f y ((M.pull d).U fun _ => i) (r.s fun _ => i) = v i κ Y f y := by
  choose u hu using hv
  have glue : ∀ i, ∃ s : Γ(A, (M.pull d).U fun _ => i)ˣ, ∀ (Y : Scheme.{0}) (f : Y ⟶ A) (y : Y) κ,
      d (f y) ∈ M.U i → f y ∈ W κ → gm f y _ s = v i κ Y f y := by
    intro i
    have l₀ : ∀ κ, d ⁻¹ᵁ M.U i ⊓ W κ ≤ (M.pull d).U fun _ => i := fun κ x hx => mem_pull.2 hx.1
    obtain ⟨s, hs⟩ := glue_unit _ _ l₀ (fun x hx => by
        obtain ⟨κ, hκ⟩ := hW x
        exact Opens.mem_iSup.2 ⟨κ, mem_pull.1 hx, hκ⟩) (u i) (fun κ κ' x hx => by
        rw [hu i κ _ (𝟙 A) x hx.1, hu i κ' _ (𝟙 A) x hx.2, ht x i i κ κ' hx.1.1 hx.1.1 hx.1.2 hx.2.2,
          gm_self hM d x hx.1.1, _root_.one_mul])
    refine ⟨s, fun Y f y κ h₁ h₂ => ?_⟩
    have hy : f y ∈ d ⁻¹ᵁ M.U i ⊓ W κ := ⟨h₁, h₂⟩
    exact (gm_res f y (l₀ κ) hy s).symm.trans ((congrArg (gm f y _) (hs κ)).trans (hu i κ Y f y hy))
  choose s hs using glue
  refine ⟨⟨fun J => s (J PUnit.unit)⟩, isGen_of_gm _ fun y J J' hJ hJ' => ?_, fun Y f y i κ => hs i Y f y κ⟩
  obtain ⟨κ, hκ⟩ := hW y
  have h₁ := mem_pull.1 hJ
  have h₂ := mem_pull.1 hJ'
  refine (hs _ _ (𝟙 A) y κ h₁ hκ).trans ((ht y _ _ κ κ h₁ h₂ hκ hκ).trans
    (congrArg₂ (· * ·) ?_ (hs _ _ (𝟙 A) y κ h₂ hκ).symm))
  rw [trF, Fintype.prod_unique, zpow_one, Category.id_comp]
end GlobalTheory.HkIntegral.PullScalar
