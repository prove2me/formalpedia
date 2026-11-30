-- Prove2me | solution 1 for GlobalTheory.SelfDualIsom.exists_scaled_isometry
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T15:55:18.008681+00:00
-- url     : https://prove2.me/submissions/8197a420-fc47-4c4f-adf8-8bef3ccea775

import Mathlib
import Definitions.hex_78.hex_10.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsHermCoordOfDatum
import Definitions.hex_15.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FinrankEqOfInjectiveOfSpan
import Definitions.hex_bf.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_HermitianFormsSameSignatureSameSpace
import Definitions.hex_8c.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LandherrStOfHasseNormSt
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_UnivFrame
import Definitions.hex_eb.hex_c0.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_NormConst
import Definitions.hex_5a.hex_48.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspFree
import Definitions.hex_14.hex_fb.Def_Formalism_LocalToGlobal_ProjectiveLattices_RdOrbIntOfLatZ
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_fe.hex_3f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FundamentalDomainPointBound
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_53.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Landherr__ExistsNormTensor_9eff20d6b37353d0
import Definitions.hex_39.hex_bd.Def_Development_AbelianVarietyTheory_Statements_HyperbolicHypotheses_HypothesesInhabitedHyperbolic
import Definitions.hex_3b.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsScaledIsometry
import Theorems.hex_92.hex_bb.Thm_GlobalTheory_SelfDualIsom_exists_nat_smul_mem
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_HermModel_herm_smul_left
import Theorems.hex_ce.hex_f8.Thm_GlobalTheory_HermModel_herm_smul_right
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_6f.hex_47.Thm_GlobalTheory_Idele_adelicMulEquiv_mk
import Theorems.hex_e2.hex_40.Thm_GlobalTheory_Inertia_negIndex_neg
import Theorems.hex_6a.hex_2f.Thm_GlobalTheory_Inertia_posIndex_neg
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_3d.hex_0d.Thm_GlobalTheory_LocalQuad_landherrSt_of_hasseNormSt
import Theorems.hex_48.hex_cd.Thm_GlobalTheory_OneSpace_cc_rt
import Theorems.hex_df.hex_d8.Thm_GlobalTheory_OneSpace_rt_ne
import Theorems.hex_c8.hex_57.Thm_GlobalTheory_exists_herm_coord_of_datum
import Theorems.hex_22.hex_95.Thm_GlobalTheory_model_in_same_space
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.Idele.adelicMulEquiv_mk
attribute [local simp] GlobalTheory.Inertia.negIndex_neg
attribute [local simp] GlobalTheory.Inertia.posIndex_neg



set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree
open AlgebraicGeometry CategoryTheory Limits ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Frames GlobalTheory.FrameUnif
open scoped Matrix nonZeroDivisors
open GlobalTheory GlobalTheory.SelfDualIsom
namespace GlobalTheory.SelfDualIsom
theorem _root_.solution : GlobalTheory.Published.HasseNormSt → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (D₁ D₂ : Datum H), D₁.p = D₂.p → D₁.q = D₂.q → ∃ (N : ℕ) (f : D₁.La →ₗ[𝓞 E] D₂.La), 0 < N ∧ Function.Injective f ∧ ∀ x y, D₂.EF (f x) (f y) = (N : ℤ) ^ 2 * D₁.EF x y := by
  intro hH E _ _ _ H D₁ D₂ hp hq
  have hL := GlobalTheory.LocalQuad.landherrSt_of_hasseNormSt hH
  have hξ := GlobalTheory.OneSpace.cc_rt H
  obtain ⟨Gm, φ₂, hM₂⟩ := GlobalTheory.exists_herm_coord_of_datum E H D₂ (H.rt : E) hξ (GlobalTheory.OneSpace.rt_ne H) _ rfl
  obtain ⟨φ₁, hinj₁, -, -, -, hEF₁⟩ :=
    GlobalTheory.model_in_same_space hL hH E H D₂ D₁ _ (H.rt : E) Gm φ₂ hp hq hξ hM₂
  obtain ⟨hinj₂, hspan₂, -, -, hEF₂⟩ := hM₂
  have := D₁.fin
  obtain ⟨N, hN, hmem⟩ := exists_nat_smul_mem φ₁ φ₂ hspan₂
  let g : D₁.La →ₗ[𝓞 E] LinearMap.range φ₂ := ((N : 𝓞 E) • φ₁).codRestrict _ hmem
  let f : D₁.La →ₗ[𝓞 E] D₂.La := (LinearEquiv.ofInjective φ₂ hinj₂).symm.toLinearMap ∘ₗ g
  have hf : ∀ x, φ₂ (f x) = (N : E) • φ₁ x := by
    intro x
    have h1 : φ₂ (f x) = (N : 𝓞 E) • φ₁ x :=
      LinearEquiv.ofInjective_symm_apply φ₂ (h := hinj₂) (g x)
    rw [h1, Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]
  have hN0 : (N : E) ≠ 0 := by exact_mod_cast hN.ne'
  refine ⟨N, f, hN, fun x y hxy => hinj₁ ?_, fun x y => ?_⟩
  · have := congrArg φ₂ hxy
    rw [hf, hf] at this
    exact smul_right_injective _ hN0 this
  · have h2 := hEF₂ (f x) (f y)
    rw [hf, hf, GlobalTheory.HermModel.herm_smul_left, GlobalTheory.HermModel.herm_smul_right] at h2
    have hc : FD.cc (N : E) = N := by simp [FD.cc]
    have h3 : (H.rt : E) * ((N : E) * (FD.herm Gm (φ₁ x) (φ₁ y) * FD.cc (N : E))) =
        ((N : ℚ) ^ 2) • ((H.rt : E) * FD.herm Gm (φ₁ x) (φ₁ y)) := by
      rw [hc, Algebra.smul_def]
      simp only [map_pow, map_natCast]
      ring
    rw [h3, map_smul, ← hEF₁, smul_eq_mul] at h2
    exact_mod_cast h2
end GlobalTheory.SelfDualIsom
