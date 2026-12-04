-- Prove2me | solution 1 for GlobalTheory.AbLaw.ExtProd.secMulHom_bijective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T10:00:26.050719+00:00
-- url     : https://prove2.me/submissions/7d77bce8-5b3a-491b-9aa7-78f5590649db

import Mathlib
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_57.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_ExistsAwayFracOfMemHomLoc
import Definitions.hex_df.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CubeTotalComplexAcyclicOfSlicesInductionOnCard
import Definitions.hex_cf.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsLocalizedModuleResBasicOpenOfQcqs
import Definitions.hex_01.hex_72.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsSecOnRTensorEquiv
import Theorems.hex_47.hex_f0.Thm_GlobalTheory_AbLaw_ExtProd_restrict_mul
import Theorems.hex_ef.hex_d3.Thm_GlobalTheory_AbLaw_ExtProd_secMulHom_tmul
import Theorems.hex_3d.hex_5f.Thm_GlobalTheory_AbLaw_ExtProd_exists_mul_eq
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_b3.hex_de.Thm_GlobalTheory_AbLaw_SecOnR_invertible
import Theorems.hex_5b.hex_97.Thm_GlobalTheory_AbLaw_SecOn_exists_pow_smul_eq_restrict
import Theorems.hex_3a.hex_84.Thm_GlobalTheory_AbLaw_SecOn_exists_pow_smul_eq_zero
import Theorems.hex_72.hex_6f.Thm_GlobalTheory_AbLaw_SecOn_invertible
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_39.hex_96.Thm_GlobalTheory_AbLaw_isLB_tw
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_a3.hex_d2.Thm_GlobalTheory_QCoh_exists_pow_smul_eq_zero
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id


attribute [local simp] GlobalTheory.AbLaw.ExtProd.secMulHom_tmul

set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry DirectSum TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AbLaw
noncomputable section
open GlobalTheory GlobalTheory.AbLaw GlobalTheory.AbLaw.ExtProd
open GlobalTheory.LB GlobalTheory.AbLaw.SecOn
variable {X : Scheme.{0}} {M H : LB X} {V W : X.Opens}
namespace GlobalTheory.AbLaw.ExtProd
theorem _root_.solution (hM : M.IsLB) (hH : H.IsLB) (hV : IsAffineOpen V) :
    Function.Bijective (secMulHom M H V) := by
  have hT := isLB_tw hM hH 1
  haveI := invertible hM hV
  haveI := invertible hH hV
  haveI := invertible hT hV
  refine Module.Invertible.bijective_of_surjective fun x => ?_
  let S : Set Γ(X, V) := {a | ∃ p k, X.basicOpen a ≤ M.U p ∧ X.basicOpen a ≤ H.U k}
  have hS : Ideal.span S = ⊤ := by
    rw [← hV.self_le_iSup_basicOpen_iff]
    intro y hy
    obtain ⟨p, hp⟩ := TopologicalSpace.Opens.mem_iSup.1 (hM.cover.ge (Set.mem_univ y))
    obtain ⟨k, hk⟩ := TopologicalSpace.Opens.mem_iSup.1 (hH.cover.ge (Set.mem_univ y))
    obtain ⟨a, ha, hya⟩ := hV.exists_basicOpen_le (V := M.U p ⊓ H.U k) ⟨y, hp, hk⟩ hy
    exact TopologicalSpace.Opens.mem_iSup.2
      ⟨⟨a, p, k, ha.trans inf_le_left, ha.trans inf_le_right⟩, hya⟩
  refine Submodule.mem_of_span_eq_top_of_smul_pow_mem (LinearMap.range (secMulHom M H V)) S hS x ?_
  rintro ⟨a, p, k, hp, hk⟩
  have h := X.basicOpen_le a
  obtain ⟨s, t, e⟩ := exists_mul_eq hM hH p k hp hk (restrict _ h x)
  obtain ⟨n, s', hs⟩ := exists_pow_smul_eq_restrict hM hV.isCompact hV.isQuasiSeparated a h rfl s
  obtain ⟨m, t', ht⟩ := exists_pow_smul_eq_restrict hH hV.isCompact hV.isQuasiSeparated a h rfl t
  obtain ⟨l, hl⟩ := exists_pow_smul_eq_zero hT hV.isCompact a h rfl
    (a ^ (n + m) • x - mul s' t') (by
      rw [map_sub, restrict_mul, ← hs, ← ht, map_smulₛₗ, ← e, ← secMulHom_tmul, ← secMulHom_tmul,
        TensorProduct.smul_tmul_smul, map_smul, map_pow, pow_add, sub_self])
  refine ⟨l + (n + m), a ^ l • (s' ⊗ₜ t'), ?_⟩
  rw [smul_sub, sub_eq_zero, ← mul_smul, ← pow_add] at hl
  rw [map_smul, secMulHom_tmul, ← hl]
end GlobalTheory.AbLaw.ExtProd
