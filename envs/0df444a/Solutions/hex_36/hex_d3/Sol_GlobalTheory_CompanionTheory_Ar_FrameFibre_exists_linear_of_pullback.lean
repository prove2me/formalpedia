-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.FrameFibre.exists_linear_of_pullback
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T15:39:22.946137+00:00
-- url     : https://prove2.me/submissions/c714a149-d3e4-48f6-b2e1-274c60783801

import Mathlib
import Definitions.hex_c3.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ContDiffUncentre
import Definitions.hex_5a.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelComplexLinearComparison
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_CompanionTheory_Ar_FrameFibre_push_mul
import Theorems.hex_d4.hex_04.Thm_GlobalTheory_CompanionTheory_Ar_FrameFibre_push_one
import Theorems.hex_01.hex_24.Thm_GlobalTheory_CompanionTheory_Ar_FrameFibre_spec_fst_dualMap
import Theorems.hex_41.hex_14.Thm_GlobalTheory_CompanionTheory_Ar_FrameFibre_spec_alg_dualMap
import Theorems.hex_e3.hex_c2.Thm_GlobalTheory_CompanionTheory_Ar_FrameFibre_spec_epsMul_dualMap
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped Matrix ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FrameFibre
namespace GlobalTheory.CompanionTheory.Ar.FrameFibre
theorem _root_.solution {X : Scheme.{0}} {R : Type} [CommRing R] {G' : Over (Sp R)} [GrpObj G']
    {G : Over X} [GrpObj G] {h : Sp R ⟶ X} {φ : G'.left ⟶ G.left} (hφ : IsGrpPullback G' G h φ) {g : ℕ}
    (M : LieModel G' (𝟙 (Sp R)) (Fin g → R)) (ψ : R →+* ℂ) {Vz : Type} [AddCommGroup Vz] [Module ℂ Vz]
    (MR : LieModel G (spMap ψ ≫ h) Vz) :
    ∃ Θ : (Fin g → ℂ) →ₗ[ℂ] Vz, ∀ x : Fin g → R,
      (MR.pt (Θ (fun e => ψ (x e)))).left = spMap (dualMap ψ) ≫ (M.pt x).left ≫ φ := by
  let c : epsAt (spMap ψ ≫ h) ⟶ Over.mk ((epsAt (𝟙 (Sp R))).hom ≫ h) :=
    Over.homMk (spMap (dualMap ψ)) (by
      have key := spec_alg_dualMap ψ
      simp only [Over.mk_hom, Category.comp_id]
      rw [← Category.assoc, key, Category.assoc])
  let w : (Fin g → R) → (epsAt (spMap ψ ≫ h) ⟶ G) := fun x => c ≫ push hφ (M.pt x)
  have wl : ∀ x, (w x).left = spMap (dualMap ψ) ≫ (M.pt x).left ≫ φ := fun _ => rfl
  have wt : ∀ x, IsTanAt G (spMap ψ ≫ h) (w x) := by
    intro x
    let c0 : Over.mk (spMap ψ ≫ h) ⟶ Over.mk ((Over.mk (𝟙 (Sp R))).hom ≫ h) :=
      Over.homMk (spMap ψ) (by simp)
    have h0 : c0 ≫ push hφ (1 : Over.mk (𝟙 (Sp R)) ⟶ G') = 1 := by
      rw [push_one]; exact MonObj.comp_one c0
    have h1 : spMap ψ ≫ (1 : Over.mk (𝟙 (Sp R)) ⟶ G').left ≫ φ = (1 : Over.mk (spMap ψ ≫ h) ⟶ G).left :=
      congrArg CommaMorphism.left h0
    have h2 := M.tan x
    unfold IsTanAt at h2 ⊢
    rw [wl, ← h1, ← h2, ← Category.assoc, spec_fst_dualMap ψ]
    simp only [Category.assoc]
  choose j hj using fun x => MR.onto (w x) (wt x)
  have jadd : ∀ x y, j (x + y) = j x + j y := by
    intro x y
    apply MR.inj
    rw [MR.add, hj, hj, hj]
    simp only [w, M.add, push_mul, MonObj.comp_mul]
  have jsmul : ∀ (a : R) x, j (a • x) = ψ a • j x := by
    intro a x
    apply MR.inj
    apply Over.OverMorphism.ext
    rw [MR.smul, hj, hj, wl, wl, M.smul, ← Category.assoc (Spec.map _) (spMap (dualMap ψ)),
      spec_epsMul_dualMap]
    simp only [Category.assoc]
  let J : (Fin g → R) →+ Vz := AddMonoidHom.mk' j jadd
  refine ⟨∑ i, (LinearMap.proj i : (Fin g → ℂ) →ₗ[ℂ] ℂ).smulRight (j (Pi.single i 1)), fun x => ?_⟩
  have hΘ : (∑ i, (LinearMap.proj i : (Fin g → ℂ) →ₗ[ℂ] ℂ).smulRight (j (Pi.single i 1)))
      (fun e => ψ (x e)) = j x := by
    have hx : x = ∑ i, x i • (Pi.single i 1 : Fin g → R) := by
      conv_lhs => rw [← Finset.univ_sum_single x]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Pi.single_smul, smul_eq_mul, _root_.mul_one]
    have hJ : J x = ∑ i, J (x i • (Pi.single i 1 : Fin g → R)) := by
      conv_lhs => rw [hx]
      exact map_sum J _ _
    have hJ' : j x = ∑ i, ψ (x i) • j (Pi.single i 1) := by
      refine hJ.trans (Finset.sum_congr rfl fun i _ => jsmul _ _)
    rw [hJ']
    simp [LinearMap.sum_apply]
  rw [hΘ, hj, wl]
end GlobalTheory.CompanionTheory.Ar.FrameFibre
