-- Prove2me | Definitions.hex_ab.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CokerDualMapEquivResidueFieldOfOrigin
-- name    : Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CokerDualMapEquivResidueFieldOfOrigin
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T07:52:25.941652+00:00
-- url     : https://prove2.me/theorems/aba89c14-dc7f-5a76-8372-a307baac1b17
-- title:
--   Coker Dual Map Equiv Residue Field Of Origin
-- statement:
--   Definitions and structural lemmas for Coker Dual Map Equiv Residue Field Of Origin, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CoherentCohomologyProofs/CokerDualMapEquivResidueFieldOfOrigin.lean

import Mathlib
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_57.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_ExistsAwayFracOfMemHomLoc
import Definitions.hex_df.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CubeTotalComplexAcyclicOfSlicesInductionOnCard
import Definitions.hex_cf.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsLocalizedModuleResBasicOpenOfQcqs
import Definitions.hex_df.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_CechHOneVanishesOnOpenOfIsAffineOpen
import Definitions.hex_31.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_TrivBasicOpenOfTrivFibre
import Definitions.hex_90.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_LocGenOfTrivial
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_9c.hex_70.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_BijOnKerAndExactOfQuasiIsoBaseChange
import Definitions.hex_22.hex_da.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_AbelianProjectiveBaseChange
import Definitions.hex_d7.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CyclicIdeal
import Theorems.hex_ec.hex_d6.Thm_GlobalTheory_AbLaw_CechOne_exactAt_one_of_h1Zero
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_96.hex_53.Thm_GlobalTheory_AbLaw_CechOne_secKerEquiv_val
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_6a.hex_3e.Thm_GlobalTheory_AbLaw_SecOn_coord_pullLE
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_1c.hex_45.Thm_GlobalTheory_AbLaw_cechLB_d
import Theorems.hex_e3.hex_3f.Thm_GlobalTheory_AbLaw_d_secTermBaseChange
import Theorems.hex_a3.hex_f6.Thm_GlobalTheory_AbLaw_secTermBaseChange_bijective
import Theorems.hex_be.hex_82.Thm_GlobalTheory_AmpleLocal_Gen_loc
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_18.hex_bc.Thm_GlobalTheory_KerPow_LocGen_baseChange
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_21.hex_b3.Thm_GlobalTheory_bijOn_ker_and_exact_of_quasiIso_baseChange
import Theorems.hex_de.hex_fe.Thm_GlobalTheory_cechComplex_exactAt_succ_iff
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_b2.hex_e9.Thm_ReciprocityTheory_ChartRestriction_G_DVR_rs_rs
import Theorems.hex_16.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ArcWit_baseChange
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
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
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.restrictPoints_val


set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry DirectSum TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AbLaw
noncomputable section
namespace GlobalTheory.MumfordLocal
section Matrices
variable {R R' : Type} [CommRing R] [CommRing R'] [Algebra R R']
def vec {P : Type} [AddCommGroup P] [Module R P] {a : ℕ} (b : Module.Basis (Fin a) R P) :
    (Fin a → R') ≃ₗ[R'] R' ⊗[R] P :=
  (Algebra.TensorProduct.basis R' b).equivFun.symm
theorem vec_apply {P : Type} [AddCommGroup P] [Module R P] {a : ℕ} (b : Module.Basis (Fin a) R P)
    (v : Fin a → R') : vec b v = ∑ k, v k ⊗ₜ[R] b k := by
  simp [vec, TensorProduct.smul_tmul']
theorem vec_mulVec {P Q : Type} [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q] {a c : ℕ}
    (b : Module.Basis (Fin a) R P) (b' : Module.Basis (Fin c) R Q) (d : P →ₗ[R] Q) (v : Fin a → R') :
    vec b' (((LinearMap.toMatrix b b' d).map (algebraMap R R')).mulVec v) =
      d.baseChange R' (vec b v) := by
  rw [vec, LinearEquiv.symm_apply_eq, ← LinearMap.toMatrix_baseChange, Module.Basis.equivFun_apply,
    ← LinearMap.toMatrix_mulVec_repr (Algebra.TensorProduct.basis R' b)]
  congr 1
  exact ((Algebra.TensorProduct.basis R' b).equivFun.apply_symm_apply v).symm
end Matrices
section Complex
variable {R : Type} [CommRing R] {Y : Scheme.{0}} {f : Y ⟶ Spec (CommRingCat.of R)} {M : LB Y}
  {κ : Type} [LinearOrder κ] [Fintype κ] {D : κ → Y.Opens}
  {C : CochainComplex (ModuleCat.{0} R) ℕ} (φ : C ⟶ cechLB f M D)
def loc (x : C.X 0) (p : κ × M.ι) : Γ(Y, (⨅ l ∈ ({p.1} : Finset κ), D l) ⊓ M.U p.2) :=
  SecOnR.coord (f := f) (M := M) ((φ.f 0).hom x ⟨{p.1}, Finset.card_singleton _⟩) p.2
variable {R' : Type} [CommRing R'] [Algebra R R'] {Y' : Scheme.{0}} {π : Y' ⟶ Y}
  {f' : Y' ⟶ Spec (CommRingCat.of R')}
omit [Fintype κ] in

theorem cech_d (f : Y ⟶ Spec (CommRingCat.of R)) (M : LB Y) (D : κ → Y.Opens) (p : ℕ) :
    ((cechLB f M D).d p (p + 1)).hom = Cube.d (secCube f M D) (p + 1) :=
  congrArg ModuleCat.Hom.hom (cechLB_d f M D p)
theorem exists_equiv_sec (hM : M.IsLB) (hc : ⨆ i, D i = ⊤)
    (hD : ∀ s : Finset κ, s.Nonempty → IsAffineOpen (⨅ i ∈ s, D i))
    (H : IsPullback π f' f (Spec.map (CommRingCat.ofHom (algebraMap R R'))))
    (hφ : QuasiIso
      (((ModuleCat.extendScalars.{0, 0, 0} (algebraMap R R')).mapHomologicalComplex _).map φ)) :
    ∃ E : LinearMap.ker ((C.d 0 1).hom.baseChange R') ≃ LB.Sec (M.pull π), ∀ x s,
      SecOnR.of f' _ _ (GlobalTheory.LB.ofSec (E x) (⨅ i ∈ s.1, π ⁻¹ᵁ D i)) =
        secTermBaseChange M D H.w 1 ((φ.f 0).hom.baseChange R' x.1) s := by
  have hb := (bijOn_ker_and_exact_of_quasiIso_baseChange R R' C _ φ hφ).1
  have hc' : ⨆ i, π ⁻¹ᵁ D i = ⊤ := by rw [← Scheme.Hom.preimage_iSup, hc]; rfl
  have h₁ := secTermBaseChange_bijective hM H 1 fun s hs => hD s (Finset.card_pos.1 (by omega))
  have h₂ := secTermBaseChange_bijective hM H 2 fun s hs => hD s (Finset.card_pos.1 (by omega))
  rw [cech_d f M D 0] at hb
  have hk : ∀ y, secTermBaseChange M D H.w 1 y ∈
      LinearMap.ker ((cechLB f' (M.pull π) fun i => π ⁻¹ᵁ D i).d 0 1).hom ↔
      y ∈ LinearMap.ker ((Cube.d (secCube f M D) 1).baseChange R') := fun y => by
    rw [cech_d f' _ _ 0]
    change Cube.d _ 1 _ = 0 ↔ _
    rw [d_secTermBaseChange]
    exact map_eq_zero_iff _ h₂.1
  let F : LinearMap.ker ((C.d 0 1).hom.baseChange R') →
      LinearMap.ker ((cechLB f' (M.pull π) fun i => π ⁻¹ᵁ D i).d 0 1).hom := fun x =>
    ⟨secTermBaseChange M D H.w 1 ((φ.f 0).hom.baseChange R' x.1), (hk _).2 (hb.1 x.2)⟩
  have hF : Function.Bijective F := by
    refine ⟨fun x y h => Subtype.ext (hb.2.1 x.2 y.2 (h₁.1 (congrArg Subtype.val h))), fun z => ?_⟩
    obtain ⟨y, hy⟩ := h₁.2 z.1
    obtain ⟨x, hx, rfl⟩ := hb.2.2 ((hk y).1 (hy ▸ z.2))
    exact ⟨⟨x, hx⟩, Subtype.ext hy⟩
  refine ⟨(Equiv.ofBijective F hF).trans (CechOne.secKerEquiv (M.pull π) f' hc').toEquiv.symm,
    fun x s => ?_⟩
  refine (CechOne.secKerEquiv_val (M.pull π) f' hc' _ s).symm.trans ?_
  exact congrFun (congrArg Subtype.val
    ((CechOne.secKerEquiv (M.pull π) f' hc').apply_symm_apply (F x))) s
theorem exact_of_h1Zero (hM : M.IsLB) (hc : ⨆ i, D i = ⊤)
    (hD : ∀ s : Finset κ, s.Nonempty → IsAffineOpen (⨅ i ∈ s, D i))
    (H : IsPullback π f' f (Spec.map (CommRingCat.ofHom (algebraMap R R'))))
    (hφ : QuasiIso
      (((ModuleCat.extendScalars.{0, 0, 0} (algebraMap R R')).mapHomologicalComplex _).map φ))
    (h : FirstCohomologyVanishes (M.pull π)) :
    Function.Exact ((C.d 0 1).hom.baseChange R') ((C.d 1 2).hom.baseChange R') := by
  refine (bijOn_ker_and_exact_of_quasiIso_baseChange R R' C _ φ hφ).2 ?_
  have hc' : ⨆ i, π ⁻¹ᵁ D i = ⊤ := by rw [← Scheme.Hom.preimage_iSup, hc]; rfl
  have h₁ := secTermBaseChange_bijective hM H 1 fun s hs => hD s (Finset.card_pos.1 (by omega))
  have h₂ := secTermBaseChange_bijective hM H 2 fun s hs => hD s (Finset.card_pos.1 (by omega))
  have h₃ := secTermBaseChange_bijective hM H 3 fun s hs => hD s (Finset.card_pos.1 (by omega))
  have he := (cechComplex_exactAt_succ_iff _ 0).1
    (CechOne.exactAt_one_of_h1Zero f' (LB.isLB_pull hM π) hc' h)
  rw [cech_d f M D 0, cech_d f M D 1]
  intro y
  have e := he (secTermBaseChange M D H.w 2 y)
  erw [d_secTermBaseChange, map_eq_zero_iff _ h₃.1] at e
  refine e.trans ⟨fun ⟨z, hz⟩ => ?_, fun ⟨x, hx⟩ => ⟨secTermBaseChange M D H.w 1 x, ?_⟩⟩
  · obtain ⟨x, rfl⟩ := h₁.2 z
    exact ⟨x, h₂.1 ((d_secTermBaseChange M D H.w 1 x).symm.trans hz)⟩
  · exact (d_secTermBaseChange M D H.w 1 x).trans (congrArg _ hx)
omit [Fintype κ] in

theorem coord_secTermBaseChange (w : π ≫ f = f' ≫ Spec.map (CommRingCat.ofHom (algebraMap R R')))
    {a : ℕ} (v : Fin a → R') (x : Fin a → C.X 0) (p : κ × M.ι)
    (h : π ⁻¹ᵁ ((⨅ l ∈ ({p.1} : Finset κ), D l) ⊓ M.U p.2) ≤
      (⨅ l ∈ ({p.1} : Finset κ), π ⁻¹ᵁ D l) ⊓ (M.pull π).U fun _ => p.2) :
    rs Y' h (SecOnR.coord (f := f') (M := M.pull π) (secTermBaseChange M D w 1
      ((φ.f 0).hom.baseChange R' (∑ k, v k ⊗ₜ[R] x k)) ⟨{p.1}, Finset.card_singleton _⟩) fun _ => p.2) =
      ∑ k, cst f' _ (v k) * (π.app _).hom (loc φ (x k) p) := by
  let G : R' ⊗[R] C.X 0 →+ Γ(Y', π ⁻¹ᵁ ((⨅ l ∈ ({p.1} : Finset κ), D l) ⊓ M.U p.2)) :=
    AddMonoidHom.mk' (fun z => rs Y' h (SecOnR.coord (f := f') (M := M.pull π) (secTermBaseChange M D w 1
      ((φ.f 0).hom.baseChange R' z) ⟨{p.1}, Finset.card_singleton _⟩) fun _ => p.2))
      fun z z' => by
        erw [map_add, map_add]
        exact map_add (rs Y' h) _ _
  refine (map_sum G _ _).trans (Finset.sum_congr rfl fun k _ => ?_)
  change rs Y' h (SecOnR.coord (f := f') (M := M.pull π) (v k • secCubePull M D w {p.1}
    ((φ.f 0).hom (x k) ⟨{p.1}, Finset.card_singleton _⟩)) fun _ => p.2) = _
  erw [SecOnR.coord_base_smul]
  rw [map_mul, rs_cst]
  congr 1
  refine (congrArg (rs Y' h) (SecOn.coord_pullLE π (preimage_biInf D π _).ge _ _)).trans ?_
  refine (GlobalTheory.LB.resG_appLE π _ _ _).trans ?_
  exact congrArg (fun q => q.hom (loc φ (x k) p)) (Scheme.Hom.app_eq_appLE π).symm
def perfOfBases (hM : M.IsLB) (hc : ⨆ i, D i = ⊤)
    (hD : ∀ s : Finset κ, s.Nonempty → IsAffineOpen (⨅ i ∈ s, D i))
    (hφ : ∀ (R' : Type) [CommRing R'] [Algebra R R'], QuasiIso
      (((ModuleCat.extendScalars.{0, 0, 0} (algebraMap R R')).mapHomologicalComplex _).map φ))
    {a b c : ℕ} (b₀ : Module.Basis (Fin a) R (C.X 0)) (b₁ : Module.Basis (Fin b) R (C.X 1))
    (b₂ : Module.Basis (Fin c) R (C.X 2)) : Perf f M where
  a := a
  b := b
  c := c
  D₀ := LinearMap.toMatrix b₀ b₁ (C.d 0 1).hom
  D₁ := LinearMap.toMatrix b₁ b₂ (C.d 1 2).hom
  comp := by
    rw [← LinearMap.toMatrix_comp, ← ModuleCat.hom_comp, C.d_comp_d, ModuleCat.hom_zero, map_zero]
  I := κ × M.ι
  W p := (⨅ l ∈ ({p.1} : Finset κ), D l) ⊓ M.U p.2
  ch p := p.2
  le _ := inf_le_right
  cover := by
    refine top_unique fun y _ => ?_
    obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.1 (hc.ge (Set.mem_univ y))
    obtain ⟨j, hj⟩ := TopologicalSpace.Opens.mem_iSup.1 (hM.cover.ge (Set.mem_univ y))
    exact TopologicalSpace.Opens.mem_iSup.2 ⟨(i, j), CechOne.le_single D le_rfl hi, hj⟩
  u k := loc φ (b₀ k)
  sec R' _ g Y' π f' H := by
    letI := g.toAlgebra
    obtain ⟨E, hE⟩ := exists_equiv_sec φ hM hc hD H (hφ R')
    refine ⟨((vec b₀).toEquiv.subtypeEquiv fun v => ?_).trans E, fun v p => ?_⟩
    · rw [← (vec b₁).map_eq_zero_iff]
      exact (congrArg (· = 0) (vec_mulVec b₀ b₁ _ v)).to_iff
    · have h : π ⁻¹ᵁ ((⨅ l ∈ ({p.1} : Finset κ), D l) ⊓ M.U p.2) ≤
          (⨅ l ∈ ({p.1} : Finset κ), π ⁻¹ᵁ D l) ⊓ (M.pull π).U fun _ => p.2 :=
        le_inf ((π.preimage_mono inf_le_left).trans (preimage_biInf D π _).le)
          (le_pull M π inf_le_right)
      refine Eq.trans ?_ (coord_secTermBaseChange φ H.w v.1 b₀ p h)
      rw [← vec_apply]
      exact (rs_rs _ h _).symm.trans (congrArg (fun z => rs Y' h (SecOnR.coord (f := f') (M := M.pull π) z fun _ => p.2))
        (hE _ ⟨{p.1}, Finset.card_singleton _⟩))
  exact R' _ g Y' π f' H h w hw := by
    letI := g.toAlgebra
    obtain ⟨x, hx⟩ := (exact_of_h1Zero φ hM hc hD H (hφ R') h (vec b₁ w)).1
      ((vec_mulVec b₁ b₂ _ w).symm.trans ((congrArg (vec b₂) hw).trans (map_zero _)))
    obtain ⟨v, rfl⟩ := (vec b₀).surjective x
    exact ⟨v, (vec b₁).injective ((vec_mulVec b₀ b₁ _ v).trans hx)⟩
end Complex
section Geometry
variable {S : Scheme.{0}} (A : Over S) [GrpObj A] (L : LB A.left)
end Geometry
end GlobalTheory.MumfordLocal


