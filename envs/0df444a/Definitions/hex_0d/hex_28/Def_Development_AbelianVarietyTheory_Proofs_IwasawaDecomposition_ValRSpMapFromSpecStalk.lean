-- Prove2me | Definitions.hex_0d.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValRSpMapFromSpecStalk
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValRSpMapFromSpecStalk
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T08:52:56.188583+00:00
-- url     : https://prove2.me/theorems/0d283830-6223-5962-b565-cbc703393431
-- title:
--   Val RSp Map From Spec Stalk
-- statement:
--   Definitions and structural lemmas for Val RSp Map From Spec Stalk, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ValRSpMapFromSpecStalk.lean

import Mathlib
import Definitions.hex_3a.hex_90.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_InducedModelMorphismCompStructureMap
import Definitions.hex_73.hex_05.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemRiemannRochSpaceIffRegularAtEverywhere
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_c3.hex_95.Thm_GlobalTheory_Cartier_CartierDiv_IsEqn_sub
import Theorems.hex_30.hex_d6.Thm_GlobalTheory_Cartier_formOf_resForm
import Theorems.hex_aa.hex_12.Thm_GlobalTheory_Cube_SemiHom_homology_cechClass
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_74.hex_c1.Thm_GlobalTheory_Kempf_interSheaf_map_hom_app
import Theorems.hex_e3.hex_78.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_map
import Theorems.hex_ef.hex_3f.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_obj
import Theorems.hex_55.hex_a0.Thm_GlobalTheory_Kempf_toInter_app_hom_app
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_36.hex_e0.Thm_GlobalTheory_Points_ext_of_valR
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_5b.hex_0c.Thm_GlobalTheory_ProjSpace_ptEquiv_mk
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f6.hex_5b.Thm_GlobalTheory_QCoh_biprodSectionsEquiv_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_17.hex_6c.Thm_GlobalTheory_QCoh_pointOfPrime_primeIdealOf
import Theorems.hex_b0.hex_a7.Thm_GlobalTheory_QCoh_primeIdealOf_pointOfPrime
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_88.hex_86.Thm_GlobalTheory_QCoh_sectionsBaseLinear_apply
import Theorems.hex_1f.hex_5a.Thm_GlobalTheory_QCoh_stalkLinearEquiv_apply
import Theorems.hex_ee.hex_20.Thm_GlobalTheory_QCoh_stalkLinear_add
import Theorems.hex_7a.hex_61.Thm_GlobalTheory_QCoh_stalkLinear_zero
import Theorems.hex_4e.hex_fa.Thm_GlobalTheory_QCoh_structureRingHom_id
import Theorems.hex_f8.hex_b0.Thm_GlobalTheory_SheafLES_map_comp
import Theorems.hex_19.hex_66.Thm_GlobalTheory_SheafLES_map_id
import Theorems.hex_f3.hex_c1.Thm_GlobalTheory_SheafLES_map_zero_hom
import Theorems.hex_28.hex_c3.Thm_GlobalTheory_SheafLES_res_id
import Theorems.hex_19.hex_92.Thm_GlobalTheory_SheafLES_toAbSheaf_map_hom
import Theorems.hex_83.hex_e0.Thm_GlobalTheory_SheafLES_toAbSheaf_obj_obj
import Theorems.hex_b0.hex_1d.Thm_GlobalTheory_SheafPull_closedEquiv_apply
import Theorems.hex_fc.hex_64.Thm_GlobalTheory_SheafPull_pushEquiv_apply
import Theorems.hex_bb.hex_5a.Thm_GlobalTheory_TopForm_formMap_dForm
import Theorems.hex_38.hex_d8.Thm_GlobalTheory_Twist_zfun_zpowSec
import Theorems.hex_99.hex_c5.Thm_GlobalTheory_Twist_zfun_zpull
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_04.hex_f6.Thm_GlobalTheory_altRestrictScalars_apply
import Theorems.hex_27.hex_b5.Thm_GlobalTheory_cechAbAug_apply
import Theorems.hex_46.hex_e3.Thm_GlobalTheory_cechAbCubeMap_app_apply
import Theorems.hex_82.hex_57.Thm_GlobalTheory_cechAbHMap_id
import Theorems.hex_73.hex_ea.Thm_GlobalTheory_cechAbHZeroEquiv_symm_apply
import Theorems.hex_72.hex_b0.Thm_GlobalTheory_coh_disjointEquiv_apply
import Theorems.hex_45.hex_09.Thm_GlobalTheory_coh_sigmaEquiv_lof
import Theorems.hex_c9.hex_f6.Thm_GlobalTheory_interNumOn_id
import Theorems.hex_1f.hex_47.Thm_GlobalTheory_jacAlt_apply
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_a8.hex_a9.Thm_GlobalTheory_presheafCechHZeroEquiv_symm_apply
import Theorems.hex_1a.hex_17.Thm_GlobalTheory_quotientMapCSupSpanLinFormEquiv_mk
import Theorems.hex_58.hex_27.Thm_GlobalTheory_quotientSpanLinFormEquiv_mk
import Theorems.hex_db.hex_dd.Thm_GlobalTheory_sectionsOn_equivOfSMul_apply
import Theorems.hex_78.hex_d6.Thm_GlobalTheory_topSelf_zero
import Theorems.hex_eb.hex_38.Thm_P2M_GlobalTheory_SheafLES___map_026ec4bafb10
import Theorems.hex_66.hex_b3.Thm_P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
import Theorems.hex_02.hex_41.Thm_P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
import Theorems.hex_11.hex_b7.Thm_P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60
import Theorems.hex_9a.hex_c6.Thm_P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
import Theorems.hex_15.hex_08.Thm_ReciprocityTheory_AnForm_R_WData_cover
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Cartier.formOf_resForm
attribute [local simp] GlobalTheory.Cube.SemiHom.homology_cechClass
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.Kempf.interSheaf_map_hom_app
attribute [local simp] GlobalTheory.Kempf.interSheaf_obj_obj_map
attribute [local simp] GlobalTheory.Kempf.interSheaf_obj_obj_obj
attribute [local simp] GlobalTheory.Kempf.toInter_app_hom_app
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.ProjSpace.ptEquiv_mk
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.biprodSectionsEquiv_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.pointOfPrime_primeIdealOf
attribute [local simp] GlobalTheory.QCoh.primeIdealOf_pointOfPrime
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.QCoh.sectionsBaseLinear_apply
attribute [local simp] GlobalTheory.QCoh.stalkLinearEquiv_apply
attribute [local simp] GlobalTheory.QCoh.stalkLinear_add
attribute [local simp] GlobalTheory.QCoh.stalkLinear_zero
attribute [local simp] GlobalTheory.QCoh.structureRingHom_id
attribute [local simp] GlobalTheory.SheafLES.map_id
attribute [local simp] GlobalTheory.SheafLES.map_zero_hom
attribute [local simp] GlobalTheory.SheafLES.res_id
attribute [local simp] GlobalTheory.SheafLES.toAbSheaf_map_hom
attribute [local simp] GlobalTheory.SheafLES.toAbSheaf_obj_obj
attribute [local simp] GlobalTheory.SheafPull.closedEquiv_apply
attribute [local simp] GlobalTheory.SheafPull.pushEquiv_apply
attribute [local simp] GlobalTheory.TopForm.formMap_dForm
attribute [local simp] GlobalTheory.Twist.zfun_zpowSec
attribute [local simp] GlobalTheory.Twist.zfun_zpull
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.altRestrictScalars_apply
attribute [local simp] GlobalTheory.cechAbAug_apply
attribute [local simp] GlobalTheory.cechAbCubeMap_app_apply
attribute [local simp] GlobalTheory.cechAbHMap_id
attribute [local simp] GlobalTheory.cechAbHZeroEquiv_symm_apply
attribute [local simp] GlobalTheory.coh.disjointEquiv_apply
attribute [local simp] GlobalTheory.coh.sigmaEquiv_lof
attribute [local simp] GlobalTheory.interNumOn_id
attribute [local simp] GlobalTheory.jacAlt_apply
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.presheafCechHZeroEquiv_symm_apply
attribute [local simp] GlobalTheory.quotientMapCSupSpanLinFormEquiv_mk
attribute [local simp] GlobalTheory.quotientSpanLinFormEquiv_mk
attribute [local simp] GlobalTheory.sectionsOn.equivOfSMul_apply
attribute [local simp] GlobalTheory.topSelf_zero
attribute [local simp] P2M_GlobalTheory_SheafLES___map_026ec4bafb10
attribute [local simp] P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
attribute [local simp] P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
attribute [local simp] P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60
attribute [local simp] P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
attribute [local simp] P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15


set_option autoImplicit false
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.FlagBundle
open AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH GlobalTheory.Cartier
abbrev Mat {ι : Type} (m : ι → ℕ) (K : Type) : Type := ∀ τ, Matrix (Fin (m τ)) (Fin (m τ)) K
variable {ι : Type} {m : ι → ℕ}
def Mat.map {K K' : Type} (g : Mat m K) (f : K → K') : Mat m K' := fun τ => (g τ).map f
def Par (k : ι → ℕ) {K : Type} [Field K] (O : Subring K) (g : Mat m K) : Prop :=
  ∀ τ, (∀ i j, g τ i j ∈ O) ∧ (g τ).det ≠ 0 ∧ (g τ).det⁻¹ ∈ O ∧
    ∀ i j : Fin (m τ), (i : ℕ) < k τ → i < j → g τ i j = 0
section Par
variable {k k' : ι → ℕ} {K K' : Type} [Field K] [Field K'] {O O' : Subring K} {g h : Mat m K}
theorem Mat.det_map (g : Mat m K) (φ : K →+* K') (τ : ι) : (g.map φ τ).det = φ (g τ).det :=
  (φ.map_det (g τ)).symm
theorem Mat.inv_inv (hg : ∀ τ, (g τ).det ≠ 0) : g⁻¹⁻¹ = g :=
  funext fun τ => Matrix.nonsing_inv_nonsing_inv _ (Ne.isUnit (hg τ))
theorem det_mem {n : Type} [Fintype n] [DecidableEq n] {A : Matrix n n K} (h : ∀ i j, A i j ∈ O) : A.det ∈ O := by
  rw [Matrix.det_apply']
  exact O.sum_mem fun σ _ => O.mul_mem (intCast_mem O _) (O.prod_mem fun i _ => h _ _)
theorem Par.det_ne (hg : Par k O g) (τ : ι) : (g τ).det ≠ 0 := (hg τ).2.1
theorem Par.inv (hg : Par k O g) : Par k O g⁻¹ := fun τ => by
  refine ⟨fun i j => ?_, ?_, ?_, fun i j hi hij => ?_⟩
  · rw [Pi.inv_apply, Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul, Matrix.adjugate_apply]
    refine O.mul_mem (hg τ).2.2.1 (det_mem fun a b => ?_)
    rw [Matrix.updateRow_apply]
    split_ifs
    · rw [Pi.single_apply]; split_ifs; exacts [O.one_mem, O.zero_mem]
    · exact (hg τ).1 a b
  · rw [Pi.inv_apply, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_ne_zero (hg.det_ne τ)
  · rw [Pi.inv_apply, Matrix.det_nonsing_inv, Ring.inverse_eq_inv', _root_.inv_inv]; exact det_mem (hg τ).1
  · have := (g τ).invertibleOfIsUnitDet (Ne.isUnit (hg.det_ne τ))
    have hb : (g τ).BlockTriangular fun i => OrderDual.toDual (min (i : ℕ) (k τ)) := fun a b hab => by
      have hab' : min (a : ℕ) (k τ) < min (b : ℕ) (k τ) := hab
      exact (hg τ).2.2.2 a b (by omega) (by show (a : ℕ) < b; omega)
    refine Matrix.blockTriangular_inv_of_blockTriangular hb ?_
    show min (i : ℕ) (k τ) < min (j : ℕ) (k τ)
    have : (i : ℕ) < j := hij
    omega
theorem Par.map (hg : Par k O g) (φ : K →+* K') {O' : Subring K'} (h : ∀ x ∈ O, φ x ∈ O') : Par k O' (g.map φ) :=
  fun τ => ⟨fun i j => h _ ((hg τ).1 i j), by rw [Mat.det_map]; exact (map_ne_zero φ).2 (hg.det_ne τ),
    by rw [Mat.det_map, ← map_inv₀]; exact h _ (hg τ).2.2.1,
    fun i j hi hij => by show φ (g τ i j) = 0; rw [(hg τ).2.2.2 i j hi hij, map_zero]⟩
end Par
variable {F : Type} [Field F] {Ω Ω' : Type} [Field Ω] [Algebra F Ω] [Field Ω'] [Algebra F Ω']
structure Fr (M : RatModel F Ω) (m k : ι → ℕ) : Type where

  S : M.Z → Set (Mat m Ω)
  loc : ∀ z, ∃ (U : M.Z.Opens) (A : Mat m Ω), z ∈ U ∧ (∀ τ, (A τ).det ≠ 0) ∧
    ∀ z' ∈ U, ∀ A', A' ∈ S z' ↔ Par k (M.O z').toSubring (A' * A⁻¹)
namespace Fr
variable {M : RatModel F Ω} {k : ι → ℕ}
def ofBasis (M : RatModel F Ω) (k : ι → ℕ) (A : Mat m Ω) (hA : ∀ τ, (A τ).det ≠ 0) : Fr M m k where
  S z := {A' | Par k (M.O z).toSubring (A' * A⁻¹)}
  loc _ := ⟨⊤, A, trivial, hA, fun _ _ _ => Iff.rfl⟩
instance : Inhabited (Fr M m k) := ⟨ofBasis M k 1 fun _ => by simp⟩
variable (S : Fr M m k)
variable {S} {z : M.Z} {A A' : Mat m Ω}
end Fr
def Rad {K : Type} [Field K] (O : Subring K) (g : K) : Prop :=
  g ≠ 0 ∧ g ∈ O ∧ ∀ (x : K) (n : ℕ), x ∈ O → x ^ n / g ∈ O → x / g ∈ O
def KeepsRad (M : RatModel F Ω) (M' : RatModel F Ω') (φ : Ω →ₐ[F] Ω') (f : M'.Z ⟶ M.Z) : Prop :=
  ∀ (z' : M'.Z) (g : Ω), Rad (M.O (f z')).toSubring g → Rad (M'.O z').toSubring (φ g)
def Bears {M' : RatModel F Ω'} {k' : ι → ℕ} (S' : Fr M' m k') (φ : Ω →ₐ[F] Ω') (A : Mat m Ω) {K : Type} [Field K]
    (h : Mat m K) (p : Sp K ⟶ M'.Z) : Prop :=
  ∃ A' ∈ S'.S (p (IsLocalRing.closedPoint K)), Par k' ⊤ (h * ((A' * (A.map φ)⁻¹).map (M'.val p))⁻¹)
structure Refines {M : RatModel F Ω} {M' : RatModel F Ω'} {k k' : ι → ℕ} (S : Fr M m k) (S' : Fr M' m k')
    (φ : Ω →ₐ[F] Ω') (f : M'.Z ⟶ M.Z) : Prop where
  le : k ≤ k'
  hom : M.IsHom M' φ f
  sub : ∀ z', ∀ A' ∈ S'.S z', ∀ A ∈ S.S (f z'), Par k (M'.O z').toSubring (A' * (A.map φ)⁻¹)
  rad : KeepsRad M M' φ f
  lifts : ∀ (K : Type) [Field K] (x : Sp K ⟶ M.Z), ∀ A ∈ S.S (x (IsLocalRing.closedPoint K)), ∀ h : Mat m K,
    Par k ⊤ h → ∃! p : Sp K ⟶ M'.Z, p ≫ f = x ∧ Bears S' φ A h p
def Good (M : RatModel F Ω) (d : ℕ) : Prop :=
  IsProjOver M.s ∧ SmoothOfRelativeDimension d M.s ∧ GeometricallyIntegral M.s
def AffCover (M : RatModel F Ω) (M' : RatModel F Ω') (φ : Ω →ₐ[F] Ω') (f : M'.Z ⟶ M.Z) (r : ℕ) : Prop :=
  M.IsHom M' φ f ∧ ∀ z' : M'.Z, ∃ (U : M'.Z.Opens) (W : M.Z.Opens) (t : Fin r → Ω'), IsAffineOpen U ∧ IsAffineOpen W ∧
    z' ∈ U ∧ (∀ y ∈ U, f y ∈ W) ∧
    (∀ P : MvPolynomial (Fin r) Ω, MvPolynomial.eval₂ (φ : Ω →+* Ω') t P = 0 → P = 0) ∧
    M'.ringOn U = Algebra.adjoin F (φ '' (M.ringOn W : Set Ω) ∪ Set.range t)
structure ProjBundle (M : RatModel F Ω) {J : Type} [Fintype J] [DecidableEq J] (EE : M.Lat J) (M' : RatModel F Ω')
    (φ : Ω →ₐ[F] Ω') (f : M'.Z ⟶ M.Z) (s : J → Ω') : Prop where
  hom : M.IsHom M' φ f
  gen : ∀ B : Matrix J J Ω, B.det ≠ 0 → ∀ i, (B.map φ).mulVec s i ≠ 0 ∧ ∀ P : MvPolynomial {j // j ≠ i} Ω,
    MvPolynomial.eval₂ (φ : Ω →+* Ω') (fun j => (B.map φ).mulVec s j.1 / (B.map φ).mulVec s i) P = 0 → P = 0
  chart : ∀ (W : M.Z.Opens) (B : Matrix J J Ω), IsAffineOpen W → (W : Set M.Z).Nonempty →
    (∀ z ∈ W, EE.E z = Submodule.span (M.O z) (Set.range B)) →
    (∀ z', f z' ∈ W → ∃ i, M'.Div ((B.map φ).mulVec s) i z') ∧ ∀ i, (B.map φ).mulVec s i ≠ 0 →
      ∃ U : M'.Z.Opens, IsAffineOpen U ∧ (U : Set M'.Z) = {z' | f z' ∈ W ∧ M'.Div ((B.map φ).mulVec s) i z'} ∧
        M'.ringOn U = Algebra.adjoin F (φ '' (M.ringOn W : Set Ω) ∪
          Set.range fun j => (B.map φ).mulVec s j / (B.map φ).mulVec s i)
structure ProjPoints (M : RatModel F Ω) {J : Type} [Fintype J] [DecidableEq J] (EE : M.Lat J) (M' : RatModel F Ω')
    (φ : Ω →ₐ[F] Ω') (f : M'.Z ⟶ M.Z) (s : J → Ω') : Prop where
  hom : M.IsHom M' φ f
  cover : ∀ (z' : M'.Z) (B : Matrix J J Ω), B.det ≠ 0 → EE.E (f z') = Submodule.span (M.O (f z')) (Set.range B) →
    ∃ i, M'.Div ((B.map φ).mulVec s) i z'
  lifts : ∀ (K : Type) [Field K] (x : Sp K ⟶ M.Z) (B : Matrix J J Ω), B.det ≠ 0 →
    EE.E (x (IsLocalRing.closedPoint K)) = Submodule.span (M.O (x (IsLocalRing.closedPoint K))) (Set.range B) →
    ∀ c : J → K, c ≠ 0 → ∃! p : Sp K ⟶ M'.Z, p ≫ f = x ∧
      ∃ i, M'.Div ((B.map φ).mulVec s) i (p (IsLocalRing.closedPoint K)) ∧
        ∀ j, c j = c i * M'.val p ((B.map φ).mulVec s j / (B.map φ).mulVec s i)
abbrev Rest (m k : ι → ℕ) (τ : ι) : Type := {j : Fin (m τ) // k τ ≤ (j : ℕ)}
def dualBlock (k : ι → ℕ) (τ : ι) (A₀ A : Mat m Ω) : Matrix (Rest m k τ) (Rest m k τ) Ω :=
  ((((A * A₀⁻¹) τ).submatrix Subtype.val Subtype.val : Matrix (Rest m k τ) (Rest m k τ) Ω)⁻¹).transpose
def stepSet {M : RatModel F Ω} {k : ι → ℕ} (S : Fr M m k) (τ : ι) (hk : k τ < m τ) (A₀ : Mat m Ω) (M' : RatModel F Ω')
    (φ : Ω →ₐ[F] Ω') (f : M'.Z ⟶ M.Z) (s : Rest m k τ → Ω') (z' : M'.Z) : Set (Mat m Ω') :=
  {A' | (∀ A ∈ S.S (f z'), Par k (M'.O z').toSubring (A' * (A.map φ)⁻¹)) ∧
    ∃ a : Ω', ∀ j : Rest m k τ, (A' * (A₀.map φ)⁻¹) τ ⟨k τ, hk⟩ j.1 = a * s j}
section Var
variable (Y : GlobalTheory.ProjVar.Var F)
theorem valR_spMap_fromSpecStalk {X : Scheme.{0}} {x : X} {C : Type} [CommRing C] (ψ : X.presheaf.stalk x →+* C)
    {U : X.Opens} (hU : x ∈ U) (a : Γ(X, U)) :
    valR (spMap ψ ≫ X.fromSpecStalk x) U a = ψ (X.presheaf.germ U x hU a) := by
  have h : ⊤ ≤ X.fromSpecStalk x ⁻¹ᵁ U := fun w _ => by
    have : X.fromSpecStalk x w ∈ Set.range (X.fromSpecStalk x) := ⟨w, rfl⟩
    rw [Scheme.range_fromSpecStalk] at this
    exact Specializes.mem_open (x := X.fromSpecStalk x w) this U.isOpen hU
  have h' : ⊤ ≤ (spMap ψ ≫ X.fromSpecStalk x) ⁻¹ᵁ U := fun w _ => h (x := spMap ψ w) trivial
  have e : (X.fromSpecStalk x).appLE U ⊤ h = X.presheaf.germ U x hU ≫ (Scheme.ΓSpecIso _).inv := by
    rw [Scheme.Hom.appLE, Scheme.fromSpecStalk_app hU, Category.assoc, Category.assoc, ← Functor.map_comp]
    exact congrArg (_ ≫ ·) ((congrArg (_ ≫ ·) ((Spec (X.presheaf.stalk x)).presheaf.map_id _)).trans (Category.comp_id _))
  refine (GlobalTheory.Points.valR_appLE (spMap ψ) (X.fromSpecStalk x) h (GlobalTheory.Points.le_preimage_top _) a).symm.trans ?_
  rw [e]
  exact GlobalTheory.Points.valR_specMap (CommRingCat.ofHom ψ) _
theorem valF_fromSpecStalk {X : Scheme.{0}} [IsIntegral X] {U : X.Opens} (hU : genericPoint X ∈ U) (a : Γ(X, U)) :
    valF (F := X.functionField) (X.fromSpecStalk (genericPoint X)) U a = fnOf U hU a := by
  have := valR_spMap_fromSpecStalk (RingHom.id (X.presheaf.stalk (genericPoint X))) hU a
  rw [show spMap (RingHom.id (X.presheaf.stalk (genericPoint X))) = 𝟙 _ from Spec.map_id _, Category.id_comp] at this
  exact this
def ratOf : RatModel F Y.Fn where
  Z := Y.X
  s := Y.str
  sep := inferInstance
  lft := inferInstance
  qc := inferInstance
  pt := Y.X.fromSpecStalk (genericPoint Y.X)
  pt_s := by
    refine GlobalTheory.Points.ext_of_valR (isAffineOpen_top (Sp F)) (GlobalTheory.Points.le_preimage_top _)
      (GlobalTheory.Points.le_preimage_top _) fun a => ?_
    obtain ⟨a, rfl⟩ := (Scheme.ΓSpecIso (.of F)).commRingCatIsoToRingEquiv.symm.surjective a
    refine ((GlobalTheory.Points.valR_appLE _ Y.str (V := ⊤) le_top (GlobalTheory.Points.le_preimage_top _) _).symm.trans
      (valF_fromSpecStalk (X := Y.X) (U := ⊤) trivial _)).trans ?_
    exact (GlobalTheory.Points.valR_specMap (CommRingCat.ofHom (algebraMap F Y.Fn)) a).symm
  gen := by
    refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨_, Scheme.fromSpecStalk_closedPoint⟩, ?_⟩
    rintro _ ⟨w, rfl⟩
    have : w = IsLocalRing.closedPoint Y.Fn := Subsingleton.elim (α := PrimeSpectrum Y.Fn) _ _
    rw [this]
    exact Scheme.fromSpecStalk_closedPoint
  onto x := by
    obtain ⟨U, h, a, rfl⟩ := Y.X.presheaf.germ_exist (x := genericPoint Y.X) x
    exact ⟨U, a, ⟨_, h⟩, valF_fromSpecStalk h a⟩
variable {Y}
end Var
end GlobalTheory.FlagBundle


