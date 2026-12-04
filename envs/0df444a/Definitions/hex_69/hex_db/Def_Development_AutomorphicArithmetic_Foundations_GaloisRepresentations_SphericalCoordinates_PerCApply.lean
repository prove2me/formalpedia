-- Prove2me | Definitions.hex_69.hex_db.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_PerCApply
-- name    : Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SphericalCoordinates_PerCApply
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T00:18:51.716975+00:00
-- url     : https://prove2.me/theorems/69dbfeef-64f5-5056-8996-3c5f9ba72241
-- title:
--   Per CApply
-- statement:
--   Definitions and structural lemmas for Per CApply, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/SphericalCoordinates/PerCApply.lean

import Mathlib
import Definitions.hex_49.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealMapOneInjective
import Definitions.hex_c1.hex_30.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsGaloisCover
import Definitions.hex_c7.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HxiTZeroComb
import Theorems.hex_bf.hex_4c.Thm_GlobalTheory_AlgChart_restr_source
import Theorems.hex_93.hex_91.Thm_GlobalTheory_Cartier_IsRegularFn_pow
import Theorems.hex_4c.hex_b0.Thm_GlobalTheory_CechDR_SemiHom_coe_mOm
import Theorems.hex_07.hex_d0.Thm_GlobalTheory_CechDR_SemiHom_comp
import Theorems.hex_aa.hex_12.Thm_GlobalTheory_Cube_SemiHom_homology_cechClass
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_0e.hex_6c.Thm_GlobalTheory_KS_opT_zero_comb
import Theorems.hex_74.hex_c1.Thm_GlobalTheory_Kempf_interSheaf_map_hom_app
import Theorems.hex_e3.hex_78.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_map
import Theorems.hex_ef.hex_3f.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_obj
import Theorems.hex_55.hex_a0.Thm_GlobalTheory_Kempf_toInter_app_hom_app
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_5b.hex_0c.Thm_GlobalTheory_ProjSpace_ptEquiv_mk
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f6.hex_5b.Thm_GlobalTheory_QCoh_biprodSectionsEquiv_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_19.hex_66.Thm_GlobalTheory_SheafLES_map_id
import Theorems.hex_f3.hex_c1.Thm_GlobalTheory_SheafLES_map_zero_hom
import Theorems.hex_28.hex_c3.Thm_GlobalTheory_SheafLES_res_id
import Theorems.hex_19.hex_92.Thm_GlobalTheory_SheafLES_toAbSheaf_map_hom
import Theorems.hex_83.hex_e0.Thm_GlobalTheory_SheafLES_toAbSheaf_obj_obj
import Theorems.hex_b0.hex_1d.Thm_GlobalTheory_SheafPull_closedEquiv_apply
import Theorems.hex_fc.hex_64.Thm_GlobalTheory_SheafPull_pushEquiv_apply
import Theorems.hex_bb.hex_5a.Thm_GlobalTheory_TopForm_formMap_dForm
import Theorems.hex_04.hex_f6.Thm_GlobalTheory_altRestrictScalars_apply
import Theorems.hex_27.hex_b5.Thm_GlobalTheory_cechAbAug_apply
import Theorems.hex_46.hex_e3.Thm_GlobalTheory_cechAbCubeMap_app_apply
import Theorems.hex_82.hex_57.Thm_GlobalTheory_cechAbHMap_id
import Theorems.hex_73.hex_ea.Thm_GlobalTheory_cechAbHZeroEquiv_symm_apply
import Theorems.hex_1f.hex_47.Thm_GlobalTheory_jacAlt_apply
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_a8.hex_a9.Thm_GlobalTheory_presheafCechHZeroEquiv_symm_apply
import Theorems.hex_db.hex_dd.Thm_GlobalTheory_sectionsOn_equivOfSMul_apply
import Theorems.hex_eb.hex_38.Thm_P2M_GlobalTheory_SheafLES___map_026ec4bafb10
import Theorems.hex_66.hex_b3.Thm_P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
import Theorems.hex_02.hex_41.Thm_P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
import Theorems.hex_11.hex_b7.Thm_P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60
import Theorems.hex_9a.hex_c6.Thm_P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AlgChart.restr_source
attribute [local simp] GlobalTheory.CechDR.SemiHom.coe_mOm
attribute [local simp] GlobalTheory.Cube.SemiHom.homology_cechClass
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.KS.opT_zero_comb
attribute [local simp] GlobalTheory.Kempf.interSheaf_map_hom_app
attribute [local simp] GlobalTheory.Kempf.interSheaf_obj_obj_map
attribute [local simp] GlobalTheory.Kempf.interSheaf_obj_obj_obj
attribute [local simp] GlobalTheory.Kempf.toInter_app_hom_app
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.ProjSpace.ptEquiv_mk
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.biprodSectionsEquiv_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.SheafLES.map_id
attribute [local simp] GlobalTheory.SheafLES.map_zero_hom
attribute [local simp] GlobalTheory.SheafLES.res_id
attribute [local simp] GlobalTheory.SheafLES.toAbSheaf_map_hom
attribute [local simp] GlobalTheory.SheafLES.toAbSheaf_obj_obj
attribute [local simp] GlobalTheory.SheafPull.closedEquiv_apply
attribute [local simp] GlobalTheory.SheafPull.pushEquiv_apply
attribute [local simp] GlobalTheory.TopForm.formMap_dForm
attribute [local simp] GlobalTheory.altRestrictScalars_apply
attribute [local simp] GlobalTheory.cechAbAug_apply
attribute [local simp] GlobalTheory.cechAbCubeMap_app_apply
attribute [local simp] GlobalTheory.cechAbHMap_id
attribute [local simp] GlobalTheory.cechAbHZeroEquiv_symm_apply
attribute [local simp] GlobalTheory.jacAlt_apply
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.presheafCechHZeroEquiv_symm_apply
attribute [local simp] GlobalTheory.sectionsOn.equivOfSMul_apply
attribute [local simp] P2M_GlobalTheory_SheafLES___map_026ec4bafb10
attribute [local simp] P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
attribute [local simp] P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
attribute [local simp] P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60
attribute [local simp] P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
attribute [local simp] P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15


set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.PELU Filter Topology
open scoped Matrix
namespace UpperTheory.Gal.W2
def Flat {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] {Y : Scheme.{0}} (s : V → (Sp ℂ ⟶ Y)) (v₀ w : V) : Prop :=
  ∀ (U : Y.Opens) (f : Γ(Y, U)), ⊤ ≤ s v₀ ⁻¹ᵁ U → fderiv ℂ (fun v => valAt' (s v) U f) v₀ w = 0
variable {O : Type} [Ring O] {bar : O → O} {g : ℕ}
structure Sheet {X : Scheme.{0}} (s : X ⟶ Sp ℂ) (A : Over X) [GrpObj A] (D : PLat O bar)
    (ρ : O →+* Matrix (Fin g) (Fin g) ℂ) where
  u : (D.La →+ (Fin g → ℂ)) → (Sp ℂ ⟶ X)
  ex : ∀ P, (Fin g → ℂ) → (Over.mk (u P) ⟶ A)
  ov : ∀ P, IsPeriod D ρ P → u P ≫ s = spMap (RingHom.id ℂ)
  exp : ∀ P, IsPeriod D ρ P → IsExp (u P) (ex P)
  ker : ∀ P, IsPeriod D ρ P → ∀ z, ex P z = 1 ↔ z ∈ P.range
  lin : ∀ P P' (h : (Fin g → ℂ) ≃ₗ[ℂ] (Fin g → ℂ)), IsPeriod D ρ P → IsPeriod D ρ P' → (∀ x, P' x = h (P x)) →
    ∀ z, (ex P' (h z)).left = (ex P z).left
  hol : ∀ (m : ℕ) (B : Set (Fin m → ℂ)) (P : (Fin m → ℂ) → (D.La →+ (Fin g → ℂ))), IsOpen B →
    IsHolPeriods D ρ B P → IsHolTo B (fun b => u (P b)) ∧
      IsHolTo (B ×ˢ Set.univ) (fun bz : (Fin m → ℂ) × (Fin g → ℂ) => (ex (P bz.1) bz.2).left)
  lift : ∀ (m : ℕ) (B : Set (Fin m → ℂ)) (y : (Fin m → ℂ) → (Sp ℂ ⟶ X)), IsOpen B →
    (∀ b ∈ B, y b ≫ s = spMap (RingHom.id ℂ)) → IsHolTo B y → ∀ b₀ ∈ B, ∀ P₀, IsPeriod D ρ P₀ → y b₀ = u P₀ →
    ∃ (B' : Set (Fin m → ℂ)) (P : (Fin m → ℂ) → (D.La →+ (Fin g → ℂ))),
      IsOpen B' ∧ b₀ ∈ B' ∧ B' ⊆ B ∧ IsHolPeriods D ρ B' P ∧ P b₀ = P₀ ∧ ∀ b ∈ B', u (P b) = y b
def Sheet.pt {X : Scheme.{0}} {s : X ⟶ Sp ℂ} {A : Over X} [GrpObj A] {D : PLat O bar}
    {ρ : O →+* Matrix (Fin g) (Fin g) ℂ} (S : Sheet s A D ρ) (k : ℕ) (P : D.La →+ (Fin g → ℂ))
    (z : Fin k → Fin g → ℂ) : Sp ℂ ⟶ (GlobalTheory.KS.pow A k).left :=
  (Pi.lift (fun j => S.ex P (z j)) : Over.mk (S.u P) ⟶ GlobalTheory.KS.pow A k).left
def IsHermOf (D : PLat O bar) (P₀ : D.La →+ (Fin g → ℂ)) (M₀ : Matrix (Fin g) (Fin g) ℂ) : Prop :=
  M₀.IsHermitian ∧ (∀ z : Fin g → ℂ, z ≠ 0 → 0 < (hermForm M₀ z z).re) ∧ ∀ x y, (hermForm M₀ (P₀ x) (P₀ y)).im = D.EF x y
def Csp (bar : O → O) (ρ : O →+* Matrix (Fin g) (Fin g) ℂ) (M₀ : Matrix (Fin g) (Fin g) ℂ) :
    Submodule ℂ (Matrix (Fin g) (Fin g) ℂ) where
  carrier := {C | Cᵀ * M₀ ∈ GlobalTheory.PerCoordU.Tsp bar ρ}
  zero_mem' := by simp
  add_mem' := by
    intro C C' h h'
    show (C + C')ᵀ * M₀ ∈ GlobalTheory.PerCoordU.Tsp bar ρ
    rw [Matrix.transpose_add, Matrix.add_mul]; exact add_mem h h'
  smul_mem' := by
    intro c C h
    show (c • C)ᵀ * M₀ ∈ GlobalTheory.PerCoordU.Tsp bar ρ
    rw [Matrix.transpose_smul, Matrix.smul_mul]; exact Submodule.smul_mem _ c h
def perC {L : Type} [AddCommGroup L] (P₀ : L →+ (Fin g → ℂ)) (C : Matrix (Fin g) (Fin g) ℂ) : L →+ (Fin g → ℂ) :=
  (GlobalTheory.PeriodCoord.realMap 1 C).toAddMonoidHom.comp P₀
def IsCoordC (bar : O → O) (ρ : O →+* Matrix (Fin g) (Fin g) ℂ) (M₀ : Matrix (Fin g) (Fin g) ℂ) {d : ℕ}
    (co : (Fin d → ℂ) →ₗ[ℂ] Matrix (Fin g) (Fin g) ℂ) : Prop :=
  Function.Injective co ∧ LinearMap.range co = Csp bar ρ M₀
def FixesPer (D : PLat O bar) (P₀ : D.La →+ (Fin g → ℂ)) (ga : D.La →ₗ[O] D.La) (H : Matrix (Fin g) (Fin g) ℂ) : Prop :=
  (∃ m : ℤ, 0 < m ∧ ∀ x y, D.EF (ga x) (ga y) = m * D.EF x y) ∧ ∀ x, P₀ (ga x) = H *ᵥ P₀ x
def fibMap {k : ℕ} (H : Matrix (Fin g) (Fin g) ℂ) (L : (Fin k → Fin g → ℂ) →ₗ[ℂ] (Fin k → Fin g → ℂ)) :
    (Fin k → Fin g → ℂ) →ₗ[ℂ] (Fin k → Fin g → ℂ) :=
  (LinearMap.pi fun j => (Matrix.toLin' H) ∘ₗ LinearMap.proj j) ∘ₗ L
def CorrEq {X Z : Scheme.{0}} {s : X ⟶ Sp ℂ} {A : Over X} [GrpObj A] {D : PLat O bar}
    {ρ : O →+* Matrix (Fin g) (Fin g) ℂ} (S : Sheet s A D ρ) {k : ℕ} (c₁ c₂ : (GlobalTheory.KS.pow A k).left ⟶ Z)
    (ga : D.La →ₗ[O] D.La) (L : (Fin k → Fin g → ℂ) →ₗ[ℂ] (Fin k → Fin g → ℂ)) : Prop :=
  ∀ P P'', IsPeriod D ρ P → IsPeriod D ρ P'' → (∀ x, P'' (ga x) = P x) → ∀ z, S.pt k P z ≫ c₂ = S.pt k P'' (L z) ≫ c₁
def lefTerm {d : ℕ} (A : Matrix (Fin d) (Fin d) ℂ) (y : ℂ) : ℂ := (1 - y • A).det / (1 - A).det
end UpperTheory.Gal.W2


