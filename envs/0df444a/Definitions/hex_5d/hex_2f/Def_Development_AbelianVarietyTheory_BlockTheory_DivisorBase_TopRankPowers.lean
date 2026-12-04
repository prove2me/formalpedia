-- Prove2me | Definitions.hex_5d.hex_2f.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_TopRankPowers
-- name    : Development_AbelianVarietyTheory_BlockTheory_DivisorBase_TopRankPowers
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T15:54:50.727018+00:00
-- url     : https://prove2.me/theorems/5d2fc3cd-ed2f-5921-8ec7-7e38b1f5f137
-- title:
--   Top Rank Powers
-- statement:
--   Definitions and structural lemmas for Top Rank Powers, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/TopRankPowers.lean

import Mathlib
import Definitions.hex_78.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasBoundedPolesGlobalData
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_05.hex_db.Thm_GlobalTheory_AbLaw_SecOnR_smul_def
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_bf.hex_4c.Thm_GlobalTheory_AlgChart_restr_source
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_0c.hex_67.Thm_GlobalTheory_ChowHt_IsChowFormInt_pos
import Theorems.hex_aa.hex_12.Thm_GlobalTheory_Cube_SemiHom_homology_cechClass
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_a3.hex_21.Thm_GlobalTheory_FiniteCoh_pi
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_4a.hex_cf.Thm_GlobalTheory_HermTools_IsExtension_basis_apply
import Theorems.hex_6d.hex_25.Thm_GlobalTheory_HermTools_IsExtension_finrank_eq
import Theorems.hex_96.hex_b7.Thm_GlobalTheory_HilbertSamuel_Data_MulStable_mem
import Theorems.hex_8f.hex_51.Thm_GlobalTheory_HilbertSamuel_Data_MulStable_mulBound
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_7d.hex_e7.Thm_GlobalTheory_IsGradedMap_liftQ
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_d6.hex_99.Thm_GlobalTheory_IsQuasiRegularSeq_baseChange
import Theorems.hex_74.hex_c1.Thm_GlobalTheory_Kempf_interSheaf_map_hom_app
import Theorems.hex_e3.hex_78.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_map
import Theorems.hex_ef.hex_3f.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_obj
import Theorems.hex_55.hex_a0.Thm_GlobalTheory_Kempf_toInter_app_hom_app
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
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
import Theorems.hex_33.hex_57.Thm_GlobalTheory_Vanishing_ProdChart_mulEquiv_apply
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
import Theorems.hex_18.hex_34.Thm_P2M_GlobalTheory_HilbertSamuel_Data_a__add_3d856adfeee1
import Theorems.hex_eb.hex_38.Thm_P2M_GlobalTheory_SheafLES___map_026ec4bafb10
import Theorems.hex_66.hex_b3.Thm_P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
import Theorems.hex_02.hex_41.Thm_P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
import Theorems.hex_11.hex_b7.Thm_P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60
import Theorems.hex_9a.hex_c6.Thm_P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_16.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ArcWit_baseChange
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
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
attribute [local simp] GlobalTheory.AlgChart.restr_source
attribute [local simp] GlobalTheory.Cube.SemiHom.homology_cechClass
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.HermTools.IsExtension.basis_apply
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
attribute [local simp] GlobalTheory.Vanishing.ProdChart.mulEquiv_apply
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
open CategoryTheory AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open GlobalTheory.CechPic GlobalTheory.CxPts GlobalTheory.HermTools GlobalTheory.Vanishing GlobalTheory.Adelic GlobalTheory.HilbertSamuel
open scoped TensorProduct
namespace GlobalTheory.IndefiniteRowSideFullHecke.RadicalPowers
def CplxEq {K V : Type} [Field K] [AddCommGroup V] [Module K V] (σ : K →+* ℂ) {m m' : ℕ}
    (c : Fin m → ℂ) (v : Fin m → V) (c' : Fin m' → ℂ) (v' : Fin m' → V) : Prop :=
  letI := σ.toAlgebra
  (∑ i, c i ⊗ₜ[K] v i : ℂ ⊗[K] V) = ∑ k, c' k ⊗ₜ[K] v' k
def cD (D : ℕ) : ℝ := 2 ^ (D + 1) * Real.pi ^ D / (D - 1).factorial
section OneField
variable {K : Type} [Field K] [NumberField K]
section Geo
variable (G : Geo K) (s : Fin G.D → Fin G.N → K) (σ : K →+* ℂ)
def rad (i : Fin G.D) : ℝ := G.normAt σ (s i)
def radSq : ℝ := ∑ i, rad G s σ i ^ 2
def radPow {a : ℕ} (α : MonoDeg (Fin G.D) a) : ℝ := ∏ i, rad G s σ i ^ α.1 i
def degS : ℕ :=
  letI := algebraΓOfHom ((G.ideal s).subschemeι ≫ G.str)
  Module.finrank K Γ((G.ideal s).subscheme, ⊤)
def mulPow {a j l : ℕ} (h : j + a = l) (α : MonoDeg (Fin G.D) a) : G.Sec j →ₗ[K] G.Sec l :=
  mulMono (isLB_tens G.K.isLB G.isLBA) G.isLB (G.sec s) α ((Nat.cast_add j a).symm.trans (congrArg _ h))
variable {G s} (hs : G.IsGood s)
def symOnGr {a j l : ℕ} (h : j + a = l) (V : Submodule K (G.Sec l)) :
    gr (G.ideal s) a V →ₗ[K] SymTarget G.str G.L₂ G.isLB (G.sec s) a j :=
  Submodule.liftQ _ (hs.sym h V) (ker_sym _ _ _ _ _ _ _ _ _ _ V).ge
def ExtensionBound (j : ℕ) : Prop :=
  ∀ (m : ℕ) (c : Fin m → ℂ) (g : Fin m → G.SecOn s j),
    ∃ (m' : ℕ) (c' : Fin m' → ℂ) (f : Fin m' → H0 G.str (G.adj₂ j) ⊤),
      CplxEq σ c' (fun k => hs.res j (G.mulE j (f k))) c g ∧
        G.sqInt j σ (∑ k, c' k • cval σ (f k)) ≤
          ENNReal.ofReal (34 * cD G.D * radSq G s σ ^ G.D * csq (hs.normOn j) σ c g)
end Geo
section Data
variable (X : Data K) (s : Fin X.D → Fin X.N → K) (σ : K →+* ℂ)
theorem add_sub_D : X.D + (X.T - X.D) = X.T := Nat.add_sub_cancel' ((Nat.le_succ _).trans X.le_T)
theorem sub_add {a : ℕ} (ha : a ≤ X.a₀) : X.T - a + a = X.T :=
  Nat.sub_add_cancel (by have := X.a₀_add; omega)
def spaceP : Submodule K (X.Sec X.T) :=
  ⨆ α : MonoDeg (Fin X.D) (X.T - X.D), (X.V X.D).map (mulPow X.toGeo s (add_sub_D X) α)
def spaceV : Submodule K (X.Sec X.T) := X.global X.T ⊔ spaceP X s
instance finiteDimensional_spaceP : FiniteDimensional K (spaceP X s) := by
  unfold spaceP
  infer_instance
instance finiteDimensional_spaceV : FiniteDimensional K (spaceV X s) := by
  unfold spaceV
  infer_instance
def liftConstSq (β κ : ℝ) (a : ℕ) : ℝ :=
  κ * β ^ (X.T + X.D + 1) * (34 * cD X.D) * X.Ra a * radSq X.toGeo s σ ^ X.D
def toTop (a : ℕ) : Fil (X.ideal s) a (X.global X.T) →ₗ[K] X.V X.T :=
  Submodule.inclusion (Fil_le.trans (X.global_le X.T le_rfl))
variable {X s} (hs : X.IsGood s)
def LiftBound (β κ : ℝ) {a : ℕ} (ha : a ≤ X.a₀) : Prop :=
  ∀ (m : ℕ) (c : Fin m → ℂ) (g : Fin m → SymTarget X.str X.L₂ X.isLB (X.sec s) a (X.T - a : ℕ)),
    ∃ (m' : ℕ) (c' : Fin m' → ℂ) (f : Fin m' → Fil (X.ideal s) a (X.global X.T)),
      CplxEq σ c' (fun k => hs.sym (sub_add X ha) (X.global X.T) (f k)) c g ∧
        cnrm (X.nm X.T) σ c' (fun k => toTop X s a (f k)) ≤
          Real.sqrt (liftConstSq X s σ β κ a) *
            Real.sqrt (∑ α, radPow X.toGeo s σ α ^ 2 * csq (hs.normOn (X.T - a)) σ c fun i => g i α)
end Data
end OneField
variable {F : Type} [Field F] [NumberField F] (X : Data F)
structure LocalHyp (β κ : (F →+* ℂ) → ℝ) : Prop where

  totallyComplex : IsTotallyComplex F

  beta_pos : ∀ σ, 0 < β σ

  kappa_pos : ∀ σ, 0 < κ σ

  pos : X.Positivity

  mulStable : X.MulStable

  mulBound : X.MulBound β

  integralBound : X.IntegralBound β κ
variable (E : Type) [Field E] [NumberField E] [Algebra F E]
structure IsChosen (s : Fin X.D → Fin X.N → E) : Prop where

  mem : ∀ i, s i ∈ X.latticeOver E

  good : (X.baseChange E).IsGood s

  degree : (degS (X.baseChange E).toGeo s : ℤ) = X.del
variable {E}
structure Ranks {s : Fin X.D → Fin X.N → E} (hs : (X.baseChange E).IsGood s) : Prop where

  bijective : ∀ (a : ℕ) (ha : a ≤ (X.baseChange E).a₀),
    Function.Bijective (symOnGr hs (sub_add (X.baseChange E) ha) (spaceV (X.baseChange E) s))

  finrank_eq : (Module.finrank E (spaceV (X.baseChange E) s) : ℤ) =
    X.R * X.del + Module.finrank E (spaceP (X.baseChange E) s)

  le_d : X.R * X.del ≤ (X.d : ℤ)

  d_pos : 0 < X.d

  z_nonneg : 0 ≤ X.z

  z_le_one : X.z ≤ 1

  one_sub_mul : (1 - X.z) * X.d = X.R * X.del
def Complexify : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (X : Data F) (β : (F →+* ℂ) → ℝ), IsTotallyComplex F → (∀ σ, 0 < β σ) →
    X.MulStable → X.MulBound β →
      (∀ σ, X.MulBoundAt σ (β σ)) ∧
        ∀ (E : Type) [Field E] [NumberField E] [Algebra F E], (X.baseChange E).MulStable
def Lifts : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (X : Data F) (β κ : (F →+* ℂ) → ℝ), LocalHyp X β κ →
    ∀ (E : Type) [Field E] [NumberField E] [Algebra F E] (s : Fin X.D → Fin X.N → E) (hs : IsChosen X E s),
      (∀ (τ : E →+* ℂ) (a : ℕ) (ha : a ≤ (X.baseChange E).a₀),
        ExtensionBound τ hs.good (X.T - a) ∧
          LiftBound (X := X.baseChange E) τ hs.good (β (τ.comp (algebraMap F E))) (κ (τ.comp (algebraMap F E))) ha) ∧
      Ranks X hs.good
def Statement : Prop := Complexify ∧ Lifts
example : cD 1 = 4 * Real.pi ∧ cD 2 = 8 * Real.pi ^ 2 := by
  constructor <;> norm_num [cD]
example {K V : Type} [Field K] [AddCommGroup V] [Module K V] (σ : K →+* ℂ) (a : K) (v : V) :
    CplxEq σ ![σ a] ![v] ![1] ![a • v] := by
  letI := σ.toAlgebra
  simp only [CplxEq, Fin.sum_univ_one, Matrix.cons_val_zero, TensorProduct.tmul_smul, TensorProduct.smul_tmul']
  exact congrArg (· ⊗ₜ[K] v) ((Algebra.smul_def a (1 : ℂ)).trans (mul_one _)).symm
end GlobalTheory.IndefiniteRowSideFullHecke.RadicalPowers


