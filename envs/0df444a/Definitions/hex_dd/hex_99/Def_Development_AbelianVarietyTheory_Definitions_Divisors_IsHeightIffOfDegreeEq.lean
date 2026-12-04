-- Prove2me | Definitions.hex_dd.hex_99.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHeightIffOfDegreeEq
-- name    : Development_AbelianVarietyTheory_Definitions_Divisors_IsHeightIffOfDegreeEq
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T23:52:06.741014+00:00
-- url     : https://prove2.me/theorems/dd997bac-cc08-5bab-ba1e-8485f65ab056
-- title:
--   Is Height Iff Of Degree Eq
-- statement:
--   Definitions and structural lemmas for Is Height Iff Of Degree Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsHeightIffOfDegreeEq.lean

import Mathlib
import Definitions.hex_69.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointHeight
import Definitions.hex_d2.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BlockSphereMeanLinForm
import Definitions.hex_0e.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemSubPtsCutBaseChangeIff
import Definitions.hex_72.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SmoothOfRelativeDimensionPspace
import Definitions.hex_e1.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IrreducibleOfIrreducibleMap
import Theorems.hex_de.hex_d2.Thm_GlobalTheory_Adelic_projSys_birational
import Theorems.hex_cc.hex_f6.Thm_GlobalTheory_Adelic_projSys_del_eq_one
import Theorems.hex_43.hex_01.Thm_GlobalTheory_Adelic_projSys_indep
import Theorems.hex_0c.hex_ce.Thm_GlobalTheory_Adelic_projSys_noContract
import Theorems.hex_e5.hex_1d.Thm_GlobalTheory_AmpleModel_coord_ne_top
import Theorems.hex_aa.hex_12.Thm_GlobalTheory_Cube_SemiHom_homology_cechClass
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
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
import Theorems.hex_38.hex_d8.Thm_GlobalTheory_Twist_zfun_zpowSec
import Theorems.hex_99.hex_c5.Thm_GlobalTheory_Twist_zfun_zpull
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_27.hex_b5.Thm_GlobalTheory_cechAbAug_apply
import Theorems.hex_46.hex_e3.Thm_GlobalTheory_cechAbCubeMap_app_apply
import Theorems.hex_82.hex_57.Thm_GlobalTheory_cechAbHMap_id
import Theorems.hex_73.hex_ea.Thm_GlobalTheory_cechAbHZeroEquiv_symm_apply
import Theorems.hex_72.hex_b0.Thm_GlobalTheory_coh_disjointEquiv_apply
import Theorems.hex_45.hex_09.Thm_GlobalTheory_coh_sigmaEquiv_lof
import Theorems.hex_c9.hex_f6.Thm_GlobalTheory_interNumOn_id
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
attribute [local simp] GlobalTheory.Cube.SemiHom.homology_cechClass
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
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
attribute [local simp] GlobalTheory.Twist.zfun_zpowSec
attribute [local simp] GlobalTheory.Twist.zfun_zpull
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.cechAbAug_apply
attribute [local simp] GlobalTheory.cechAbCubeMap_app_apply
attribute [local simp] GlobalTheory.cechAbHMap_id
attribute [local simp] GlobalTheory.cechAbHZeroEquiv_symm_apply
attribute [local simp] GlobalTheory.coh.disjointEquiv_apply
attribute [local simp] GlobalTheory.coh.sigmaEquiv_lof
attribute [local simp] GlobalTheory.interNumOn_id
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


set_option autoImplicit false
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.Adelic
open CategoryTheory AlgebraicGeometry TopologicalSpace MvPolynomial NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.ChowHt
section Sizes
variable {F K : Type} [Field F] [Field K] {N n : ℕ}
def finSize (w : Matrix (Fin N) (Fin n) F) (φ : F →+* K) (v : AbsoluteValue K ℝ) (y : Fin N → K) : ℝ :=
  ⨆ k, v (∑ j, φ (w j k) * y j)
def archSize (A : Matrix (Fin N) (Fin N) ℂ) (y : Fin N → ℂ) : ℝ := Real.sqrt (∑ i, ‖∑ j, A j i * y j‖ ^ 2)
variable {Ω : Type} [Field Ω] [Algebra F Ω]
abbrev coordField (F : Type) [Field F] [Algebra F Ω] (y : Fin N → Ω) : IntermediateField F Ω :=
  IntermediateField.adjoin F (Set.range y)
instance numberField_coordField [NumberField F] [Algebra.IsAlgebraic F Ω] (y : Fin N → Ω) :
    NumberField (coordField F y) :=
  have : FiniteDimensional F (coordField F y) :=
    IntermediateField.finiteDimensional_adjoin fun x _ => (Algebra.IsAlgebraic.isAlgebraic x).isIntegral
  NumberField.of_module_finite F _
def vecHeight [NumberField F] [Algebra.IsAlgebraic F Ω] (w : Matrix (Fin N) (Fin n) F)
    (A : (F →+* ℂ) → Matrix (Fin N) (Fin N) ℂ) (y : Fin N → Ω) : ℝ :=
  pointHeight w A (K := coordField F y) fun j => ⟨y j, IntermediateField.subset_adjoin _ _ ⟨j, rfl⟩⟩
end Sizes
structure HermSys (F : Type) [Field F] [NumberField F] extends LinSys F where

  n : ℕ

  w : Matrix (Fin N) (Fin n) F

  A : (F →+* ℂ) → Matrix (Fin N) (Fin N) ℂ

  abelian₂ : ℝ
namespace HermSys
variable {F : Type} [Field F] [NumberField F] (T : HermSys F)
def gen (k : Fin T.n) : T.L.Sec := T.comb (T.w.col k)
def lattice : Submodule (𝓞 F) (Fin T.N → F) := Submodule.span (𝓞 F) (Set.range T.w.col)
def latticeOver (E : Type) [Field E] [Algebra F E] : Submodule (𝓞 E) (Fin T.N → E) :=
  Submodule.span (𝓞 E) (Set.range (T.w.map (algebraMap F E)).col)
def wVec {E : Type} [Field E] [Algebra F E] (x : Fin T.n → E) : Fin T.N → E := (T.w.map (algebraMap F E)).mulVec x
def normAt {E : Type} [Field E] [Algebra F E] (τ : E →+* ℂ) (u : Fin T.N → E) : ℝ :=
  frameNorm (T.A (τ.comp (algebraMap F E))) fun j => τ (u j)
def meanLogNorm {E : Type} [Field E] [NumberField E] [Algebra F E] (u : Fin T.N → E) : ℝ :=
  (∑ τ : E →+* ℂ, Real.log (T.normAt τ u)) / (Module.finrank ℚ E : ℝ)
def meanLogMaxNorm : ℝ := (∑ σ : F →+* ℂ, Real.log (⨆ k, T.normAt σ (T.w.col k))) / (Module.finrank ℚ F : ℝ)
def Spans : Prop := Submodule.span F (Set.range T.w.col) = ⊤
structure IsAlgebraicData : Prop where

  variety : T.IsVariety

  indep : T.Indep

  spans : T.Spans

  bpf : T.BasePointFree
def Hermitian : Prop := ∀ σ, (T.A σ).det ≠ 0
def ConjInvariant : Prop := ConjCompat T.A
def NormsLe : Prop := ∀ (k : Fin T.n) (σ : F →+* ℂ), T.normAt σ (T.w.col k) ≤ T.abelian₂
def IntGenerates : Prop := ∀ u ∈ T.lattice, u ∈ Submodule.span ℤ (Set.range T.w.col)
structure ShortGenerators : Prop where

  int : T.IntGenerates

  le : T.NormsLe

  one_le : 1 ≤ T.abelian₂
structure IsMetrized : Prop where

  alg : T.IsAlgebraicData

  herm : T.Hermitian

  conj : T.ConjInvariant

  le : T.NormsLe

  del_pos : 0 < T.del
def IsHeight (h : ℝ) : Prop :=
  ∃ (d : ℕ) (f : MvPolynomial (Fin (T.D + 1) × Fin T.N) F), 0 < d ∧ IsChowForm T.imageIdeal T.D d f ∧
    ((T.D : ℝ) + 1) * d * h = formHeight d T.w T.A f
def baseChange (E : Type) [Field E] [NumberField E] [Algebra F E] : HermSys E where
  toLinSys := T.toLinSys.baseChange E
  n := T.n
  w := T.w.map (algebraMap F E)
  A τ := T.A (τ.comp (algebraMap F E))
  abelian₂ := T.abelian₂
section Norms
variable {K : Type} [Field K] {φ : F →+* K} {σ : F →+* ℂ}
def finNorm (v : AbsoluteValue K ℝ) (x : T.PtOver φ) (u : Fin T.N → K) : ℝ :=
  v (∑ j, u j * T.coords x.1 j) / finSize T.w φ v (T.coords x.1)
def finNormPow (v : AbsoluteValue K ℝ) (x : T.PtOver φ) {m : ℤ} (f : (lbZPow T.L m).Sec) : ℝ :=
  v (T.powVal x.1 f) / finSize T.w φ v (T.coords x.1) ^ m
def archNorm (x : T.PtOver σ) (u : Fin T.N → ℂ) : ℝ :=
  ‖∑ j, u j * T.coords x.1 j‖ / archSize (T.A σ) (T.coords x.1)
def archNormPow (x : T.PtOver σ) {m : ℤ} (f : (lbZPow T.L m).Sec) : ℝ :=
  ‖T.powVal x.1 f‖ / archSize (T.A σ) (T.coords x.1) ^ m
variable {T}
end Norms
def ptHeight {Ω : Type} [Field Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] (x : T.Pt Ω) : ℝ :=
  vecHeight T.w T.A (T.coords x.1)
abbrev geomPts (E : Type) [Field E] [Algebra F E] (I : (T.toLinSys.baseChange E).Y.IdealSheafData) :
    Set ((T.toLinSys.baseChange E).Pt (AlgebraicClosure E)) :=
  (T.toLinSys.baseChange E).subPts I (AlgebraicClosure E)
def cycleHeight (E : Type) [Field E] [Algebra F E] [FiniteDimensional F E]
    (I : (T.toLinSys.baseChange E).Y.IdealSheafData) : ℝ :=
  haveI : Algebra.IsAlgebraic F (AlgebraicClosure E) := Algebra.IsAlgebraic.trans F E _
  ∑ᶠ x ∈ T.geomPts E I, T.ptHeight (LinSys.toBase x)
abbrev linSection (E : Type) [Field E] [Algebra F E] (s : Fin T.D → Fin T.N → E) :
    (T.toLinSys.baseChange E).Y.IdealSheafData :=
  (T.toLinSys.baseChange E).cut s
end HermSys
structure Tuple (F : Type) [Field F] [NumberField F] extends HermSys F where

  bd : Closeds Y

  j₀ : ℕ

  th : (lbPow L j₀).Sec
namespace Tuple
variable {F : Type} [Field F] [NumberField F] (T : Tuple F)
def U : T.Y.Opens := T.bd.compl
structure IsGeometric : Prop where

  alg : T.IsAlgebraicData

  bd_ne : T.bd ≠ ⊤
structure IsBirationalOffBoundary : Prop where

  birational : T.Birational

  noContract : T.NoContract T.bd

  one_le : 1 ≤ T.j₀

  th_ne : T.th ≠ 0

  th_vanish : ∀ y ∈ T.bd, y ∉ nonzeroLocus T.th
structure IsAdelic : Prop where

  geom : T.IsGeometric

  bir : T.IsBirationalOffBoundary

  herm : T.Hermitian

  conj : T.ConjInvariant

  short : T.ShortGenerators
def theta (h : ℝ) : ℝ := T.n * T.D * T.j₀ * T.del * (2 + |h| + Real.log T.abelian₂)
def InOpen (E : Type) [Field E] [Algebra F E] (I : (T.toLinSys.baseChange E).Y.IdealSheafData) : Prop :=
  ∀ y ∈ I.support, T.toLinSys.bcFst E y ∈ T.U
structure IsGoodSection (E : Type) [Field E] [Algebra F E] (s : Fin T.D → Fin T.N → E) : Prop where

  finiteEtale : (T.toLinSys.baseChange E).IsFiniteEtaleSub (T.linSection E s)

  inOpen : T.InOpen E (T.linSection E s)
end Tuple
abbrev projTuple (M : ℕ) : Tuple ℚ where
  toLinSys := projSys ℚ M
  n := M + 1
  w := 1
  A _ := 1
  abelian₂ := 1
  bd := (ProjSpace.chart ℚ M (Fin.last M)).compl
  j₀ := 1
  th := secToPow (ProjSpace.coord ℚ M (Fin.last M)) 1
namespace projTuple
variable (M : ℕ)
end projTuple
example : (projTuple 1).U ≠ ⊤ := fun h =>
  AmpleModel.coord_ne_top ℚ ((ProjSpace.nonzeroLocus_coord ℚ 1 1).trans
    ((Opens.compl_compl (ProjSpace.chart ℚ 1 1)).symm.trans h))
example : archSize ((2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ![1, 1] = Real.sqrt 8 := by
  simp [archSize, Fin.sum_univ_two, Matrix.one_apply]; norm_num
example : (projTuple 2).theta 1 = 18 := by
  have h : (projTuple 2).del = 1 := projSys.del_eq_one ℚ 2
  rw [Tuple.theta, h]; norm_num
end GlobalTheory.Adelic


