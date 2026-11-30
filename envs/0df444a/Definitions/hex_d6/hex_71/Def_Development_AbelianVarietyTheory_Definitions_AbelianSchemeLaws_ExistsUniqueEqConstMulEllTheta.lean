-- Prove2me | Definitions.hex_d6.hex_71.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_ExistsUniqueEqConstMulEllTheta
-- name    : Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_ExistsUniqueEqConstMulEllTheta
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T09:07:15.125259+00:00
-- url     : https://prove2.me/theorems/d6712e76-559f-5212-b940-e4fc8ce258eb
-- title:
--   Exists Unique Eq Const Mul Ell Theta
-- statement:
--   Definitions and structural lemmas for Exists Unique Eq Const Mul Ell Theta, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AbelianSchemeLaws/ExistsUniqueEqConstMulEllTheta.lean

import Mathlib
import Definitions.hex_ce.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_OpensRangeChartYSupOpensRangeChartZ
import Definitions.hex_52.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_ExistsUniqueEqConstMulOriginSec
import Definitions.hex_a7.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsStandardSmoothOfRelativeDimensionAwayJacobian
import Definitions.hex_76.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_AddXYZOrChordXYZOrOriginXYZNeZero
import Definitions.hex_63.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_ExistsLiftAddOfIsReducedEq
import Definitions.hex_ce.hex_1d.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_ExistsGrpObjIsAddLawHom
import Definitions.hex_4b.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeSchemeOver
import Definitions.hex_db.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_SurjectiveFst
import Definitions.hex_6e.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsoLineBundleOfRegularPullbacksSameZeroScheme
import Definitions.hex_91.hex_24.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_SymmetricLineBundleOfRegularSection
import Definitions.hex_66.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_KernelPolarisationTrivialOfSectionsVanishZero
import Definitions.hex_ba.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_OriginLineBundlePolarisation
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_86.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_EigLatBasis
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_67.hex_2f.Thm_GlobalTheory_SameZeroScheme_exists_isGen_linComb
import Theorems.hex_81.hex_1b.Thm_GlobalTheory_SymOfZeroDivisor_appLE_mem_nonZeroDivisors
import Theorems.hex_d3.hex_f3.Thm_GlobalTheory_SymOfZeroDivisor_inv_eq_zero_iff
import Theorems.hex_36.hex_37.Thm_GlobalTheory_WeierstrassCurve_affineFnEquiv_affineX
import Theorems.hex_d6.hex_3c.Thm_GlobalTheory_WeierstrassCurve_affineFnEquiv_affineY
import Theorems.hex_02.hex_14.Thm_GlobalTheory_WeierstrassCurve_affineFnEquiv_algebraMap
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_dc.hex_75.Thm_GlobalTheory_WeierstrassCurve_affinePointEquiv_apply
import Theorems.hex_e2.hex_74.Thm_GlobalTheory_WeierstrassCurve_affinePointEquiv_symm_zeroOver
import Theorems.hex_50.hex_38.Thm_GlobalTheory_WeierstrassCurve_appLE_originSec_eq_zero_iff
import Theorems.hex_10.hex_19.Thm_GlobalTheory_WeierstrassCurve_appLE_sec_pull_originLB_eq_zero
import Theorems.hex_77.hex_2e.Thm_GlobalTheory_WeierstrassCurve_isAbelianScheme_schemeOver
import Theorems.hex_93.hex_48.Thm_GlobalTheory_WeierstrassCurve_isGen_one_pull_zero
import Theorems.hex_96.hex_55.Thm_GlobalTheory_WeierstrassCurve_not_isGen_originLB
import Theorems.hex_4f.hex_1f.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_some
import Theorems.hex_cf.hex_a0.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_toAffineLift
import Theorems.hex_68.hex_1c.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_zero
import Theorems.hex_b8.hex_fe.Thm_GlobalTheory_WeierstrassCurve_originFnEquiv_algebraMap
import Theorems.hex_1d.hex_91.Thm_GlobalTheory_WeierstrassCurve_originFnEquiv_originW
import Theorems.hex_4c.hex_dc.Thm_GlobalTheory_WeierstrassCurve_originFnEquiv_originZ
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_75.hex_29.Thm_GlobalTheory_WeierstrassCurve_projectivePointEquiv_apply
import Theorems.hex_cc.hex_23.Thm_GlobalTheory_WeierstrassCurve_projectivePointEquiv_symm_zeroOver
import Theorems.hex_cd.hex_14.Thm_GlobalTheory_WeierstrassCurve_pt_congr
import Theorems.hex_78.hex_3b.Thm_GlobalTheory_WeierstrassCurve_relAmple_originLB
import Theorems.hex_c1.hex_7f.Thm_GlobalTheory_kTriv_of_sections_vanish_on_zero
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_16.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ArcWit_baseChange
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.affineFnEquiv_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineFnEquiv_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineFnEquiv_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.affinePointEquiv_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.affinePointEquiv_symm_zeroOver
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_some
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_toAffineLift
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_zero
attribute [local simp] GlobalTheory.WeierstrassCurve.originFnEquiv_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originFnEquiv_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originFnEquiv_originZ
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ
attribute [local simp] GlobalTheory.WeierstrassCurve.projectivePointEquiv_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.projectivePointEquiv_symm_zeroOver
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow


set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.WeierstrassCurve GlobalTheory.AddLaw
namespace GlobalTheory.WeierstrassCurve
variable {R : Type} [CommRing R] (W : _root_.WeierstrassCurve R)
variable [W.IsElliptic]
theorem appLE_originSec_eq_zero_iff_eSec (T : Scheme.{0}) (t : T ⟶ (schemeOver W).left)
    (i : (originLB W).ι) (h : ⊤ ≤ t ⁻¹ᵁ (originLB W).U i) :
    (t.appLE ((originLB W).U i) ⊤ h).hom ((originSec W).f i) = 0 ↔
      t = t ≫ (schemeOver W).hom ≫ eSec (schemeOver W) := by
  rw [show eSec (schemeOver W) = zero W from one_left W]
  exact appLE_originSec_eq_zero_iff W t i h
theorem rigidified_originLB : Out.Rigidified (schemeOver W) (originLB W) := by
  unfold Out.Rigidified
  rw [show eSec (schemeOver W) = zero W from one_left W]
  exact ⟨_, isGen_one_pull_zero W⟩
theorem sym_originLB : Out.Sym (schemeOver W) (originLB W) := by
  intro s
  refine ⟨⊤, trivial, ?_⟩
  have : IsIso (GrpObj.inv : schemeOver W ⟶ schemeOver W).left :=
    inferInstanceAs (IsIso ((Over.forget _).map (GrpObj.inv : schemeOver W ⟶ schemeOver W)))
  have hreg := fun i V h => ((isRegularSec_originSec W i).resG (V := V) h).mem
  refine SameZeroScheme.exists_isGen_linComb (schemeOver W).left _ (originLB W) (originSec W) _ _
    (originLB_isLB W)
    (fun i V h => SymOfZeroDivisor.appLE_mem_nonZeroDivisors _ _ _ (hreg i) V h)
    (fun i V h => SymOfZeroDivisor.appLE_mem_nonZeroDivisors _ _ _ (hreg i) V h) ?_
  intro T t i j h h'
  rw [appLE_originSec_eq_zero_iff_eSec, appLE_originSec_eq_zero_iff_eSec, ← Category.assoc t]
  exact SymOfZeroDivisor.inv_eq_zero_iff (schemeOver W) _
theorem kTriv_originLB : Out.KTriv (schemeOver W) (originLB W) := by
  refine kTriv_of_sections_vanish_on_zero _ (schemeOver W) (originLB W) (originSec W)
    (originLB_isLB W) (appLE_originSec_eq_zero_iff_eSec W) ?_
  intro R' _ f Y φ q H s T t j h e
  rw [show eSec (schemeOver W) = zero W from one_left W] at e
  exact appLE_sec_pull_originLB_eq_zero W H s t j h e
def ellPolAV : Out.PolAV (Spec (CommRingCat.of R)) where
  A := schemeOver W
  grp := grpObj W
  isAb := isAbelianScheme_schemeOver R W W.isUnit_Δ (isCommMonObj W)
  g := 1
  smoothDim := smoothOfRelativeDimension_toSpec_of_isUnit W W.isUnit_Δ
  L := originLB W
  isLB := originLB_isLB W
  rigid := rigidified_originLB W
  sym := sym_originLB W
  ample := relAmple_originLB W
  ktriv := kTriv_originLB W
def ellTheta : (ellPolAV W).L.Sec := originSec W
section BaseChange
variable {R' : Type} [CommRing R'] {W' : _root_.WeierstrassCurve R'} [W'.IsElliptic]
  (f : R →+* R') (h : W.map f = W')
end BaseChange
theorem not_isGen_ellPolAV [Nontrivial R] (t : (ellPolAV W).L.Gen) : ¬ t.IsGen :=
  not_isGen_originLB W t
theorem weierstrass_0_0_1_neg_one_0_isElliptic : (⟨0, 0, 1, -1, 0⟩ : _root_.WeierstrassCurve ℚ).IsElliptic :=
  ⟨by
    have : (⟨0, 0, 1, -1, 0⟩ : _root_.WeierstrassCurve ℚ).Δ = 37 := by
      norm_num [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
        WeierstrassCurve.b₈]
    rw [this]
    exact Ne.isUnit (by norm_num)⟩
example : ∃ P : Out.PolAV (Spec (CommRingCat.of ℚ)), P.g = 1 ∧ ∀ t : P.L.Gen, ¬ t.IsGen :=
  haveI := weierstrass_0_0_1_neg_one_0_isElliptic
  ⟨ellPolAV ⟨0, 0, 1, -1, 0⟩, rfl, not_isGen_ellPolAV _⟩
example :
    let E : _root_.WeierstrassCurve ℚ := ⟨0, 0, 1, -1, 0⟩
    haveI : E.IsElliptic := weierstrass_0_0_1_neg_one_0_isElliptic
    ∃ x y z : specOver ℚ ℚ ⟶ (ellPolAV E).A,
      (∃ h, x.left = pt E ![0, 0, 1] h) ∧ (∃ h, y.left = pt E ![0, -1, 1] h) ∧
      (∃ h, z.left = pt E ![1, 0, 1] h) ∧ x⁻¹ = y ∧ x * x = z := by
  intro E
  have : E.IsElliptic := weierstrass_0_0_1_neg_one_0_isElliptic
  have h : ∀ a b : ℚ, b ^ 2 + b = a ^ 3 - a → IsUnimodularSol (E.baseChange ℚ) ![a, b, 1] :=
    fun a b e => isUnimodularSol_some (by
      rw [WeierstrassCurve.Affine.equation_iff]
      simp [E]
      linear_combination e)
  have h₀ := h 0 0 (by norm_num)
  have h₁ := h 0 (-1) (by norm_num)
  have h₂ := h 1 0 (by norm_num)
  refine ⟨ptOver E _ h₀, ptOver E _ h₁, ptOver E _ h₂, ⟨h₀, rfl⟩, ⟨h₁, rfl⟩, ⟨h₂, rfl⟩, ?_, ?_⟩
  · refine (ptOver_inv E h₀).trans (Over.OverMorphism.ext (pt_congr E _ h₀.neg ?_ h₁))
    simp [E, WeierstrassCurve.Projective.neg, WeierstrassCurve.Projective.negY]
  · refine ptOver_mul_ptOver E h₀ h₀ h₂ ⟨fun i j => ?_, fun i j => ?_⟩
    · rw [WeierstrassCurve.Projective.addXYZ_self]
      fin_cases i <;> fin_cases j <;> simp
    · fin_cases i <;> fin_cases j <;>
        simp [E, diagXYZ, diagX, diagY, diagZ, negDiagY, WeierstrassCurve.Projective.negY] <;>
        norm_num
end GlobalTheory.WeierstrassCurve


