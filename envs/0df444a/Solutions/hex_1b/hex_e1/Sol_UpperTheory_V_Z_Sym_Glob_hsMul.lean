-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Glob.hsMul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T05:17:12.188484+00:00
-- url     : https://prove2.me/submissions/647d9c1d-b983-4c19-af18-37c0ed97acea

import Definitions.hex_fd.hex_a0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_HodgeTateFromSandwich
import Definitions.hex_c1.hex_75.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_TraceFormulaEigenvalues_FormsFin
import Definitions.hex_0d.hex_85.Def_GroundTheory_LocalFields_NormCorrespondence
import Definitions.hex_3f.hex_95.Def_GroundTheory_GlobalFields_LocalFieldAtPlace
import Definitions.hex_ef.hex_56.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_ScalarTuples_IndexVal
import Theorems.hex_10.hex_a7.Thm_GroundTheory_Global_cycSub_apply
import Theorems.hex_2b.hex_db.Thm_GroundTheory_Global_normHom_apply
import Theorems.hex_49.hex_7e.Thm_GroundTheory_Global_piRep_apply
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
import Theorems.hex_fa.hex_dc.Thm_GroundTheory_GroupCoh_restrictEnd_apply
import Theorems.hex_8c.hex_8a.Thm_GroundTheory_LocalField_Abstract_coe_conjHom
import Theorems.hex_e1.hex_3d.Thm_GroundTheory_LocalField_Abstract_cosetConj_mk
import Theorems.hex_52.hex_33.Thm_GroundTheory_LocalField_Abstract_limitConj_mk
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_fc.hex_08.Thm_GroundTheory_LocalField_FormalGroup_Iso_ofIsUnit_hom
import Theorems.hex_83.hex_b3.Thm_GroundTheory_LocalField_StableFiltration_coe_smul_F
import Theorems.hex_25.hex_45.Thm_GroundTheory_LocalField_abelianRestrict_mk
import Theorems.hex_b2.hex_95.Thm_GroundTheory_LocalField_coe_conjUnits
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_cd.hex_13.Thm_GroundTheory_LocalField_coe_normUnits
import Theorems.hex_09.hex_a4.Thm_GroundTheory_LocalField_coe_smul_integerUnits
import Theorems.hex_21.hex_09.Thm_GroundTheory_LocalField_galoisEquivResidue_apply
import Theorems.hex_a1.hex_8d.Thm_GroundTheory_LocalField_index_range_normUnits_of_isAbelianGalois
import Theorems.hex_d9.hex_5d.Thm_GroundTheory_LocalField_integerToCompleted_apply
import Theorems.hex_2f.hex_0e.Thm_GroundTheory_LocalField_localClassFieldData_deg
import Theorems.hex_45.hex_73.Thm_GroundTheory_LocalField_localClassFieldData_val
import Theorems.hex_04.hex_b8.Thm_GroundTheory_LocalField_localClassFieldTheory_deg
import Theorems.hex_83.hex_4a.Thm_GroundTheory_LocalField_localClassFieldTheory_val
import Theorems.hex_fe.hex_f8.Thm_GroundTheory_LocalField_maximalUnramifiedExtensionGaloisEquiv_apply
import Theorems.hex_70.hex_f9.Thm_GroundTheory_LocalField_ord_zero
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_86.hex_6a.Thm_GroundTheory_LocalField_rootEval_C
import Theorems.hex_82.hex_ae.Thm_GroundTheory_LocalField_rootEval_X
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Global.cycSub_apply
attribute [local simp] GroundTheory.Global.normHom_apply
attribute [local simp] GroundTheory.Global.piRep_apply
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk
attribute [local simp] GroundTheory.GroupCoh.restrictEnd_apply
attribute [local simp] GroundTheory.LocalField.Abstract.coe_conjHom
attribute [local simp] GroundTheory.LocalField.Abstract.cosetConj_mk
attribute [local simp] GroundTheory.LocalField.Abstract.limitConj_mk
attribute [local simp] GroundTheory.LocalField.FormalGroup.Iso.ofIsUnit_hom
attribute [local simp] GroundTheory.LocalField.StableFiltration.coe_smul_F
attribute [local simp] GroundTheory.LocalField.abelianRestrict_mk
attribute [local simp] GroundTheory.LocalField.coe_conjUnits
attribute [local simp] GroundTheory.LocalField.coe_homeomorphOfIsAlgebraic
attribute [local simp] GroundTheory.LocalField.coe_normUnits
attribute [local simp] GroundTheory.LocalField.coe_smul_integerUnits
attribute [local simp] GroundTheory.LocalField.galoisEquivResidue_apply
attribute [local simp] GroundTheory.LocalField.integerToCompleted_apply
attribute [local simp] GroundTheory.LocalField.localClassFieldData_deg
attribute [local simp] GroundTheory.LocalField.localClassFieldData_val
attribute [local simp] GroundTheory.LocalField.localClassFieldTheory_deg
attribute [local simp] GroundTheory.LocalField.localClassFieldTheory_val
attribute [local simp] GroundTheory.LocalField.maximalUnramifiedExtensionGaloisEquiv_apply
attribute [local simp] GroundTheory.LocalField.ord_zero
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.rootEval_C
attribute [local simp] GroundTheory.LocalField.rootEval_X
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply


section
open UpperTheory.V.Z.Sym.Loc
namespace UpperTheory.V.Z.Sym.Glob
private theorem mem_val {K : Type} [Field K] (d : K) (u : Kˣ) :
    u ∈ val d ↔ ∃ a b : K, a ^ 2 - d * b ^ 2 = u := by
  constructor
  · rintro ⟨w, rfl⟩
    refine ⟨(w : QuadraticAlgebra K d 0).re, (w : QuadraticAlgebra K d 0).im, ?_⟩
    simp only [Units.coe_map, MonoidHom.coe_coe, QuadraticAlgebra.norm_def]
    ring
  · rintro ⟨a, b, h⟩
    have hn : QuadraticAlgebra.norm (⟨a, b⟩ : QuadraticAlgebra K d 0) = u := by
      rw [QuadraticAlgebra.norm_def]
      simp only
      linear_combination h
    have hw : IsUnit (⟨a, b⟩ : QuadraticAlgebra K d 0) :=
      QuadraticAlgebra.isUnit_iff_norm_isUnit.mpr (hn ▸ u.isUnit)
    refine ⟨hw.unit, Units.ext ?_⟩
    simp [hn]
private theorem algNorm {K : Type} [Field K] (d : K) (z : QuadraticAlgebra K d 0) :
    Algebra.norm K z = QuadraticAlgebra.norm z := by
  rw [Algebra.norm_apply, ← QuadraticAlgebra.det_toLinearMap_eq_norm]
  rfl
private theorem index_val {K : Type} [Field K] [CharZero K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (d : K) (hd : ¬ IsSquare d) : (val d).index = 2 := by
  classical
  haveI : IsSepClosure K (AlgebraicClosure K) :=
    IsSepClosure.of_isAlgClosure_of_perfectField K (AlgebraicClosure K)
  obtain ⟨α, hα⟩ : ∃ α : AlgebraicClosure K, α ^ 2 = algebraMap K (AlgebraicClosure K) d :=
    IsAlgClosed.exists_pow_nat_eq _ two_pos
  have hirr : Irreducible (Polynomial.X ^ 2 - Polynomial.C d : Polynomial K) := by
    refine X_pow_sub_C_irreducible_of_prime Nat.prime_two ?_
    intro b hb
    exact hd ⟨b, by rw [← hb]; ring⟩
  have hmin : (Polynomial.X ^ 2 - Polynomial.C d : Polynomial K) = minpoly K α :=
    minpoly.eq_of_irreducible_of_monic hirr (by simp [hα])
      (Polynomial.monic_X_pow_sub_C _ two_ne_zero)
  have hint : IsIntegral K α := Algebra.IsIntegral.isIntegral α
  set L : IntermediateField K (AlgebraicClosure K) := IntermediateField.adjoin K {α} with hL
  have hrank : Module.finrank K L = 2 := by
    rw [hL, IntermediateField.adjoin.finrank hint, ← hmin, Polynomial.natDegree_X_pow_sub_C]
  haveI : FiniteDimensional K L := Module.finite_of_finrank_eq_succ hrank
  haveI : Algebra.IsQuadraticExtension K L := ⟨hrank⟩
  haveI : IsAbelianGalois K L := IsAbelianGalois.of_isCyclic K L
  have key := GroundTheory.LocalField.index_range_normUnits_of_isAbelianGalois
    (K := K) (Ω := AlgebraicClosure K) L
  rw [hrank] at key
  rw [← key]
  congr 1
  let β : L := ⟨α, IntermediateField.mem_adjoin_simple_self K α⟩
  have hβ : β ^ 2 = algebraMap K L d := Subtype.ext (by simpa using hα)
  let φ : QuadraticAlgebra K d 0 →ₐ[K] L :=
    { toFun := fun z => algebraMap K L z.re + algebraMap K L z.im * β
      map_one' := by
        show algebraMap K L (1 : QuadraticAlgebra K d 0).re +
          algebraMap K L (1 : QuadraticAlgebra K d 0).im * β = 1
        rw [show (1 : QuadraticAlgebra K d 0).re = 1 from rfl,
          show (1 : QuadraticAlgebra K d 0).im = 0 from rfl]
        simp
      map_mul' := by
        intro z w
        simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, map_add, map_mul,
          map_zero, zero_mul, add_zero]
        linear_combination (-(algebraMap K L z.im * algebraMap K L w.im)) * hβ
      map_zero' := by simp
      map_add' := by
        intro z w
        simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, map_add]
        ring
      commutes' := by intro r; simp }
  have hφ : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    have hz' : algebraMap K L z.re + algebraMap K L z.im * β = 0 := hz
    have him : z.im = 0 := by
      by_contra h
      apply hd
      have hA : algebraMap K L z.im ≠ 0 := by simpa using h
      have h1 : β = algebraMap K L (-z.re / z.im) := by
        rw [map_div₀, map_neg, eq_div_iff hA]
        linear_combination hz'
      have h2 := hβ
      rw [h1, ← map_pow] at h2
      have h3 := (algebraMap K L).injective h2
      exact ⟨-z.re / z.im, by linear_combination (-1 : K) * h3⟩
    have hre : z.re = 0 := by
      rw [him, map_zero, zero_mul, add_zero] at hz'
      simpa using hz'
    ext <;> simp [hre, him]
  have hφs : Function.Surjective φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := φ.toLinearMap)
      (by rw [QuadraticAlgebra.finrank_eq_two, hrank])).mp hφ
  let e := AlgEquiv.ofBijective φ ⟨hφ, hφs⟩
  have hnorm : ∀ z : QuadraticAlgebra K d 0, Algebra.norm K (φ z) = QuadraticAlgebra.norm z := by
    intro z
    rw [← algNorm, ← Algebra.norm_eq_of_algEquiv e z]
    rfl
  ext u
  simp only [val, GroundTheory.LocalField.normUnits, MonoidHom.mem_range]
  constructor
  · rintro ⟨w, hw⟩
    refine ⟨Units.map (φ : QuadraticAlgebra K d 0 →* L) w, Units.ext ?_⟩
    rw [← hw]
    simp [hnorm]
  · rintro ⟨x, hx⟩
    refine ⟨Units.map (e.symm : L →* QuadraticAlgebra K d 0) x, Units.ext ?_⟩
    rw [← hx]
    have hx' : φ (e.symm x) = x := e.apply_symm_apply x
    simp only [Units.coe_map, MonoidHom.coe_coe]
    rw [← hnorm, hx']
private theorem hs_mul {K : Type} [Field K] [CharZero K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] (d x y : K) (hd : d ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0) :
    hs d (x * y) = hs d x * hs d y := by
  classical
  by_cases hsq : IsSquare d
  · obtain ⟨r, rfl⟩ := hsq
    have hr : r ≠ 0 := by
      rintro rfl
      simp at hd
    have all : ∀ z : K, hs (r * r) z = 1 := by
      intro z
      unfold hs
      rw [if_pos]
      refine ⟨(z + 1) / 2, (z - 1) / (2 * r), ?_⟩
      field_simp
      ring
    rw [all, all, all, one_mul]
  · have hidx := index_val d hsq
    have key : ∀ (z : K) (hz : z ≠ 0),
        hs d z = if Units.mk0 z hz ∈ val d then (1 : ℂ) else -1 := by
      intro z hz
      simp only [hs, mem_val, Units.val_mk0]
    rw [key _ (mul_ne_zero hx hy), key _ hx, key _ hy]
    have hm : Units.mk0 (x * y) (mul_ne_zero hx hy) = Units.mk0 x hx * Units.mk0 y hy :=
      Units.ext rfl
    rw [hm, Subgroup.mul_mem_iff_of_index_two hidx]
    split_ifs <;> simp_all
end UpperTheory.V.Z.Sym.Glob
end

set_option autoImplicit false
open UpperTheory.V.Z.Sym.Loc
namespace UpperTheory.V.Z.Sym.Glob
theorem _root_.solution :
    UpperTheory.V.Z.Sym.Glob.HsMul := by
  intro F _ _ v d x y hd hx hy
  haveI : CharZero (Kv v) := charZero_of_injective_algebraMap (algebraMap F (Kv v)).injective
  exact hs_mul d x y hd hx hy
end UpperTheory.V.Z.Sym.Glob
