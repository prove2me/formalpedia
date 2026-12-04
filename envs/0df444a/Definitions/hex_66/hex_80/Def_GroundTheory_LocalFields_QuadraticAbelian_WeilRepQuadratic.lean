-- Prove2me | Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
-- name    : GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-03T20:52:04.38916+00:00
-- url     : https://prove2.me/theorems/668026aa-4078-53e7-925b-26d8208b958f
-- title:
--   Weil Rep Quadratic
-- statement:
--   Definitions and structural lemmas for Weil Rep Quadratic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/QuadraticAbelian/WeilRepQuadratic.lean

import Mathlib
import Definitions.hex_04.hex_6c.Def_GroundTheory_LocalFields_LocalFourier
import Definitions.hex_8a.hex_39.Def_GroundTheory_LocalFields_LocalFourierTrace
import Definitions.hex_0c.hex_c9.Def_GroundTheory_LocalFields_ExistsUnitFiltrationUnitsLeRangeNormUnits
import Definitions.hex_a7.hex_cb.Def_GroundTheory_LocalFields_MaximalUnramified
import Definitions.hex_0d.hex_85.Def_GroundTheory_LocalFields_NormCorrespondence
import Theorems.hex_10.hex_a7.Thm_GroundTheory_Global_cycSub_apply
import Theorems.hex_2b.hex_db.Thm_GroundTheory_Global_normHom_apply
import Theorems.hex_49.hex_7e.Thm_GroundTheory_Global_piRep_apply
import Theorems.hex_fa.hex_dc.Thm_GroundTheory_GroupCoh_restrictEnd_apply
import Theorems.hex_8c.hex_8a.Thm_GroundTheory_LocalField_Abstract_coe_conjHom
import Theorems.hex_e1.hex_3d.Thm_GroundTheory_LocalField_Abstract_cosetConj_mk
import Theorems.hex_52.hex_33.Thm_GroundTheory_LocalField_Abstract_limitConj_mk
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_fc.hex_08.Thm_GroundTheory_LocalField_FormalGroup_Iso_ofIsUnit_hom
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_83.hex_b3.Thm_GroundTheory_LocalField_StableFiltration_coe_smul_F
import Theorems.hex_25.hex_45.Thm_GroundTheory_LocalField_abelianRestrict_mk
import Theorems.hex_e4.hex_ff.Thm_GroundTheory_LocalField_algebraMap_norm_eq_prod
import Theorems.hex_b2.hex_95.Thm_GroundTheory_LocalField_coe_conjUnits
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_cd.hex_13.Thm_GroundTheory_LocalField_coe_normUnits
import Theorems.hex_09.hex_a4.Thm_GroundTheory_LocalField_coe_smul_integerUnits
import Theorems.hex_ae.hex_76.Thm_GroundTheory_LocalField_finiteIndex_range_normUnits
import Theorems.hex_21.hex_09.Thm_GroundTheory_LocalField_galoisEquivResidue_apply
import Theorems.hex_a1.hex_8d.Thm_GroundTheory_LocalField_index_range_normUnits_of_isAbelianGalois
import Theorems.hex_d9.hex_5d.Thm_GroundTheory_LocalField_integerToCompleted_apply
import Theorems.hex_2f.hex_0e.Thm_GroundTheory_LocalField_localClassFieldData_deg
import Theorems.hex_45.hex_73.Thm_GroundTheory_LocalField_localClassFieldData_val
import Theorems.hex_04.hex_b8.Thm_GroundTheory_LocalField_localClassFieldTheory_deg
import Theorems.hex_83.hex_4a.Thm_GroundTheory_LocalField_localClassFieldTheory_val
import Theorems.hex_fe.hex_f8.Thm_GroundTheory_LocalField_maximalUnramifiedExtensionGaloisEquiv_apply
import Theorems.hex_2d.hex_f7.Thm_GroundTheory_LocalField_modulus_eq_zero
import Theorems.hex_d6.hex_85.Thm_GroundTheory_LocalField_modulus_one
import Theorems.hex_b5.hex_fe.Thm_GroundTheory_LocalField_modulus_zero
import Theorems.hex_d5.hex_b2.Thm_GroundTheory_LocalField_ord_norm
import Theorems.hex_70.hex_f9.Thm_GroundTheory_LocalField_ord_zero
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_2d.hex_b8.Thm_GroundTheory_LocalField_residueDegree_pos
import Theorems.hex_86.hex_6a.Thm_GroundTheory_LocalField_rootEval_C
import Theorems.hex_82.hex_ae.Thm_GroundTheory_LocalField_rootEval_X
import Theorems.hex_59.hex_4d.Thm_GroundTheory_LocalField_selfDual_apply
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.Global.cycSub_apply
attribute [local simp] GroundTheory.Global.normHom_apply
attribute [local simp] GroundTheory.Global.piRep_apply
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
attribute [local simp] GroundTheory.LocalField.modulus_eq_zero
attribute [local simp] GroundTheory.LocalField.modulus_one
attribute [local simp] GroundTheory.LocalField.modulus_zero
attribute [local simp] GroundTheory.LocalField.ord_zero
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.rootEval_C
attribute [local simp] GroundTheory.LocalField.rootEval_X
attribute [local simp] GroundTheory.LocalField.selfDual_apply
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply


set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
namespace GroundTheory.LocalField.FiltrationCocycleLiftCriterion
namespace WeilRep
open ValuativeRel MeasureTheory Measure Topology Filter Polynomial
open scoped NNReal ENNReal
section Algebraic
variable (K E : Type*) [Field K] [Field E] [Algebra K E] [FiniteDimensional K E]
  [Algebra.IsSeparable K E] [hE : Fact (Module.finrank K E = 2)]
theorem normal_of_finrank_eq_two : Normal K E := by
  refine normal_iff.2 fun x => ⟨Algebra.IsIntegral.isIntegral x, ?_⟩
  have hint : IsIntegral K x := Algebra.IsIntegral.isIntegral x
  set p := (minpoly K x).map (algebraMap K E) with hp
  have hmonic : p.Monic := (minpoly.monic hint).map _
  have hroot : p.IsRoot x := by simp [p]
  have hdeg : p.natDegree ≤ 2 := by
    rw [hp, Polynomial.natDegree_map]
    have := minpoly.natDegree_le (A := K) x
    rwa [hE.out] at this
  have hq := Polynomial.mul_divByMonic_eq_iff_isRoot.2 hroot
  have hq0 : p /ₘ (X - C x) ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hq; exact hmonic.ne_zero hq.symm
  rw [← hq]
  refine (Splits.X_sub_C x).mul ?_
  let : Invertible (p /ₘ (X - C x)).leadingCoeff :=
    invertibleOfNonzero (leadingCoeff_ne_zero.2 hq0)
  refine Splits.of_natDegree_le_one_of_invertible ?_ this
  rw [Polynomial.natDegree_divByMonic _ (monic_X_sub_C x), natDegree_X_sub_C]
  omega
instance isGalois_of_finrank_eq_two : IsGalois K E :=
  haveI := normal_of_finrank_eq_two K E
  ⟨⟩
theorem card_gal_eq_two : Nat.card (E ≃ₐ[K] E) = 2 := by
  rw [IsGalois.card_aut_eq_finrank, hE.out]
theorem exists_ne_one_gal : ∃ σ : E ≃ₐ[K] E, σ ≠ 1 := by
  obtain ⟨y, hy, -⟩ := (Nat.card_eq_two_iff' (1 : E ≃ₐ[K] E)).1 (card_gal_eq_two K E)
  exact ⟨y, hy⟩
def conj : E ≃ₐ[K] E := (exists_ne_one_gal K E).choose
theorem conj_ne_one : conj K E ≠ 1 := (exists_ne_one_gal K E).choose_spec
variable {K E}
theorem eq_one_or_eq_conj (τ : E ≃ₐ[K] E) : τ = 1 ∨ τ = conj K E := by
  obtain ⟨y, -, hy⟩ := (Nat.card_eq_two_iff' (1 : E ≃ₐ[K] E)).1 (card_gal_eq_two K E)
  by_cases h : τ = 1
  · exact Or.inl h
  · exact Or.inr ((hy τ h).trans (hy _ (conj_ne_one K E)).symm)
theorem conj_mul_conj : conj K E * conj K E = 1 := by
  rcases eq_one_or_eq_conj (conj K E * conj K E) with h | h
  · exact h
  · exfalso
    apply conj_ne_one K E
    have := congrArg (fun τ => (conj K E)⁻¹ * τ) h
    simpa using this
@[simp]
theorem conj_conj (x : E) : conj K E (conj K E x) = x := by
  have := congrArg (fun τ : E ≃ₐ[K] E => τ x) (conj_mul_conj (K := K) (E := E))
  simpa using this
theorem conj_injective : Function.Injective (conj K E) := (conj K E).injective
@[simp]
theorem conj_algebraMap (a : K) : conj K E (algebraMap K E a) = algebraMap K E a :=
  (conj K E).commutes a
theorem prod_gal (f : (E ≃ₐ[K] E) → E) : ∏ τ : E ≃ₐ[K] E, f τ = f 1 * f (conj K E) := by
  classical
  refine Fintype.prod_eq_mul 1 (conj K E) (conj_ne_one K E).symm fun τ hτ => ?_
  rcases eq_one_or_eq_conj τ with h | h
  · exact absurd h hτ.1
  · exact absurd h hτ.2
theorem sum_gal (f : (E ≃ₐ[K] E) → E) : ∑ τ : E ≃ₐ[K] E, f τ = f 1 + f (conj K E) := by
  classical
  refine Fintype.sum_eq_add 1 (conj K E) (conj_ne_one K E).symm fun τ hτ => ?_
  rcases eq_one_or_eq_conj τ with h | h
  · exact absurd h hτ.1
  · exact absurd h hτ.2
theorem algebraMap_norm_eq_mul_conj (x : E) :
    algebraMap K E (Algebra.norm K x) = x * conj K E x := by
  rw [algebraMap_norm_eq_prod, prod_gal]
  rfl
theorem algebraMap_trace_eq_add_conj (x : E) :
    algebraMap K E (Algebra.trace K E x) = x + conj K E x := by
  rw [trace_eq_sum_automorphisms, sum_gal]
  rfl
@[simp]
theorem norm_conj (x : E) : Algebra.norm K (conj K E x) = Algebra.norm K x := by
  apply (algebraMap K E).injective
  rw [algebraMap_norm_eq_mul_conj, algebraMap_norm_eq_mul_conj, conj_conj, mul_comm]
@[simp]
theorem trace_conj (x : E) : Algebra.trace K E (conj K E x) = Algebra.trace K E x := by
  apply (algebraMap K E).injective
  rw [algebraMap_trace_eq_add_conj, algebraMap_trace_eq_add_conj, conj_conj, add_comm]
end Algebraic
section Local
variable {K E : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra K E] [ValuativeExtension K E] [FiniteDimensional K E] [Algebra.IsSeparable K E]
  [hE : Fact (Module.finrank K E = 2)]
theorem ord_conj (x : E) : ord (conj K E x) = ord x := by
  have h1 := ord_norm (K := K) (conj K E x)
  have h2 := ord_norm (K := K) x
  rw [norm_conj] at h1
  have hf : (residueDegree K E : ℤ) ≠ 0 := by exact_mod_cast (residueDegree_pos K E).ne'
  exact mul_left_cancel₀ hf (h1.symm.trans h2)
theorem conj_mem_valBall_iff {n : ℤ} {x : E} : conj K E x ∈ valBall E n ↔ x ∈ valBall E n := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp only [map_zero]
  have hx' : conj K E x ≠ 0 := by simpa using hx
  rw [mem_valBall_iff_le_ord hx, mem_valBall_iff_le_ord hx', ord_conj]
theorem continuous_conj : Continuous (conj K E) := by
  have ht : Tendsto (conj K E) (𝓝 0) (𝓝 0) :=
    ((hasBasis_nhds_zero_valBall (K := E)).tendsto_iff (hasBasis_nhds_zero_valBall (K := E))).2
      fun n _ => ⟨n, trivial, fun x hx => conj_mem_valBall_iff.2 hx⟩
  refine continuous_of_continuousAt_zero (conj K E).toAlgHom.toRingHom ?_
  rw [ContinuousAt, map_zero]
  exact ht
variable (K E) in

def conjContinuousAddEquiv : E ≃ₜ+ E where
  toAddEquiv := (conj K E).toAddEquiv
  continuous_toFun := continuous_conj
  continuous_invFun := by
    have : (conj K E).symm = conj K E := by
      ext x
      apply conj_injective (K := K)
      simp
    show Continuous (conj K E).symm
    rw [this]
    exact continuous_conj
instance isMulCommutative_gal : IsMulCommutative (E ≃ₐ[K] E) :=
  ⟨⟨fun a b => by
    rcases eq_one_or_eq_conj a with rfl | rfl <;> rcases eq_one_or_eq_conj b with rfl | rfl <;>
      simp⟩⟩
instance isAbelianGalois_of_finrank_eq_two : IsAbelianGalois K E := ⟨⟩
variable (K E) in

theorem index_range_normUnits_eq_two : (normUnits K E).range.index = 2 := by
  let φ : E →ₐ[K] SeparableClosure K := IsSepClosed.lift
  let L : IntermediateField K (SeparableClosure K) := φ.fieldRange
  let e : E ≃ₐ[K] L := AlgHom.equivFieldRange φ
  have : FiniteDimensional K L := e.toLinearEquiv.finiteDimensional
  have : IsAbelianGalois K L := IsAbelianGalois.of_algHom e.symm.toAlgHom
  have h := index_range_normUnits_of_isAbelianGalois (K := K) (Ω := SeparableClosure K) L
  rw [← e.toLinearEquiv.finrank_eq, hE.out] at h
  have hrange : (normUnits K E).range = (normUnits K L).range := by
    ext y
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨Units.map e.toAlgHom.toRingHom.toMonoidHom x, ?_⟩
      ext
      simp [Algebra.norm_eq_of_algEquiv]
    · rintro ⟨x, rfl⟩
      refine ⟨Units.map e.symm.toAlgHom.toRingHom.toMonoidHom x, ?_⟩
      ext
      simp [Algebra.norm_eq_of_algEquiv]
  rw [hrange, h]
instance finiteIndex_range_normUnits : (normUnits K E).range.FiniteIndex :=
  ⟨by rw [index_range_normUnits_eq_two K E]; norm_num⟩
variable (K E) in

def quadChar : Kˣ →* ℂˣ where
  toFun t := by classical exact if t ∈ (normUnits K E).range then 1 else -1
  map_one' := by simp [one_mem]
  map_mul' a b := by
    classical
    have h := Subgroup.mul_mem_iff_of_index_two (index_range_normUnits_eq_two K E) (a := a) (b := b)
    by_cases ha : a ∈ (normUnits K E).range <;> by_cases hb : b ∈ (normUnits K E).range <;>
      simp [ha, hb, h]
end Local
end WeilRep
end GroundTheory.LocalField.FiltrationCocycleLiftCriterion


