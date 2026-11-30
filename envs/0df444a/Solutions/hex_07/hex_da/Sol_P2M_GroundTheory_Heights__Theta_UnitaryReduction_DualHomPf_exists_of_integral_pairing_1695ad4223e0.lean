-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Theta_UnitaryReduction_DualHomPf_exists_of_integral_pairing_1695ad4223e0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T03:59:19.542811+00:00
-- url     : https://prove2.me/submissions/8b28d65f-7c1c-4f78-9a91-46a6ecd02d23

import Mathlib
import Definitions.hex_ff.hex_54.Def_GroundTheory_HeightsAndTheta_Theta_UnitaryReduction_UnipotentRadicalPlaces
import Definitions.hex_e7.hex_e1.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_MirabolicInduction_LinearFormEqZeroOfIntegers
import Theorems.hex_e8.hex_d4.Thm_P2M_GroundTheory_Heights__Theta_UnitaryReduction_DualHomPf_sum_re_embedding_cacaade79f36
import Theorems.hex_d1.hex_39.Thm_P2M_GroundTheory_Heights__Theta_UnitaryReduction_DualHomPf_linearForm_eq_zero_of_integers_3b55e49a38f2
import Theorems.hex_32.hex_5f.Thm_P2M_GroundTheory_Heights__Theta_UnitaryReduction_DualHomPf_mem_two_invDiff_iff_7e97d9b4234b
import Theorems.hex_3a.hex_d8.Thm_GroundTheory_Automorphic_HermitianForm_equivOfIsometry_apply
import Theorems.hex_52.hex_ac.Thm_GroundTheory_Automorphic_HermitianForm_restrict_apply
import Theorems.hex_bc.hex_05.Thm_GroundTheory_Automorphic_conj_conj
import Theorems.hex_a0.hex_42.Thm_GroundTheory_Automorphic_finiteAdeleUnitaryEquiv_apply
import Theorems.hex_76.hex_44.Thm_GroundTheory_Automorphic_matrixCoords_zero
import Theorems.hex_78.hex_8f.Thm_GroundTheory_Automorphic_unitaryPiEquiv_apply
import Theorems.hex_00.hex_9b.Thm_GroundTheory_Global_IdeleGroup_coe_finiteEmbedding
import Theorems.hex_16.hex_4a.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj
import Theorems.hex_04.hex_92.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj_diagonal
import Theorems.hex_4e.hex_63.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteEmbedding
import Theorems.hex_f3.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj
import Theorems.hex_cb.hex_99.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj_diagonal
import Theorems.hex_a4.hex_30.Thm_GroundTheory_Global_IdeleGroup_finiteAdeleSingle_apply_self
import Theorems.hex_01.hex_52.Thm_GroundTheory_Global_IdeleGroup_finiteProj_finiteEmbedding
import Theorems.hex_75.hex_53.Thm_GroundTheory_Global_IdeleGroup_finiteUnitsEquiv_apply
import Theorems.hex_c6.hex_e8.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_infiniteEmbedding
import Theorems.hex_df.hex_db.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_fst
import Theorems.hex_13.hex_87.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_snd
import Theorems.hex_58.hex_1c.Thm_GroundTheory_Global_RestrictedProduct_continuousUnitsEquiv_apply
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
import Theorems.hex_cd.hex_13.Thm_GroundTheory_LocalField_coe_normUnits
import Theorems.hex_70.hex_f9.Thm_GroundTheory_LocalField_ord_zero
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.HermitianForm.equivOfIsometry_apply
attribute [local simp] GroundTheory.Automorphic.HermitianForm.restrict_apply
attribute [local simp] GroundTheory.Automorphic.conj_conj
attribute [local simp] GroundTheory.Automorphic.finiteAdeleUnitaryEquiv_apply
attribute [local simp] GroundTheory.Automorphic.matrixCoords_zero
attribute [local simp] GroundTheory.Automorphic.unitaryPiEquiv_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteAdeleSingle_apply_self
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_snd
attribute [local simp] GroundTheory.Global.RestrictedProduct.continuousUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk
attribute [local simp] GroundTheory.LocalField.coe_normUnits
attribute [local simp] GroundTheory.LocalField.ord_zero
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Theta
open GroundTheory.Heights₂.Theta.UnitaryReduction
open GroundTheory.Heights₂.Theta.UnitaryReduction.DualHomPf
open NumberField Module FunctionalEquationAlt FunctionalEquationAlt.MetSpace NumberField.InfinitePlace
open scoped InnerProductSpace nonZeroDivisors ComplexConjugate
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
namespace GroundTheory.Heights₂.Theta.UnitaryReduction.DualHomPf
theorem _root_.solution (z : InfinitePlace E → ℂ)
    (hz : ∀ c : 𝓞 E, ∃ n : ℤ, ∑ τ : InfinitePlace E, (τ.embedding (c : E) * z τ).re = n) :
    ∃ t : E, (∀ τ, z τ = τ.embedding t) ∧
      t ∈ FractionalIdeal.spanSingleton (𝓞 E)⁰ (2 : E) * invDiff E := by
  classical
  let b := integralBasis E
  choose n hn using fun i => hz (RingOfIntegers.basis E i)
  have hB := traceForm_nondegenerate ℚ E
  let db := (Algebra.traceForm ℚ E).dualBasis hB b
  let t : E := ∑ i, ((2 * n i : ℤ) : ℚ) • db i
  let L1 : E →ₗ[ℚ] ℝ :=
    { toFun := fun e => ((Algebra.trace ℚ E (e * t) : ℚ) : ℝ) / 2
      map_add' := fun x y => by rw [add_mul, map_add, Rat.cast_add, add_div]
      map_smul' := fun q x => by
        rw [smul_mul_assoc, LinearMap.map_smul, smul_eq_mul, Rat.cast_mul, RingHom.id_apply,
          Rat.smul_def]
        ring }
  let L2 : E →ₗ[ℚ] ℝ :=
    { toFun := fun e => ∑ τ : InfinitePlace E, (τ.embedding e * z τ).re
      map_add' := fun x y => by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun τ _ => by rw [map_add, add_mul, Complex.add_re]
      map_smul' := fun q x => by
        simp only [RingHom.id_apply, Rat.smul_def, Finset.mul_sum]
        refine Finset.sum_congr rfl fun τ _ => ?_
        rw [map_mul, map_ratCast, mul_assoc,
          show ((q : ℂ)) = ((q : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul] }
  have hbt : ∀ j, Algebra.trace ℚ E (b j * t) = 2 * n j := by
    intro j
    simp only [t, Finset.mul_sum, mul_smul_comm, map_sum, LinearMap.map_smul, smul_eq_mul]
    have : ∀ i, Algebra.trace ℚ E (b j * db i) = if j = i then 1 else 0 := by
      intro i
      rw [mul_comm, ← Algebra.traceForm_apply]
      exact LinearMap.BilinForm.apply_dualBasis_left hB b i j
    simp only [this, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
    push_cast; ring
  have hL : L1 = L2 := by
    refine b.ext fun j => ?_
    change ((Algebra.trace ℚ E (b j * t) : ℚ) : ℝ) / 2 = ∑ τ : InfinitePlace E, (τ.embedding (b j) * z τ).re
    rw [hbt j, integralBasis_apply]
    have := hn j
    simp only [RingOfIntegers.coe_eq_algebraMap] at this ⊢
    rw [this]; push_cast; ring
  have hL' : ∀ e : E, ((Algebra.trace ℚ E (e * t) : ℚ) : ℝ) / 2 =
      ∑ τ : InfinitePlace E, (τ.embedding e * z τ).re := fun e => LinearMap.congr_fun hL e
  let d : InfinitePlace E → ℂ := fun τ => z τ - τ.embedding t
  let Λ : (InfinitePlace E → ℂ) →ₗ[ℝ] ℝ :=
    { toFun := fun w => ∑ τ : InfinitePlace E, (w τ * d τ).re
      map_add' := fun x y => by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun τ _ => by rw [Pi.add_apply, add_mul, Complex.add_re]
      map_smul' := fun r x => by
        rw [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun τ _ => by
          rw [Pi.smul_apply, Complex.real_smul, mul_assoc, Complex.re_ofReal_mul] }
  have hΛ : ∀ c : 𝓞 E, Λ (fun τ => τ.embedding (c : E)) = 0 := by
    intro c
    change ∑ τ : InfinitePlace E, (τ.embedding (c : E) * d τ).re = 0
    have e1 : ∀ τ : InfinitePlace E, (τ.embedding (c : E) * d τ).re =
        (τ.embedding (c : E) * z τ).re - (τ.embedding ((c : E) * t)).re := by
      intro τ; simp only [d, mul_sub, Complex.sub_re, map_mul]
    rw [Finset.sum_congr rfl fun τ _ => e1 τ, Finset.sum_sub_distrib, ← hL', sum_re_embedding]
    ring
  have hd : ∀ τ, d τ = 0 := by
    have h0 := linearForm_eq_zero_of_integers Λ hΛ (fun τ => conj (d τ))
    change ∑ τ : InfinitePlace E, (conj (d τ) * d τ).re = 0 at h0
    have hnn : ∀ τ ∈ Finset.univ, 0 ≤ (conj (d τ) * d τ).re := fun τ _ => by
      rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]; exact Complex.normSq_nonneg _
    intro τ
    have := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp h0 τ (Finset.mem_univ τ)
    rw [← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re] at this
    exact Complex.normSq_eq_zero.mp this
  refine ⟨t, fun τ => sub_eq_zero.mp (hd τ), (mem_two_invDiff_iff t).mpr fun c => ?_⟩
  obtain ⟨m, hm⟩ := hz c
  refine ⟨m, ?_⟩
  have := hL' (c : E)
  rw [hm] at this
  exact_mod_cast (by linarith : ((Algebra.trace ℚ E ((c : E) * t) : ℚ) : ℝ) = 2 * m)
end GroundTheory.Heights₂.Theta.UnitaryReduction.DualHomPf
