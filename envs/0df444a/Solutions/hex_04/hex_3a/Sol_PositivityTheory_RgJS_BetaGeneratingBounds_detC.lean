-- Prove2me | solution 1 for PositivityTheory.RgJS.BetaGeneratingBounds.detC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-30T15:49:07.976641+00:00
-- url     : https://prove2.me/submissions/1163b835-10e2-4ba9-811a-08ddbeac180e

import Definitions.hex_cf.hex_9b.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_CauchyIdentity_SchurJT
import Definitions.hex_89.hex_fb.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_CauchyIdentity_StaircaseDeterminants_AlternatingJacobiTrudiOfRelation
import Definitions.hex_6d.hex_f2.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_CauchyIdentity_ProductCoefficients_ElementaryRelationOfGenerating
import Definitions.hex_3a.hex_bb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_AdjointInverseTranslate_CauchyBinet
import Definitions.hex_89.hex_6a.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_CauchyIdentity_BetaGenerators_BetaGeneratingOfSumBound
import Theorems.hex_4b.hex_35.Thm_P2M_PositivityTheory_RgJS_BetaGeneratingBounds_hZ_neg__45e7f232d9a5
import Theorems.hex_5d.hex_7b.Thm_PositivityTheory_RgJS_BetaGeneratingBounds_stair_int
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_c8.hex_50.Thm_GroundTheory_Automorphic_coinvariantsTranslate_mk
import Theorems.hex_25.hex_d4.Thm_GroundTheory_Automorphic_frobenius_apply
import Theorems.hex_50.hex_e5.Thm_GroundTheory_Automorphic_frobenius_symm_apply
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_2d.hex_f7.Thm_GroundTheory_LocalField_modulus_eq_zero
import Theorems.hex_d6.hex_85.Thm_GroundTheory_LocalField_modulus_one
import Theorems.hex_b5.hex_fe.Thm_GroundTheory_LocalField_modulus_zero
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
attribute [local simp] GroundTheory.Automorphic.Cartan.dominantEquivDoubleCoset_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.Measures.adUnipotentHom_apply
attribute [local simp] GroundTheory.Automorphic.coinvariantsTranslate_mk
attribute [local simp] GroundTheory.Automorphic.frobenius_apply
attribute [local simp] GroundTheory.Automorphic.frobenius_symm_apply
attribute [local simp] GroundTheory.LocalField.coe_homeomorphOfIsAlgebraic
attribute [local simp] GroundTheory.LocalField.modulus_eq_zero
attribute [local simp] GroundTheory.LocalField.modulus_one
attribute [local simp] GroundTheory.LocalField.modulus_zero
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply



set_option autoImplicit false
noncomputable section
open Finset Matrix Filter Topology GroundTheory.Automorphic GroundTheory.Automorphic.Spherical
open PositivityTheory PositivityTheory.RgJS
open PositivityTheory.RgJS.BetaGeneratingBounds
variable {m k : ℕ}
namespace PositivityTheory.RgJS.BetaGeneratingBounds
theorem _root_.solution (α : Fin m → ℂ) (X : ℂ) (l : Fin k → ℕ) :
    (Matrix.of fun t c : Fin k => cE α X k (l t + stair k t) c).det = X ^ (∑ j, l j) * jt α l := by
  rw [← det_transpose, jt, det_apply, det_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [mul_comm (X ^ _), smul_mul_assoc]
  congr 1
  simp only [transpose_apply, of_apply, cE]
  by_cases h : ∀ i, 0 ≤ (l i : ℤ) - i + σ i
  · have he : ∀ i : Fin k, (l i + stair k i - stair k (σ i)) = ((l i : ℤ) - i + σ i).toNat := by
      intro i
      have h1 := stair_int i
      have h2 := stair_int (σ i)
      have hi := h i
      omega
    have hz : ∀ i : Fin k, ((l i + stair k i : ℕ) : ℤ) - (stair k (σ i) : ℕ) = (l i : ℤ) - i + σ i := by
      intro i
      have h1 := stair_int i
      have h2 := stair_int (σ i)
      push_cast
      omega
    simp only [hz, he, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    have hs : ∑ i : Fin k, ((l i : ℤ) - i + σ i).toNat = ∑ i, l i := by
      have h3 : ∀ i : Fin k, (((l i : ℤ) - i + σ i).toNat : ℤ) = (l i : ℤ) - i + σ i := fun i => Int.toNat_of_nonneg (h i)
      have h4 : ((∑ i : Fin k, ((l i : ℤ) - i + σ i).toNat : ℕ) : ℤ) = ∑ i : Fin k, (l i : ℤ) := by
        push_cast
        simp only [h3, Finset.sum_add_distrib, Finset.sum_sub_distrib]
        have h5 : ∑ i : Fin k, ((σ i : ℕ) : ℤ) = ∑ i : Fin k, ((i : ℕ) : ℤ) :=
          Equiv.sum_comp σ (fun i : Fin k => ((i : ℕ) : ℤ))
        rw [h5]; ring
      exact_mod_cast h4
    rw [hs]
  · push Not at h
    obtain ⟨i, hi⟩ := h
    have hz : ((l i + stair k i : ℕ) : ℤ) - (stair k (σ i) : ℕ) = (l i : ℤ) - i + σ i := by
      have h1 := stair_int i
      have h2 := stair_int (σ i)
      push_cast
      omega
    have h0 : ∏ x : Fin k, hZ ((l x : ℤ) - x + σ x) α = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (hZ_neg' α hi)
    have h0' : ∏ x : Fin k, hZ (((l x + stair k x : ℕ) : ℤ) - (stair k (σ x) : ℕ)) α * X ^ (l x + stair k x - stair k (σ x)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hz, hZ_neg' α hi, zero_mul])
    rw [h0', h0, zero_mul]
end PositivityTheory.RgJS.BetaGeneratingBounds
