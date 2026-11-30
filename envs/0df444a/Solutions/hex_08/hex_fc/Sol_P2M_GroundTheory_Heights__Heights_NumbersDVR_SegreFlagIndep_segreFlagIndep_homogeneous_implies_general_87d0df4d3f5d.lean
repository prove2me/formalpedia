-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagIndep_segreFlagIndep_homogeneous_implies_general_87d0df4d3f5d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T02:27:57.647746+00:00
-- url     : https://prove2.me/submissions/9da17dce-b6f2-45fc-8607-21d6d1531aeb

import Mathlib
import Definitions.hex_44.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_SameGenericSymm
import Definitions.hex_ba.hex_f0.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_SegreFlagIndepHomogeneousImpliesGeneral
import Theorems.hex_54.hex_17.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagIndep_isSymmetric_homogeneousComponent_cb6d720b2b09
import Theorems.hex_cd.hex_1b.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagIndep_polyNumHom_apply_6a9bea33cb14
import Theorems.hex_65.hex_10.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagIndep_length_monoList_11098b990a69
import Theorems.hex_69.hex_e1.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagIndep_monoList_ones_c80a865002cb
import Theorems.hex_47.hex_93.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagIndep_polyNum_mul_monomial_7295fd734daa
import Theorems.hex_e2.hex_e6.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagIndep_polyNum_mul_eq_sum_a93b0937b855
import Theorems.hex_0b.hex_26.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagIndep_prod_X_natAdd_09b1d7ed38b8

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles
universe u
variable (F : Type*) [Field F] (Ω : Type*) [Field Ω] [Algebra F Ω]
variable {K : Type} [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)]
open GroundTheory.Heights₂.Heights.NumbersDVR.SegreFlagIndep
namespace GroundTheory.Heights₂.Heights.NumbersDVR.SegreFlagIndep
theorem _root_.solution (h : IndefiniteRowSideFullHecke.NumbersDVR.Bundles.SegreFlagIndep.Statement.{u} F Ω ι) :
    SegreFlagIndep₂.Statement.{u} F Ω ι := by
  intro x e hV N E _ _ B fl₁ fl₂ I₀ hI G hG r Y R
  have hsplit : ∀ d : Fin N → K → ℤ,
      polyNum I₀ (mcIdeal F x) e (Fin.append d Y) (rename (Fin.castAdd r) G * rename (Fin.natAdd N) R) =
        ∑ c ∈ Finset.range (G.totalDegree + 1), polyNum I₀ (mcIdeal F x) e (Fin.append d Y)
          (rename (Fin.castAdd r) (homogeneousComponent c G) * rename (Fin.natAdd N) R) := by
    intro d
    conv_lhs => rw [← sum_homogeneousComponent G]
    rw [map_sum, Finset.sum_mul, ← polyNumHom_apply, map_sum]
    rfl
  rw [hsplit, hsplit]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [polyNum_mul_eq_sum, polyNum_mul_eq_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  congr 1
  set Gc := homogeneousComponent c G
  have hGc : Gc.IsHomogeneous c := homogeneousComponent_isHomogeneous c G
  set L := monoList Y ν

  have hmono : ∀ d : Fin N → K → ℤ,
      polyNum I₀ (mcIdeal F x) e (Fin.append d Y)
          (rename (Fin.castAdd r) Gc * rename (Fin.natAdd N) (monomial ν 1)) =
        polyNum I₀ (mcIdeal F x) e (Fin.append d L.get)
          (rename (Fin.castAdd L.length) Gc * ∏ j : Fin L.length, X (Fin.natAdd N j)) := by
    intro d
    rw [prod_X_natAdd, polyNum_mul_monomial, polyNum_mul_monomial, monoList_ones, List.ofFn_get]
  rw [hmono, hmono]
  by_cases hce : c + L.length = e
  · exact h x e hV N E B fl₁ fl₂ I₀ hI Gc (isSymmetric_homogeneousComponent hG c) c L.length L.get
      hGc hce
  · have hzero : ∀ d : Fin N → K → ℤ, polyNum I₀ (mcIdeal F x) e (Fin.append d L.get)
        (rename (Fin.castAdd L.length) Gc * ∏ j : Fin L.length, X (Fin.natAdd N j)) = 0 := by
      intro d
      rw [prod_X_natAdd, polyNum_mul_monomial, monoList_ones, List.ofFn_get]
      refine Finset.sum_eq_zero fun α hα => ?_
      have hdeg : α.degree = c := by
        have := hGc (mem_support_iff.mp hα)
        rwa [Finsupp.degree_eq_weight_one]
      rw [listNum, dif_neg, mul_zero]
      rw [List.length_append, length_monoList, hdeg]
      exact hce
    rw [hzero, hzero]
end GroundTheory.Heights₂.Heights.NumbersDVR.SegreFlagIndep
