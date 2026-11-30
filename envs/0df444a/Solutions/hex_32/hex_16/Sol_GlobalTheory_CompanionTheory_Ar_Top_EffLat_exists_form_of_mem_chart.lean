-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Top.EffLat.exists_form_of_mem_chart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T09:53:25.334514+00:00
-- url     : https://prove2.me/submissions/19dd8a97-f771-4ed5-8da6-616af05a7968

import Mathlib
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_2f.hex_6d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_ExistsUniqueStatement
import Definitions.hex_97.hex_c3.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_HeckeSectionsIsotropicCommutatorPairingPower
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_7d.hex_0b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_KleimanNefness_KleimanSt
import Definitions.hex_ed.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedF
import Definitions.hex_48.hex_7b.Def_Development_WeilBound_CoreStatements_FlagImmersions_PointsIntegralSectionSnoc
import Definitions.hex_29.hex_88.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GfForms
import Definitions.hex_c3.hex_c5.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PDivCycleMul
import Definitions.hex_c9.hex_24.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_ArithIntersectionSectionRecursion
import Theorems.hex_e4.hex_07.Thm_GlobalTheory_CompanionTheory_Ar_Top_EffLat_prod_pow_add
import Theorems.hex_aa.hex_85.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_length_localizedQuot_ne_top_a831a4f25617
import Theorems.hex_b5.hex_5d.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_length_localizedQuot_sup_span_mul_9bb1c97ab66a
import Theorems.hex_ff.hex_78.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_localizedQuot_subsingleton_of_not_le_5e934b8b52e3
import Theorems.hex_42.hex_18.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_mem_minimalPrimes_sup_span_mul_4461e376663a
import Theorems.hex_a5.hex_7a.Thm_PositivityTheory_HtPt_Gf_aeval_mon
import Theorems.hex_80.hex_f0.Thm_PositivityTheory_HtPt_Gf_hom_add
import Theorems.hex_4b.hex_1b.Thm_PositivityTheory_HtPt_Gf_hom_mon
import Theorems.hex_e5.hex_d0.Thm_PositivityTheory_HtPt_Gf_hom_mul
import Theorems.hex_c7.hex_3d.Thm_PositivityTheory_HtPt_Gf_hom_of_eq
import Theorems.hex_18.hex_8a.Thm_PositivityTheory_HtPt_Gf_hom_sub
import Theorems.hex_f8.hex_76.Thm_PositivityTheory_HtPt_Gf_mem_mCoordIdeal
import Theorems.hex_04.hex_a8.Thm_PositivityTheory_HtPt_Gf_mon_not_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology GlobalTheory.CompanionTheory.Ar.Top
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Top.EffLat
open PositivityTheory.HtPt.Gf (hom_mul hom_add hom_mon hom_of_eq hom_sub aeval_mon mon_not_mem mem_mCoordIdeal mon)
open GroundTheory.Heights₂.Heights.NumbersDVR (length_localizedQuot_ne_top mem_minimalPrimes_sup_span_mul
  length_localizedQuot_sup_span_mul localizedQuot_subsingleton_of_not_le)
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
namespace GlobalTheory.CompanionTheory.Ar.Top.EffLat
theorem _root_.solution {y : (Σ k, ι k) → Ω} {c : ∀ k, ι k} (hc : ∀ k, y ⟨k, c k⟩ ≠ 0)
    {t : Ω} (ht : t ∈ chartRingZ y c) :
    ∃ (N : K → ℕ) (r : MRing ι), IsMultiHomog r N ∧ aeval y r = t * ∏ k, y ⟨k, c k⟩ ^ N k := by
  classical
  unfold chartRingZ at ht
  induction ht using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨p, rfl⟩ := hx
    refine ⟨Pi.single p.1 1, X p, ?_, ?_⟩
    · intro m hm k
      rw [support_X] at hm
      rw [Finset.mem_singleton.mp hm]
      obtain ⟨k0, i0⟩ := p
      by_cases hk : k = k0
      · subst hk
        simp [Finsupp.single_apply]
      · have : ∀ i, (Finsupp.single (⟨k0, i0⟩ : Σ k, ι k) 1 : (Σ k, ι k) →₀ ℕ) ⟨k, i⟩ = 0 := by
          intro i
          rw [Finsupp.single_apply, if_neg]
          intro h
          exact hk (congrArg Sigma.fst h).symm
        simp [this, Pi.single_eq_of_ne hk]
    · have hprod : ∏ k, y ⟨k, c k⟩ ^ (Pi.single p.1 1 : K → ℕ) k = y ⟨p.1, c p.1⟩ := by
        rw [Finset.prod_eq_single p.1 (fun b _ hb => by simp [Pi.single_eq_of_ne hb]) (by simp)]
        simp
      rw [hprod, aeval_X, div_mul_cancel₀ _ (hc _)]
  | algebraMap n =>
    refine ⟨0, C n, ?_, by simp⟩
    intro m hm k
    rw [C_apply] at hm
    rw [Finset.mem_singleton.mp (support_monomial_subset hm)]
    simp
  | add a b _ _ h1 h2 =>
    obtain ⟨N1, r1, hr1, e1⟩ := h1
    obtain ⟨N2, r2, hr2, e2⟩ := h2
    refine ⟨N1 + N2, r1 * mon c N2 + r2 * mon c N1, hom_add (hom_mul hr1 (hom_mon c N2))
      (hom_of_eq (hom_mul hr2 (hom_mon c N1)) fun k => by simp [add_comm]), ?_⟩
    rw [map_add, map_mul, map_mul, aeval_mon, aeval_mon, e1, e2, prod_pow_add]
    ring
  | mul a b _ _ h1 h2 =>
    obtain ⟨N1, r1, hr1, e1⟩ := h1
    obtain ⟨N2, r2, hr2, e2⟩ := h2
    refine ⟨N1 + N2, r1 * r2, hom_mul hr1 hr2, ?_⟩
    rw [map_mul, e1, e2, prod_pow_add]
    ring
end GlobalTheory.CompanionTheory.Ar.Top.EffLat
