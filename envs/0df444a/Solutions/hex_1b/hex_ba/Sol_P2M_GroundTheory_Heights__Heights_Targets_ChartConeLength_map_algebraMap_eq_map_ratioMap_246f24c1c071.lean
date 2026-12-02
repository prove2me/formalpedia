-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Targets_ChartConeLength_map_algebraMap_eq_map_ratioMap_246f24c1c071
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T18:24:40.606561+00:00
-- url     : https://prove2.me/submissions/eb80e740-6645-404e-adcf-64b3d6459d5c

import Mathlib
import Definitions.hex_fa.hex_36.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StChartConeLength
import Definitions.hex_31.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StConeRingLaurent
import Definitions.hex_f1.hex_b6.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StChartDehomIdeal
import Definitions.hex_f3.hex_3d.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PLocalMultComap
import Definitions.hex_45.hex_e7.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PFundCycleBaseChange
import Definitions.hex_82.hex_a8.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPrimeComplexRadical
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Definitions.hex_26.hex_41.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PChartConeLength
import Theorems.hex_f5.hex_94.Thm_P2M_GroundTheory_Heights__Heights_Targets_ChartConeLength_coneRatio_eq_unit_mul_3df78b32fb4e
import Theorems.hex_d5.hex_a7.Thm_P2M_GroundTheory_Heights__Heights_Targets_ratioMap_dehom_40661f9296d6
import Theorems.hex_7e.hex_b2.Thm_P2M_GroundTheory_Heights__Heights_localMult_map_of_flat_9840763cb348
import Theorems.hex_73.hex_61.Thm_P2M_GroundTheory_Heights__Heights_mem_segreChartComponents_1a9d50ef3666
import Theorems.hex_55.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_divSuppArith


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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Geo (MRing IsMultiHomog IsMultiHomogIdeal divSuppArith)
open GroundTheory.Heights₂.Heights (localMult localMult_map_of_flat segreChartIdeal segreChartComponents
  mem_segreChartComponents)
open GroundTheory.Heights₂.Heights.Targets.ChartConeLength
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GroundTheory.Heights₂.Heights.Targets.ChartConeLength
theorem _root_.solution (i : (k : K) → ι k) {Q : Ideal (MRing ι)} (hQ : IsMultiHomogIdeal Q) :
    (Q.map (MvPolynomial.map (Int.castRingHom ℂ))).map (algebraMap _ (ConeRing i)) =
      ((Q.map (MvPolynomial.map (Int.castRingHom ℂ))).map (dehom i)).map (ratioMap i) := by
  obtain ⟨S, hS, rfl⟩ := hQ
  have key : ∀ f ∈ S, ∃ c : (ConeRing i)ˣ,
      ratioMap i (dehom i (MvPolynomial.map (Int.castRingHom ℂ) f)) =
        c * algebraMap _ (ConeRing i) (MvPolynomial.map (Int.castRingHom ℂ) f) := by
    intro f hf
    obtain ⟨a, ha⟩ := hS f hf
    rw [ratioMap_dehom]
    exact coneRatio_eq_unit_mul i (a := a) fun m hm k => ha m (MvPolynomial.support_map_subset _ _ hm) k
  rw [Ideal.map_span, Ideal.map_span, Ideal.map_span, Ideal.map_span]
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨_, ⟨f, hf, rfl⟩, rfl⟩
    obtain ⟨c, hc⟩ := key f hf
    have h : algebraMap _ (ConeRing i) (MvPolynomial.map (Int.castRingHom ℂ) f) =
        ((c⁻¹ : (ConeRing i)ˣ) : ConeRing i) * ratioMap i (dehom i (MvPolynomial.map (Int.castRingHom ℂ) f)) := by
      rw [hc, ← mul_assoc, Units.inv_mul, one_mul]
    rw [h]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨_, ⟨_, ⟨f, hf, rfl⟩, rfl⟩, rfl⟩)
  · rw [Ideal.span_le]
    rintro _ ⟨_, ⟨_, ⟨f, hf, rfl⟩, rfl⟩, rfl⟩
    obtain ⟨c, hc⟩ := key f hf
    rw [hc]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨_, ⟨f, hf, rfl⟩, rfl⟩)
end GroundTheory.Heights₂.Heights.Targets.ChartConeLength
