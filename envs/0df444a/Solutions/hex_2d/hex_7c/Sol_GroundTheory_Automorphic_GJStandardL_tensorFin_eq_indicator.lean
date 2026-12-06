-- Prove2me | solution 1 for GroundTheory.Automorphic.GJStandardL.tensorFin_eq_indicator
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:40:21.48716+00:00
-- url     : https://prove2.me/submissions/768c19c5-0456-4407-9b06-31ed84c07a67

import Mathlib
import Definitions.hex_dc.hex_c7.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLDefs
import Definitions.hex_b6.hex_82.Def_GroundTheory_AutomorphicForms_GL2_GJStandardLTensor
import Theorems.hex_8b.hex_07.Thm_GroundTheory_Automorphic_GJStandardL_finite_setOf_not_integral
import Theorems.hex_b9.hex_8a.Thm_GroundTheory_Automorphic_GJStandardL_integralIndicator_entriesAt
import Theorems.hex_64.hex_2a.Thm_GroundTheory_Automorphic_GJStandardL_integralIndicator_entriesAt_of_not
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Set Topology IsDedekindDomain NumberField NumberField.mixedEmbedding
open scoped NumberField.AdeleRing RestrictedProduct SchwartzMap Classical nonZeroDivisors
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.GJStandardL
open GodementJacquet GLnLocal GJMatrix GroundTheory.Global
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
theorem solution (S : Finset (HeightOneSpectrum (𝓞 K)))
    (Φ : ∀ v : HeightOneSpectrum (𝓞 K), Matrix (Fin n) (Fin n) (v.adicCompletion K) → ℂ)
    (h0 : ∀ v ∉ S, Φ v = integralIndicator (v.adicCompletion K) n) :
    tensorFin Φ = (awayBoxN S).indicator fun y ↦ ∏ v ∈ S, Φ v (entriesAt v y) := by
  funext y
  by_cases hy : y ∈ awayBoxN S
  · rw [Set.indicator_of_mem hy, tensorFin]
    refine finprod_eq_prod_of_mulSupport_subset _ fun v hv ↦ ?_
    by_contra hvS
    apply hv
    show Φ v (entriesAt v y) = 1
    rw [h0 v hvS]
    exact integralIndicator_entriesAt fun ij ↦ hy ij v hvS
  · rw [Set.indicator_of_notMem hy, tensorFin]
    simp only [awayBoxN, mem_ofPred_eq, not_forall] at hy
    obtain ⟨ij, v, hvS, hv⟩ := hy
    refine finprod_eq_zero _ v ?_ ?_
    · rw [h0 v hvS]
      exact integralIndicator_entriesAt_of_not hv
    · refine ((finite_setOf_not_integral y).union S.finite_toSet).subset fun w hw ↦ ?_
      by_contra hc
      simp only [mem_union, mem_ofPred_eq, not_or, not_exists, not_not, Finset.mem_coe] at hc
      apply hw
      show Φ w (entriesAt w y) = 1
      rw [h0 w hc.2]
      exact integralIndicator_entriesAt fun ij ↦ hc.1 ij
