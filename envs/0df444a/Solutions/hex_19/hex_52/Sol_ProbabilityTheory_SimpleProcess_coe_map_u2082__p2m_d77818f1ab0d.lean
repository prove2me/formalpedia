-- Prove2me | solution 1 for ProbabilityTheory.SimpleProcess.coe_map_u2082__p2m_d77818f1ab0d
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T20:41:14.369276+00:00
-- url     : https://prove2.me/submissions/73efa0e7-dc1d-47c7-89b5-ebff4d116040

import Definitions.hex_b1.hex_d5.Def_BrownianMotion_StochasticIntegral_SimpleProcess_F006
import Theorems.hex_e1.hex_c6.Thm_ContinuousLinearMap_finsuppSum_apply
import Theorems.hex_3c.hex_54.Thm_ProbabilityTheory_SimpleProcess_apply_eq


  
                                                     
                                                                   
                                 
  

open MeasureTheory Finset Filter ContinuousLinearMap
open scoped ENNReal Topology

open ProbabilityTheory

variable {ι Ω E : Type*} [LinearOrder ι] [OrderBot ι] {mΩ : MeasurableSpace Ω}
variable [NormedAddCommGroup E] [mE : MeasurableSpace E]
                                                                                                
variable [NormedSpace ℝ E] [BorelSpace E] [SecondCountableTopology E]
variable {𝓕 : Filtration ι mΩ}

attribute [local measurability]
  measurableSet_predictable_singleton_bot_prod
  measurableSet_predictable_Ioi_prod
  measurableSet_predictable_Ioc_prod

namespace ElementaryPredictableSet

end ElementaryPredictableSet

open ProbabilityTheory.SimpleProcess

section Module

end Module

section ToFun

end ToFun

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

variable [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
variable [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
theorem solution (B : E →L[ℝ] F →L[ℝ] G) (V : SimpleProcess E 𝓕)
    (W : SimpleProcess F 𝓕) : ⇑(map₂ B V W) = fun i ω ↦ B (⇑V i ω) (⇑W i ω) := by
  ext i ω
  calc
    _ = ({⊥} : Set ι).indicator (fun _ ↦ B (V.valueBot ω) (W.valueBot ω)) i +
      V.value.sum fun p v ↦ W.value.sum fun q w ↦
        (Finsupp.single (p.1 ⊔ q.1, p.2 ⊓ q.2)
          (if q.1 ≤ p.2 ∧ p.1 ≤ q.2 then fun ω ↦ B (v ω) (w ω) else 0)).sum
          fun p' v' ↦ (Set.Ioc p'.1 p'.2).indicator (fun _ ↦ v' ω) i := by
      simp [apply_eq, Finsupp.sum_sum_index, Set.indicator_add]
    _ = ({⊥} : Set ι).indicator (fun _ ↦ B (V.valueBot ω) (W.valueBot ω)) i +
      V.value.sum fun p v ↦ W.value.sum fun q w ↦
        (Set.Ioc (p.1 ⊔ q.1) (p.2 ⊓ q.2)).indicator (fun _ ↦ B (v ω) (w ω)) i := by
      congr! with p v q w
      split_ifs with h_le
      · simp
      · have : p.2 < q.1 ∨ q.2 < p.1 := by contrapose! h_le; exact h_le
        have : p.2 ⊓ q.2 < p.1 ⊔ q.1 := by simp; tauto
        simp [Set.Ioc_eq_empty_of_le this.le]
    _ = B (V i ω) (W i ω) := by
      have h1 (s t : Set ι) (f : ι → E) (g : ι → F) (i : ι) :
          B (s.indicator f i) (t.indicator g i) = (s ∩ t).indicator (fun j ↦ B (f j) (g j)) i := by
        rw [← Set.indicator_indicator]
        unfold Set.indicator
        split_ifs <;> simp
      by_cases hi : i = ⊥
      · simp [hi, apply_eq]
      · simp [apply_eq, map_finsuppSum, h1, Set.Ioc_inter_Ioc, Pi.single_apply]
        simp [hi]
