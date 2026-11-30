-- Prove2me | solution 1 for MeasureTheory.IsPredictableTime.const
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T20:36:21.696999+00:00
-- url     : https://prove2.me/submissions/86732f1d-b46e-4000-9256-024d0005f2be

import Definitions.hex_0f.hex_5a.Def_BrownianMotion_StochasticIntegral_PredictableTime_F000
import Theorems.hex_f8.hex_c3.Thm_MeasureTheory_Set_iInter_prod


  
                                                       
                                                                   
                       
  

open ProbabilityTheory ENNReal Filter
open scoped Topology

open MeasureTheory

variable {ι Ω : Type*} [mΩ : MeasurableSpace Ω]
  {τ σ : Ω → WithTop ι} {A : Set Ω}

variable [LinearOrder ι] [OrderBot ι] {𝓕 : Filtration ι mΩ}
theorem solution [TopologicalSpace ι] [OrderTopology ι] [FirstCountableTopology ι]
    (𝓕 : Filtration ι mΩ) (t : WithTop ι) :
    IsPredictableTime 𝓕 (fun _ ↦ t) := by
  rw [IsPredictableTime]
  cases t with
  | top =>
    convert MeasurableSet.empty
    ext; simp [stochIco]
  | coe t =>
    have : (stochIco (fun _ ↦ (t : WithTop ι)) (fun _ ↦ ⊤) : Set (ι × Ω)) =
      (Set.Ici t) ×ˢ Set.univ := by ext; simp [stochIco]
    rw [this]
    by_cases h : Order.IsSuccLimit t
    · obtain ⟨u, mu, hu1, hu2, -⟩ := h.isLUB_Iio.exists_seq_strictMono_tendsto_of_notMem (by simp)
        h.nonempty_Iio
      have : Set.Ici t = ⋂ n, Set.Ioi (u n) := by
        ext s
        simp only [Set.mem_Ici, Set.mem_iInter, Set.mem_Ioi]
        exact ⟨fun h n ↦ (hu1 n).trans_le h, fun h ↦ le_of_tendsto' hu2 (fun n ↦ (h n).le)⟩
      rw [this, Set.iInter_prod]
      exact .iInter (fun _ ↦ measurableSet_predictable_Ioi_prod .univ)
    rw [Order.isSuccLimit_iff, Order.IsSuccPrelimit] at h
    push +distrib Not at h
    obtain h | h := h
    · convert MeasurableSet.univ
      grind [IsMin]
    · obtain ⟨s, hs⟩ := h
      convert measurableSet_predictable_Ioi_prod (i := s) .univ
      grind [CovBy]
