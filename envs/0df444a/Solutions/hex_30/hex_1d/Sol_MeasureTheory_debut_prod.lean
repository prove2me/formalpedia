-- Prove2me | solution 1 for MeasureTheory.debut_prod
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T22:19:00.618976+00:00
-- url     : https://prove2.me/submissions/f738790b-cd3a-4bbc-8d51-de94394e0cc9

import Definitions.hex_e0.hex_52.Def_BrownianMotion_Choquet_Debut_F001
import Theorems.hex_e7.hex_76.Thm_MeasureTheory_debut_eq_ite
open Filter
open scoped ENNReal NNReal Topology
open MeasureTheory
variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
open scoped Classical in
theorem solution [Preorder ι] [InfSet ι] (n : ι) (I : Set ι) (A : Set Ω) :
    debut (I ×ˢ A) n = fun ω ↦ if (Set.Ici n ∩ I).Nonempty then
        if ω ∈ A then ((sInf (.Ici n ∩ I) : ι) : WithTop ι) else ⊤
      else ⊤ := by
  ext ω
  split_ifs with hI hω
  · simp only [MeasureTheory.debut_eq_ite, Set.mem_prod, hω, and_true]
    exact if_pos hI
  · simp [MeasureTheory.debut_eq_ite, hω]
  · refine if_neg ?_
    simp only [Set.mem_prod, not_exists, not_and]
    exact fun i hni hiI _ ↦ hI ⟨i, hni, hiI⟩
