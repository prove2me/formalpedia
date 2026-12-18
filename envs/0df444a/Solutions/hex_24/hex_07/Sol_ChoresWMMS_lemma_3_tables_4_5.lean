-- Prove2me | solution 1 for ChoresWMMS.lemma_3_tables_4_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T12:15:27.30556+00:00
-- url     : https://prove2.me/submissions/93e40554-6d2a-41a0-8689-2b285046a639

import Definitions.hex_e0.hex_e9.Def_ChoresWMMS_Lemma3Instances

open ChoresWMMS in
theorem solution (α t : ℝ) :
    (((lemma3I1 α t).cost 0 (bundle (![1, 1, 1] : Fin 3 → Fin 2) 0) = 0 ∧
      (lemma3I1 α t).cost 1 (bundle (![1, 1, 1] : Fin 3 → Fin 2) 1) = α * t + t) ∧
    ((lemma3I1 α t).cost 0 (bundle (![1, 1, 0] : Fin 3 → Fin 2) 0) = t / 2 ∧
      (lemma3I1 α t).cost 1 (bundle (![1, 1, 0] : Fin 3 → Fin 2) 1) = α * t / 2 + 3 * t / 2) ∧
    ((lemma3I1 α t).cost 0 (bundle (![1, 0, 1] : Fin 3 → Fin 2) 0) = t / 2 ∧
      (lemma3I1 α t).cost 1 (bundle (![1, 0, 1] : Fin 3 → Fin 2) 1) = α * t) ∧
    ((lemma3I1 α t).cost 0 (bundle (![1, 0, 0] : Fin 3 → Fin 2) 0) = t ∧
      (lemma3I1 α t).cost 1 (bundle (![1, 0, 0] : Fin 3 → Fin 2) 1) = α * t / 2 + t / 2) ∧
    ((lemma3I1 α t).cost 0 (bundle (![0, 1, 1] : Fin 3 → Fin 2) 0) = α * t ∧
      (lemma3I1 α t).cost 1 (bundle (![0, 1, 1] : Fin 3 → Fin 2) 1) = α * t / 2 + t / 2) ∧
    ((lemma3I1 α t).cost 0 (bundle (![0, 1, 0] : Fin 3 → Fin 2) 0) = α * t + t / 2 ∧
      (lemma3I1 α t).cost 1 (bundle (![0, 1, 0] : Fin 3 → Fin 2) 1) = t) ∧
    ((lemma3I1 α t).cost 0 (bundle (![0, 0, 1] : Fin 3 → Fin 2) 0) = α * t + t / 2 ∧
      (lemma3I1 α t).cost 1 (bundle (![0, 0, 1] : Fin 3 → Fin 2) 1) = α * t / 2 - t / 2) ∧
    ((lemma3I1 α t).cost 0 (bundle (![0, 0, 0] : Fin 3 → Fin 2) 0) = α * t + t ∧
      (lemma3I1 α t).cost 1 (bundle (![0, 0, 0] : Fin 3 → Fin 2) 1) = 0)) ∧
    (((lemma3I2 α t).cost 0 (bundle (![1, 1, 1] : Fin 3 → Fin 2) 0) = 0 ∧
      (lemma3I2 α t).cost 1 (bundle (![1, 1, 1] : Fin 3 → Fin 2) 1) = α * t + t) ∧
    ((lemma3I2 α t).cost 0 (bundle (![1, 1, 0] : Fin 3 → Fin 2) 0) = t ∧
      (lemma3I2 α t).cost 1 (bundle (![1, 1, 0] : Fin 3 → Fin 2) 1) = α * t / 2 + t) ∧
    ((lemma3I2 α t).cost 0 (bundle (![1, 0, 1] : Fin 3 → Fin 2) 0) = 0 ∧
      (lemma3I2 α t).cost 1 (bundle (![1, 0, 1] : Fin 3 → Fin 2) 1) = α * t) ∧
    ((lemma3I2 α t).cost 0 (bundle (![1, 0, 0] : Fin 3 → Fin 2) 0) = t ∧
      (lemma3I2 α t).cost 1 (bundle (![1, 0, 0] : Fin 3 → Fin 2) 1) = α * t / 2) ∧
    ((lemma3I2 α t).cost 0 (bundle (![0, 1, 1] : Fin 3 → Fin 2) 0) = α * t ∧
      (lemma3I2 α t).cost 1 (bundle (![0, 1, 1] : Fin 3 → Fin 2) 1) = α * t / 2 + t) ∧
    ((lemma3I2 α t).cost 0 (bundle (![0, 1, 0] : Fin 3 → Fin 2) 0) = α * t + t ∧
      (lemma3I2 α t).cost 1 (bundle (![0, 1, 0] : Fin 3 → Fin 2) 1) = t) ∧
    ((lemma3I2 α t).cost 0 (bundle (![0, 0, 1] : Fin 3 → Fin 2) 0) = α * t ∧
      (lemma3I2 α t).cost 1 (bundle (![0, 0, 1] : Fin 3 → Fin 2) 1) = α * t / 2) ∧
    ((lemma3I2 α t).cost 0 (bundle (![0, 0, 0] : Fin 3 → Fin 2) 0) = α * t + t ∧
      (lemma3I2 α t).cost 1 (bundle (![0, 0, 0] : Fin 3 → Fin 2) 1) = 0)) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
  refine ⟨?_, ?_⟩ <;>
  simp [lemma3I1, lemma3I2, Instance.cost, bundle, Finset.sum_filter, Fin.sum_univ_three] <;>
  ring
