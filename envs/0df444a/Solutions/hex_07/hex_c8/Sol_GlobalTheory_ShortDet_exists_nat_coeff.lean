-- Prove2me | solution 1 for GlobalTheory.ShortDet.exists_nat_coeff
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T15:21:07.139483+00:00
-- url     : https://prove2.me/submissions/ed5af520-6051-4e64-bb3c-226d5756b3aa

import Mathlib
import Definitions.hex_f3.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemLevEigenIffTransl
import Definitions.hex_68.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WedgeNrmLeOfWedgeNormLe
import Definitions.hex_f4.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspFormsSupLatticeSplitOverComponents
import Definitions.hex_96.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecZEqZeroOfGenVal
import Definitions.hex_b5.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_OneMemSecAndSecInfEqBot
import Definitions.hex_9a.hex_65.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_HostGeneratorPowFourTraceNormModEight
import Definitions.hex_c5.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardLeOfDetEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open GlobalTheory GlobalTheory.ShortDet
theorem _root_.solution {K V ι : Type} [Field K] [AddCommGroup V] [Module K V] [Fintype ι] (P : V → Prop) (w : ι → V) (N : ℕ)
    (h : ∀ v i (a : K), P (v + a • w i) → ∃ n : ℕ, n ≤ N ∧ P (v + (n : K) • w i)) (a : ι → K) (ha : P (∑ i, a i • w i)) :
    ∃ n : ι → ℕ, (∀ i, n i ≤ N) ∧ P (∑ i, n i • w i) := by
  classical
  have key : ∀ s : Finset ι, ∃ n : ι → ℕ, (∀ i, n i ≤ N) ∧
      P (∑ i, (if i ∈ s then (n i : K) else a i) • w i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, fun _ => Nat.zero_le _, by simpa using ha⟩
    | insert j s hj ih =>
      obtain ⟨n, hnN, hP⟩ := ih
      set f : ι → V := fun i => (if i ∈ s then (n i : K) else a i) • w i with hf
      have hsplit := Finset.sum_erase_add Finset.univ f (Finset.mem_univ j)
      have hfj : f j = a j • w j := by simp [hf, hj]
      rw [← hsplit, hfj] at hP
      obtain ⟨m, hm, hPm⟩ := h _ j (a j) hP
      refine ⟨Function.update n j m, ?_, ?_⟩
      · intro i
        by_cases hij : i = j
        · subst hij; simpa using hm
        · simp [Function.update_of_ne hij, hnN i]
      · rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ j)]
        convert hPm using 2
        · apply Finset.sum_congr rfl
          intro i hi
          have hij : i ≠ j := Finset.ne_of_mem_erase hi
          simp [hf, hij, Function.update_of_ne hij]
        · simp
  obtain ⟨n, hn, hP⟩ := key Finset.univ
  refine ⟨n, hn, ?_⟩
  simpa [Nat.cast_smul_eq_nsmul] using hP
