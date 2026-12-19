-- Prove2me | solution 1 for ChoresWMMS.two_agent_worst_weights
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T20:13:33.080283+00:00
-- url     : https://prove2.me/submissions/17b0cd94-c04e-468c-bb8e-2fcce760c0c4

import Theorems.hex_aa.hex_99.Thm_ChoresWMMS_lemma_3
import Theorems.hex_05.hex_cb.Thm_ChoresWMMS_lemma_4
import Theorems.hex_31.hex_ac.Thm_ChoresWMMS_two_agent_curve_shape

open ChoresWMMS Finset

theorem solution :
    (∃ (m : ℕ) (I : ChoresWMMS.Instance (Fin 2) (Fin m)),
      I.Valid ∧ I.w 0 = Real.sqrt 3 - 1 ∧ I.w 1 = 2 - Real.sqrt 3 ∧
      0 < WMMS I 0 ∧ 0 < WMMS I 1 ∧
      ∀ A : Fin m → Fin 2,
        (Real.sqrt 3 + 1) / 2 ≤
          max (I.cost 0 (bundle A 0) / WMMS I 0) (I.cost 1 (bundle A 1) / WMMS I 1)) ∧
    (∀ {M : Type} [Fintype M] [DecidableEq M] (I : ChoresWMMS.Instance (Fin 2) M),
      I.Valid → I.w 1 ≤ I.w 0 → ∃ A : M → Fin 2, IsApproxWMMS I ((Real.sqrt 3 + 1) / 2) A) := by
  obtain ⟨_, _, _, _, ⟨_, hf3⟩, hmax, _⟩ := two_agent_curve_shape
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3pos : 0 < Real.sqrt 3 := by positivity
  constructor
  · obtain ⟨m, I, hV, hN, hw, hW0, hW1, hA⟩ := lemma_3 (Real.sqrt 3 + 1) (by linarith)
    have hsum : I.w 0 + I.w 1 = 1 := by
      have := hN; unfold Instance.Normalized at this; rwa [Fin.sum_univ_two] at this
    have hw1 : I.w 1 = 2 - Real.sqrt 3 := by
      rw [hw] at hsum
      have : (Real.sqrt 3 + 2) * I.w 1 = 1 := by linarith
      have hp : (2 - Real.sqrt 3) * (Real.sqrt 3 + 2) = 1 := by nlinarith
      nlinarith
    refine ⟨m, I, hV, ?_, hw1, hW0, hW1, fun A => hf3 ▸ hA A⟩
    rw [hw, hw1]; nlinarith
  · intro M _ _ I hV hle
    have hw1 := hV.1 1
    set α := I.w 0 / I.w 1 with hα
    have hα1 : 1 ≤ α := by rw [hα, le_div_iff₀ hw1]; linarith
    have hwα : I.w 0 = α * I.w 1 := by rw [hα]; field_simp
    obtain ⟨A, hA⟩ := lemma_4 α hα1 I hV hwα
    refine ⟨A, fun i => ?_⟩
    have hWn : 0 ≤ WMMS I i := by
      unfold WMMS
      apply mul_nonneg (hV.1 i).le
      apply Finset.le_inf'
      intro B _
      unfold unfairness
      exact le_trans (div_nonneg (Finset.sum_nonneg fun e _ => hV.2 i e) (hV.1 0).le)
        (Finset.le_sup' (fun j => I.cost i (bundle B j) / I.w j) (mem_univ 0))
    exact (hA i).trans (mul_le_mul_of_nonneg_right (hmax α hα1) hWn)
