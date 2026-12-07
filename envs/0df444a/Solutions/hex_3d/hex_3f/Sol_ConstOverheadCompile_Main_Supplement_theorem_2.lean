-- Prove2me | solution 1 for ConstOverheadCompile.Main.Supplement.theorem_2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Robin Kothari
-- created : 2026-12-07T20:35:21.355424+00:00
-- url     : https://prove2.me/submissions/8d0a466e-80a0-4c7e-87b5-f084d7ce1580
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_a2.hex_9e.Def_ConstOverheadCompile_Main_GateSets
import Definitions.hex_9c.hex_e3.Def_ConstOverheadCompile_Main_AdaptiveCircuit
import Definitions.hex_47.hex_d7.Def_ConstOverheadCompile_Main_Supplement_PhaseGradient
import Theorems.hex_07.hex_d4.Thm_ConstOverheadCompile_Main_Supplement_theorem_2_ancilla_bound

open QAlgorithms ConstOverheadCompile.Main ConstOverheadCompile.Main.Supplement

namespace Theorem2Proof

private def transZeroGates {S : Set Gate} {n : ℕ} :
    (A : AdaptiveCircuit S n) → A.maxGates ≤ 0 → AdaptiveCircuit CliffordT (n + 0)
  | .done, _ => .done
  | .gate _ _, h => False.elim (by simp [AdaptiveCircuit.maxGates] at h)
  | .measure q next, h =>
      .measure q (fun out =>
        transZeroGates (next out) (by
          simp only [AdaptiveCircuit.maxGates] at h
          cases out
          · exact le_trans (le_max_left _ _) h
          · exact le_trans (le_max_right _ _) h))

private theorem transZeroGates_maxGates {S : Set Gate} {n : ℕ}
    (A : AdaptiveCircuit S n) (h : A.maxGates ≤ 0) :
    (transZeroGates A h).maxGates = 0 := by
  induction A with
  | done => rfl
  | gate _ _ => simp [AdaptiveCircuit.maxGates] at h
  | measure q next ih =>
      simp only [transZeroGates, AdaptiveCircuit.maxGates, ih false, ih true, max_self]

private theorem transZeroGates_krausList {S : Set Gate} {n : ℕ}
    (A : AdaptiveCircuit S n) (h : A.maxGates ≤ 0) :
    (transZeroGates A h).krausList = A.krausList := by
  induction A with
  | done => rfl
  | gate _ _ => simp [AdaptiveCircuit.maxGates] at h
  | measure q next ih =>
      simp only [transZeroGates, AdaptiveCircuit.krausList, ih false, ih true]
      rfl

private theorem dataChannelRef_zero_anc {S₁ S₂ : Set Gate} {n : ℕ}
    (A' : AdaptiveCircuit S₁ (n + 0)) (A : AdaptiveCircuit S₂ n)
    (hkraus : A'.krausList = A.krausList) (m_ref : ℕ)
    (ρ : Matrix (Fin m_ref × Qubits n) (Fin m_ref × Qubits n) ℂ) :
    A'.dataChannelRef m_ref ρ = A.channelRef m_ref ρ := by
  dsimp only [AdaptiveCircuit.dataChannelRef, AdaptiveCircuit.channelRef]
  rw [Finset.sum_eq_single (fun _ : Fin 0 => false)
    (fun j _ hj => False.elim (hj (funext fun i => Fin.elim0 i)))
    (fun h => False.elim (h (Finset.mem_univ _)))]
  have hcomp : ∀ K : Matrix (Qubits (n + 0)) (Qubits (n + 0)) ℂ,
      AdaptiveCircuit.ancillaCompress K (fun _ => false) = K := by
    intro K
    ext x y
    simp only [AdaptiveCircuit.ancillaCompress, Matrix.of_apply]
    have hx : Fin.append x (fun _ : Fin 0 => false) = x := by
      funext i
      have hi : i = Fin.castAdd 0 ⟨i.1, i.2⟩ := rfl
      rw [hi, Fin.append_left]
      rfl
    have hy : Fin.append y (fun _ : Fin 0 => false) = y := by
      funext i
      have hi : i = Fin.castAdd 0 ⟨i.1, i.2⟩ := rfl
      rw [hi, Fin.append_left]
      rfl
    rw [hx, hy]
  simp_rw [hcomp]
  rw [hkraus]
  rfl

end Theorem2Proof

theorem solution :
    ∃ C : ℝ, ∀ ε : ℝ, 0 < ε → ∀ (n G : ℕ) (A : AdaptiveCircuit dyadicGates n),
      A.maxGates ≤ G →
        ∃ (a : ℕ) (A' : AdaptiveCircuit CliffordT (n + a)),
          (A'.maxGates : ℝ) ≤ C * ((G : ℝ) + Real.log (1 / min ε 1)) ∧
          DiamondClose A'.dataChannelRef A.channelRef ε := by
  obtain ⟨C, hC_pos, h_anc⟩ := ConstOverheadCompile.Main.Supplement.theorem_2_ancilla_bound
  refine ⟨C, fun ε hε n G A hAG => ?_⟩
  rcases Nat.eq_zero_or_pos G with rfl | hG_pos
  · have hA0 : A.maxGates ≤ 0 := hAG
    refine ⟨0, Theorem2Proof.transZeroGates A hA0, ?_, ?_⟩
    · rw [Theorem2Proof.transZeroGates_maxGates]
      have hmin_pos : 0 < min ε 1 := lt_min hε zero_lt_one
      have hmin_le1 : min ε 1 ≤ 1 := min_le_right ε 1
      have hdiv_ge1 : 1 ≤ 1 / min ε 1 := (one_le_div hmin_pos).mpr hmin_le1
      have hlog_nonneg : 0 ≤ Real.log (1 / min ε 1) := Real.log_nonneg hdiv_ge1
      have hC_nonneg : 0 ≤ C := le_of_lt hC_pos
      simp only [Nat.cast_zero]
      positivity
    · intro m ρ _
      rw [Theorem2Proof.dataChannelRef_zero_anc _ A
        (Theorem2Proof.transZeroGates_krausList A hA0) m ρ]
      simp only [WildeQIT.traceDist, sub_self, WildeQIT.traceNorm, Matrix.conjTranspose_zero,
        Matrix.mul_zero, CFC.sqrt_zero, Matrix.trace_zero, Complex.zero_re]
      exact le_of_lt hε
  · let ε' : ℝ := min ε 1
    have hε'_pos : 0 < ε' := lt_min hε zero_lt_one
    have hε'_le1 : ε' ≤ 1 := min_le_right ε 1
    obtain ⟨a, B, hB_gates, _, hB_close⟩ := h_anc n G hG_pos ε' hε'_pos hε'_le1 A hAG
    refine ⟨a, B, hB_gates, fun m ρ hρ => le_trans (hB_close m ρ hρ) (min_le_left ε 1)⟩
