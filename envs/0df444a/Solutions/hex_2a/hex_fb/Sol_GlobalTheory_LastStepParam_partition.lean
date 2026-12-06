-- Prove2me | solution 1 for GlobalTheory.LastStepParam.partition
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:36:16.096198+00:00
-- url     : https://prove2.me/submissions/c651c3c8-7308-4426-ab8d-5e1c4988688b

import Mathlib
import Definitions.hex_b6.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsStepWeil
import Definitions.hex_62.hex_97.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TotalDegreeSubstFLe
import Definitions.hex_63.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HcParameterEAddHalfShiftLeBSucc
import Definitions.hex_42.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LastStepParametersPartitionExtendedByZeros
import Theorems.hex_9d.hex_c3.Thm_GlobalTheory_LastStepParam_lowK_allPos
import Theorems.hex_77.hex_ff.Thm_GlobalTheory_LastStepParam_shape
import Theorems.hex_a7.hex_15.Thm_P2M_GlobalTheory_LastStepParam_sub_mono__1d189ce074e3

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum GlobalTheory.Chain GlobalTheory.CompactHowe Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.LastStepParam
theorem solution {n t : ℕ} (e s p : ℤ) (ht : (t : ℤ) = 2 * s + 1) (hn : (n : ℤ) = 2 * p)
    (z : Fin n → ℤ) (lam : Fin n → ℝ) (hl : StrictAnti lam) (hlz : ∀ a, lam a = -(z a : ℝ) + 1 / 2)
    (hb : ∀ a, -e + s + 2 ≤ z a) (lam' : Fin (n + t) → ℝ) (h' : StrictAnti lam')
    (hr : ∀ x : ℝ, x ∈ Set.range lam' ↔
      (∃ a, x = -(z a : ℝ)) ∨ ∃ c : ℕ, c < t ∧ x = ((e + s - c : ℤ) : ℝ)) :
    ∃ (hn : n ≤ n + t) (ν : Fin (n + t) → ℕ), Antitone ν ∧ (∀ b : Fin (n + t), n ≤ (b : ℕ) → ν b = 0) ∧
      (∀ a, Formalism.QuantumDeterminants.lowK (allPos n) lam a = ((e - p - s : ℤ) : ℝ) - ν (Fin.castLE hn (Fin.rev a))) ∧
      ∀ b, Formalism.QuantumDeterminants.lowK (allPos (n + t)) lam' b = -((-e + p : ℤ) : ℝ) - ν (Fin.rev b) := by
  have hz : StrictMono z := fun a b hab => by
    have := hl hab
    rw [hlz, hlz] at this
    have h2 : (z a : ℝ) < z b := by linarith
    exact_mod_cast h2
  have hpos : ∀ a : Fin n, 0 ≤ e + z a - (s + 1) - (a : ℕ) := fun a => by
    have h1 := sub_mono' hz (a := ⟨0, by have := a.2; omega⟩) (b := a) (Nat.zero_le _)
    have h2 := hb ⟨0, by have := a.2; omega⟩
    simp only [Nat.cast_zero] at h1
    omega
  have htR : (t : ℝ) = 2 * s + 1 := by exact_mod_cast ht
  have hnR : (n : ℝ) = 2 * p := by exact_mod_cast hn
  let ν : Fin (n + t) → ℕ := fun c => if h : (c : ℕ) < n then
    (e + z ⟨n - 1 - c, by omega⟩ - (s + 1) - ((n - 1 - c : ℕ) : ℤ)).toNat else 0
  have hν : ∀ (c : Fin (n + t)) (a : Fin n), (c : ℕ) + a + 1 = n →
      (ν c : ℝ) = e + z a - (s + 1) - (a : ℕ) := by
    intro c a h
    have hc : (c : ℕ) < n := by omega
    have ha : (⟨n - 1 - c, by omega⟩ : Fin n) = a := Fin.ext (by simp only; omega)
    have ha' : n - 1 - c = a := by omega
    have : (ν c : ℤ) = e + z a - (s + 1) - (a : ℕ) := by
      simp only [ν, dif_pos hc, ha]
      rw [ha']
      exact Int.toNat_of_nonneg (hpos a)
    exact_mod_cast this
  refine ⟨by omega, ν, ?_, ?_, ?_, ?_⟩
  · intro c d hcd
    have hcd' : (c : ℕ) ≤ d := hcd
    simp only [ν]
    split_ifs with h1 h2 h2
    · apply Int.toNat_le_toNat
      have := sub_mono' hz (a := ⟨n - 1 - d, by omega⟩) (b := ⟨n - 1 - c, by omega⟩) (by simp only; omega)
      simp only at this
      omega
    · omega
    · omega
    · omega
  · intro b hb
    simp only [ν]
    rw [dif_neg (by omega)]
  · intro a
    have := a.2
    rw [lowK_allPos, hν _ a (by simp [Fin.val_rev]; omega), hlz, hnR]
    push_cast
    ring
  · intro b
    have := b.2
    rw [lowK_allPos, shape e s ht z hz hb lam' h' hr b]
    by_cases hc : (b : ℕ) < t
    · have h0 : ν (Fin.rev b) = 0 := by
        simp only [ν]
        rw [dif_neg (by simp only [Fin.val_rev]; omega)]
      rw [dif_pos hc, h0]
      push_cast
      rw [htR, hnR]
      ring
    · rw [dif_neg hc, hν _ ⟨b - t, by omega⟩ (by simp only [Fin.val_rev]; omega)]
      simp only
      rw [Nat.cast_sub (by omega)]
      push_cast
      rw [htR, hnR]
      ring
