-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CoefId.Unique.lev_symm_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T18:05:57.450394+00:00
-- url     : https://prove2.me/submissions/0be17cdf-0a30-4813-a85b-c1c53d83bea2

import Mathlib
import Definitions.hex_54.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TZero
import Definitions.hex_0b.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ScoreRigidityPermEqOne
import Theorems.hex_4c.hex_93.Thm_GlobalTheory_CompanionTheory_CoefId_Unique_pair_le
import Theorems.hex_16.hex_b7.Thm_GlobalTheory_CompanionTheory_CoefId_Unique_tZero_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset GlobalTheory.CompanionTheory.CoefId
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CoefId GlobalTheory.CompanionTheory.CoefId.Unique
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.CoefId.Unique
theorem _root_.solution {lev : Fin n → ℕ} (hlev : Monotone lev) {L : Fin n → ℤ} (hL : StrictAnti L)
    (σ : Equiv.Perm (Fin n)) (T : Finset (Fin n × Fin n)) (hT : T ⊆ prs n)
    (hs : ∀ a, score T a = score (tZero lev) a + 2 * (L a - L (σ a))) (a₀ : Fin n) :
    lev (σ.symm a₀) ≤ lev a₀ := by
  set j := lev a₀ with hj
  set w : Fin n → ℤ := fun a => if lev a ≤ j then 1 else 0 with hw
  have hw1 : ∀ a b, lev a < lev b → w b ≤ w a := by
    intro a b h
    simp only [hw]
    split_ifs <;> first | omega | simp
  have hw2 : ∀ a b, a < b → lev a = lev b → w a ≤ w b := by
    intro a b _ h
    simp only [hw, h]; exact le_refl _
  have hle : ∑ a, w a * score T a ≤ ∑ a, w a * score (tZero lev) a := by
    rw [tZero_eq lev hlev w hw1 hw2]; exact pair_le w T hT
  have hsum : ∑ a, w a * (L a - L (σ a)) ≤ 0 := by
    have : ∑ a, w a * score T a
        = ∑ a, w a * score (tZero lev) a + 2 * ∑ a, w a * (L a - L (σ a)) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ => by rw [hs a]; ring
    linarith

  set A : Finset (Fin n) := Finset.univ.filter fun a => lev a ≤ j with hA
  have hAne : A.Nonempty := ⟨a₀, by simp [hA, hj]⟩
  set b₀ := A.max' hAne with hb₀
  have hb₀A : lev b₀ ≤ j := by
    have := A.max'_mem hAne
    simpa [hA] using this
  set τ : ℤ := L b₀ - 1 with hτ
  have hin : ∀ a, lev a ≤ j → 1 ≤ L a - τ := by
    intro a ha
    have : a ≤ b₀ := A.le_max' a (by simp [hA, ha])
    have := hL.antitone this
    omega
  have hout : ∀ a, ¬ lev a ≤ j → L a - τ ≤ 0 := by
    intro a ha
    have hlt : b₀ < a := by
      by_contra hc
      exact ha ((hlev (not_lt.1 hc)).trans hb₀A)
    have := hL hlt
    omega
  set u : Fin n → ℤ := fun a => w (σ.symm a) with hu
  have hwσ : ∑ a, u a = ∑ a, w a := Equiv.sum_comp σ.symm w
  have huL : ∑ a, w a * L (σ a) = ∑ a, u a * L a := by
    rw [← Equiv.sum_comp σ (fun a => u a * L a)]
    simp [hu]
  have hid : ∑ a, (w a - u a) * (L a - τ) = ∑ a, w a * (L a - L (σ a)) := by
    have l : ∑ a, (w a - u a) * (L a - τ)
        = ∑ a, w a * L a - ∑ a, u a * L a - τ * (∑ a, w a - ∑ a, u a) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ => by ring
    have m : ∑ a, w a * (L a - L (σ a)) = ∑ a, w a * L a - ∑ a, w a * L (σ a) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun a _ => by ring
    rw [l, m, huL, hwσ]; ring
  have hu01 : ∀ a, 0 ≤ u a ∧ u a ≤ 1 := by
    intro a
    simp only [hu, hw]
    split_ifs <;> simp
  have hnn : ∀ a, 0 ≤ (w a - u a) * (L a - τ) := by
    intro a
    by_cases ha : lev a ≤ j
    · have hwa : w a = 1 := by simp [hw, ha]
      rw [hwa]
      exact mul_nonneg (by linarith [(hu01 a).2]) (by linarith [hin a ha])
    · have hwa : w a = 0 := by simp [hw, ha]
      rw [hwa]
      nlinarith [(hu01 a).1, hout a ha]
  have hz : ∑ a, (w a - u a) * (L a - τ) = 0 :=
    le_antisymm (hid ▸ hsum) (Finset.sum_nonneg fun a _ => hnn a)
  have hz₀ := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => hnn a)).1 hz a₀ (Finset.mem_univ _)
  by_contra hc
  have hu0 : u a₀ = 0 := by simp [hu, hw, hc]
  have hw0 : w a₀ = 1 := by simp [hw, hj]
  rw [hu0, hw0] at hz₀
  have := hin a₀ le_rfl
  simp only [sub_zero, one_mul] at hz₀
  omega
end GlobalTheory.CompanionTheory.CoefId.Unique
