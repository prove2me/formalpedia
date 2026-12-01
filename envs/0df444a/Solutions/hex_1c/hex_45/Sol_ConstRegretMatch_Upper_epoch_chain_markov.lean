-- Prove2me | solution 1 for ConstRegretMatch.Upper.epoch_chain_markov
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T21:11:24.968304+00:00
-- url     : https://prove2.me/submissions/377a726d-e5cf-41f6-a7ab-82928475962d

import Mathlib
import Definitions.hex_48.hex_f6.Def_ConstRegretMatch_Upper_Network
import Definitions.hex_4d.hex_a4.Def_ConstRegretMatch_Upper_SPP
import Definitions.hex_3e.hex_72.Def_ConstRegretMatch_Upper_Arrivals
import Definitions.hex_50.hex_d1.Def_ConstRegretMatch_Upper_Policy
import Definitions.hex_6f.hex_e9.Def_ConstRegretMatch_Upper_Resolving
import Definitions.hex_dd.hex_8c.Def_ConstRegretMatch_Upper_EpochKernel

open ConstRegretMatch.Upper MeasureTheory ProbabilityTheory

namespace EpochMarkov

variable {n d : ℕ}

/-- Replace the arrivals at times `t, …, t+τ-1` by the block `w`. -/
def splice (ω : ℕ → Fin n) (t : ℕ) {τ : ℕ} (w : Fin τ → Fin n) : ℕ → Fin n :=
  fun s => if s < t then ω s else if h : s - t < τ then w ⟨s - t, h⟩ else ω s

lemma extendPath_append (t τ : ℕ) (w1 : Fin t → Fin n) (w2 : Fin τ → Fin n) (i0 : Fin n) :
    extendPath (Fin.append w1 w2) i0 = splice (extendPath w1 i0) t w2 := by
  funext s
  simp only [extendPath, splice]
  by_cases h1 : s < t
  · rw [dif_pos (by omega), if_pos h1, dif_pos h1]
    have : (⟨s, by omega⟩ : Fin (t + τ)) = Fin.castAdd τ ⟨s, h1⟩ := rfl
    rw [this, Fin.append_left]
  · rw [if_neg h1]
    by_cases h2 : s < t + τ
    · rw [dif_pos h2, dif_pos (by omega)]
      have : (⟨s, h2⟩ : Fin (t + τ)) = Fin.natAdd t ⟨s - t, by omega⟩ := by
        ext; simp; omega
      rw [this, Fin.append_right]
    · rw [dif_neg h2, dif_neg (show ¬ (s - t < τ) by omega), dif_neg h1]

/-- Conditioning on a whole block of `τ` arrivals. -/
lemma expect_block (lam : Fin n → ℝ) (t τ : ℕ) (F : (ℕ → Fin n) → ℝ) :
    expect lam (t + τ) F =
      expect lam t (fun ω => ∑ w : Fin τ → Fin n, (∏ s, lam (w s)) * F (splice ω t w)) := by
  unfold expect
  split_ifs with hn
  · rw [← (Fin.appendEquiv t τ).sum_comp, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro w1 _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro w2 _
    rw [Fin.prod_univ_add]
    have he : (Fin.appendEquiv t τ) (w1, w2) = Fin.append w1 w2 := rfl
    rw [he, extendPath_append]
    simp only [Fin.append_left, Fin.append_right]
    ring
  · rfl

lemma between_congr (ω ω' : ℕ → Fin n) (a b : ℕ) (h : ∀ s < b, ω s = ω' s) :
    arrivalsBetween ω a b = arrivalsBetween ω' a b := by
  funext i
  unfold arrivalsBetween
  congr 1
  apply Finset.filter_congr
  intro x hx
  rw [Finset.mem_Ico] at hx
  rw [h x hx.2]

lemma epochQueue_congr (N : MatchingNetwork n d) (sel : (Fin n → ℕ) → Fin d → ℕ)
    (Qp : Finset (Fin n)) (τ : ℕ) : ∀ k (ω ω' : ℕ → Fin n), (∀ s < k * τ, ω s = ω' s) →
    epochQueue N sel Qp τ k ω = epochQueue N sel Qp τ k ω' := by
  intro k
  induction k with
  | zero => intro ω ω' _; rfl
  | succ k ih =>
    intro ω ω' h
    have h1 : ∀ s < k * τ, ω s = ω' s := fun s hs =>
      h s (lt_of_lt_of_le hs (Nat.mul_le_mul_right τ (Nat.le_succ k)))
    funext i
    simp only [epochQueue]
    rw [ih ω ω' h1, between_congr ω ω' _ _ h]

lemma between_splice (ω : ℕ → Fin n) (t τ : ℕ) (w : Fin τ → Fin n) (i : Fin n) :
    arrivalsBetween (splice ω t w) t (t + τ) i = blockCount w i := by
  unfold arrivalsBetween blockCount
  apply Finset.card_bij (fun s _ => (⟨s - t, by
      have := (Finset.mem_filter.mp ‹_›).1; rw [Finset.mem_Ico] at this; omega⟩ : Fin τ))
  · intro s hs
    rw [Finset.mem_filter] at hs ⊢
    obtain ⟨hs1, hs2⟩ := hs
    rw [Finset.mem_Ico] at hs1
    refine ⟨Finset.mem_univ _, ?_⟩
    unfold splice at hs2
    rw [if_neg (by omega), dif_pos (by omega)] at hs2
    exact hs2
  · intro a ha b hb hab
    rw [Finset.mem_filter, Finset.mem_Ico] at ha hb
    simp only [Fin.mk.injEq] at hab
    omega
  · intro j hj
    refine ⟨t + j.1, ?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_Ico]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      rw [Finset.mem_filter] at hj
      unfold splice
      rw [if_neg (by omega), dif_pos (by omega)]
      have : (⟨t + j.1 - t, by omega⟩ : Fin τ) = j := by ext; simp
      rw [this]; exact hj.2
    · ext; simp

lemma epochQueue_splice (N : MatchingNetwork n d) (sel : (Fin n → ℕ) → Fin d → ℕ)
    (Qp : Finset (Fin n)) (τ k : ℕ) (ω : ℕ → Fin n) (w : Fin τ → Fin n) :
    epochQueue N sel Qp τ (k + 1) (splice ω (k * τ) w) =
      fun i => postMatch N sel Qp (epochQueue N sel Qp τ k ω) i + blockCount w i := by
  funext i
  simp only [epochQueue]
  rw [epochQueue_congr N sel Qp τ k (splice ω (k * τ) w) ω (fun s hs => by
    unfold splice; rw [if_pos hs])]
  congr 1
  rw [Nat.succ_mul, between_splice]

lemma integral_kernel (N : MatchingNetwork n d) (lam : Fin n → ℝ) (hlam : IsArrivalRates lam)
    (sel : (Fin n → ℕ) → Fin d → ℕ) (Qp : Finset (Fin n)) (τ : ℕ) (q : Fin n → ℕ)
    (f : (Fin n → ℕ) → ℝ) :
    ∫ q', f q' ∂(epochKernel N lam sel Qp τ q) =
      ∑ w : Fin τ → Fin n, (∏ s, lam (w s)) * f (fun i => postMatch N sel Qp q i + blockCount w i) := by
  have hk : epochKernel N lam sel Qp τ q = ∑ w : Fin τ → Fin n, ENNReal.ofReal (∏ s, lam (w s)) •
      Measure.dirac (fun i => postMatch N sel Qp q i + blockCount w i) := rfl
  rw [hk, integral_finsetSum_measure]
  · apply Finset.sum_congr rfl
    intro w _
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal
      (Finset.prod_nonneg (fun s _ => (hlam.1 _).le)), smul_eq_mul]
  · intro w _
    apply Integrable.smul_measure _ ENNReal.ofReal_ne_top
    exact integrable_dirac (by simp)

end EpochMarkov

open EpochMarkov

theorem solution {n d : ℕ} (N : MatchingNetwork n d) (lam : Fin n → ℝ)
    (hlam : IsArrivalRates lam) (sel : (Fin n → ℕ) → Fin d → ℕ) (Qp : Finset (Fin n))
    (τ k : ℕ) (f : (Fin n → ℕ) → ℝ) :
    expect lam ((k + 1) * τ) (fun ω => f (epochQueue N sel Qp τ (k + 1) ω)) =
      expect lam (k * τ) (fun ω => ∫ q', f q' ∂(epochKernel N lam sel Qp τ
        (epochQueue N sel Qp τ k ω))) := by
  rw [Nat.succ_mul, expect_block]
  congr 1
  funext ω
  rw [integral_kernel N lam hlam]
  apply Finset.sum_congr rfl
  intro w _
  rw [epochQueue_splice]
