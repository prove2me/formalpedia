-- Prove2me | solution 1 for MuonLastIterate110.Stochastic.pathwise_energy
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:20:40.439321+00:00
-- url     : https://prove2.me/submissions/3031ece3-1455-4e84-a301-93a5c5e50b4f

import Mathlib
import Definitions.hex_af.hex_fd.Def_MuonLastIterate110_Stochastic_Muon
import Theorems.hex_33.hex_e9.Thm_MuonLastIterate110_Stochastic_lemma_c_2
import Theorems.hex_17.hex_4a.Thm_MuonLastIterate110_Stochastic_lemma_a_1
import Theorems.hex_7c.hex_ce.Thm_MuonLastIterate110_Stochastic_lemma_3_2

open Filter Topology

namespace MuonLastIterate110.Stochastic.PEAux

theorem W_succ {m n : ℕ} (S : Muon m n) (ζ : ℕ → Mat m n) (t : ℕ) (ht : 1 ≤ t) :
    S.W ζ (t + 1) = S.W ζ t - S.η t • Phi S.J S.ε (S.N ζ t) := by
  obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
  simp only [Muon.W, Muon.N, Muon.M, Muon.G, Muon.g, Nat.add_sub_cancel]
  rfl

theorem psi_nonneg (ε x : ℝ) (hε : 0 ≤ ε) (hx : 0 ≤ x) : 0 ≤ psi ε x := by
  unfold psi; positivity

theorem sq_eq_psi (ε x : ℝ) (hε : 0 ≤ ε) (hx : 0 ≤ x) : x ^ 2 = (x + ε) * psi ε x := by
  unfold psi
  rcases eq_or_lt_of_le (add_nonneg hx hε) with h | h
  · have hx0 : x = 0 := by linarith
    subst hx0; simp
  · field_simp

end MuonLastIterate110.Stochastic.PEAux

open MuonLastIterate110.Stochastic MuonLastIterate110.Stochastic.PEAux in
theorem solution {m n : ℕ} (S : Muon m n) (L Finf : ℝ) (hF : Assumption31 S.F L Finf)
    (hS : S.Admissible) (hsq : Summable (fun t : ℕ => S.η (t + 1) ^ 2)) (ζ : ℕ → Mat m n)
    (hr : Summable (fun t : ℕ => S.η (t + 1) * ‖S.r ζ (t + 1)‖)) :
    (∀ t : ℕ, 1 ≤ t → S.F (S.W ζ t) - Finf ≤
        S.F S.W₁ - Finf + (ellJ S.J + uJ S.J) * ∑' t : ℕ, S.η (t + 1) * ‖S.r ζ (t + 1)‖
          + L * uJ S.J ^ 2 / 2 * ∑' t : ℕ, S.η (t + 1) ^ 2) ∧
    (∀ t : ℕ, 1 ≤ t → |‖S.g ζ (t + 1)‖ - ‖S.g ζ t‖| ≤ L * uJ S.J * S.η t) ∧
    Summable (fun t : ℕ => S.η (t + 1) * psi S.ε ‖S.g ζ (t + 1)‖) ∧
    Summable (fun t : ℕ => S.η (t + 1) * ‖S.g ζ (t + 1)‖ ^ 2) := by
  obtain ⟨hJ, hε, hadm⟩ := hS
  obtain ⟨hFd, hL, hFinf, hLip⟩ := hF
  have hF' : Assumption31 S.F L Finf := ⟨hFd, hL, hFinf, hLip⟩
  have h32 := (lemma_3_2 S.J hJ).1
  have hℓ : 0 < ellJ S.J := h32.2.2.1
  have hu : 0 ≤ uJ S.J := le_trans hℓ.le h32.2.2.2
  set ℓ := ellJ S.J
  set u := uJ S.J
  -- one-step facts
  have step : ∀ t : ℕ, 1 ≤ t →
      S.F (S.W ζ (t + 1)) ≤ S.F (S.W ζ t) - ℓ * S.η t * psi S.ε ‖S.g ζ t‖
        + (ℓ + u) * S.η t * ‖S.r ζ t‖ + L * u ^ 2 / 2 * S.η t ^ 2 ∧
      |‖S.g ζ (t + 1)‖ - ‖S.g ζ t‖| ≤ L * u * S.η t := by
    intro t ht
    have h := lemma_c_2 S.F L Finf hF' S.J hJ S.ε hε (S.η t) (hadm t ht).1 (S.W ζ t) (S.N ζ t)
    have hW := W_succ S ζ t ht
    refine ⟨?_, ?_⟩
    · have := h.2.1
      rw [hW]
      simpa [Muon.r, Muon.g] using this
    · have := h.2.2
      simpa [Muon.g, hW] using this
  set A : ℝ := ∑' t : ℕ, S.η (t + 1) * ‖S.r ζ (t + 1)‖
  set Q : ℝ := ∑' t : ℕ, S.η (t + 1) ^ 2
  have hrnn : ∀ t : ℕ, 0 ≤ S.η (t + 1) * ‖S.r ζ (t + 1)‖ := fun t =>
    mul_nonneg (hadm (t + 1) (by omega)).1.le (norm_nonneg _)
  have hpsinn : ∀ t : ℕ, 0 ≤ S.η (t + 1) * psi S.ε ‖S.g ζ (t + 1)‖ := fun t =>
    mul_nonneg (hadm (t + 1) (by omega)).1.le (psi_nonneg _ _ hε (norm_nonneg _))
  -- telescoped inequality
  have tele : ∀ T : ℕ, S.F (S.W ζ (T + 1)) + ℓ * ∑ k ∈ Finset.range T,
      S.η (k + 1) * psi S.ε ‖S.g ζ (k + 1)‖ ≤
      S.F S.W₁ + (ℓ + u) * ∑ k ∈ Finset.range T, S.η (k + 1) * ‖S.r ζ (k + 1)‖
        + L * u ^ 2 / 2 * ∑ k ∈ Finset.range T, S.η (k + 1) ^ 2 := by
    intro T
    induction T with
    | zero => simp; rfl
    | succ T ih =>
      have := (step (T + 1) (by omega)).1
      simp only [Finset.sum_range_succ, mul_add]
      nlinarith
  have RA : ∀ t : ℕ, 1 ≤ t → S.F (S.W ζ t) - Finf ≤ S.F S.W₁ - Finf + (ℓ + u) * A
      + L * u ^ 2 / 2 * Q := by
    intro t ht
    obtain ⟨T, rfl⟩ : ∃ T, t = T + 1 := ⟨t - 1, by omega⟩
    have h1 := tele T
    have h2 : 0 ≤ ℓ * ∑ k ∈ Finset.range T, S.η (k + 1) * psi S.ε ‖S.g ζ (k + 1)‖ :=
      mul_nonneg hℓ.le (Finset.sum_nonneg fun k _ => hpsinn k)
    have h3 : ∑ k ∈ Finset.range T, S.η (k + 1) * ‖S.r ζ (k + 1)‖ ≤ A :=
      hr.sum_le_tsum _ (fun k _ => hrnn k)
    have h4 : ∑ k ∈ Finset.range T, S.η (k + 1) ^ 2 ≤ Q :=
      hsq.sum_le_tsum _ (fun k _ => sq_nonneg _)
    have h5 : (ℓ + u) * ∑ k ∈ Finset.range T, S.η (k + 1) * ‖S.r ζ (k + 1)‖ ≤ (ℓ + u) * A :=
      mul_le_mul_of_nonneg_left h3 (by linarith)
    have h6 : L * u ^ 2 / 2 * ∑ k ∈ Finset.range T, S.η (k + 1) ^ 2 ≤ L * u ^ 2 / 2 * Q :=
      mul_le_mul_of_nonneg_left h4 (by positivity)
    linarith
  refine ⟨RA, fun t ht => (step t ht).2, ?_, ?_⟩
  · -- summability of the psi-energy
    have hpsi : Summable (fun t : ℕ => S.η (t + 1) * psi S.ε ‖S.g ζ (t + 1)‖) := by
      refine summable_of_sum_range_le (c := (S.F S.W₁ - Finf + (ℓ + u) * A
        + L * u ^ 2 / 2 * Q) / ℓ) hpsinn ?_
      intro T
      rw [le_div_iff₀ hℓ]
      have h1 := tele T
      have h3 : ∑ k ∈ Finset.range T, S.η (k + 1) * ‖S.r ζ (k + 1)‖ ≤ A :=
        hr.sum_le_tsum _ (fun k _ => hrnn k)
      have h4 : ∑ k ∈ Finset.range T, S.η (k + 1) ^ 2 ≤ Q :=
        hsq.sum_le_tsum _ (fun k _ => sq_nonneg _)
      have h5 : (ℓ + u) * ∑ k ∈ Finset.range T, S.η (k + 1) * ‖S.r ζ (k + 1)‖ ≤ (ℓ + u) * A :=
        mul_le_mul_of_nonneg_left h3 (by linarith)
      have h6 : L * u ^ 2 / 2 * ∑ k ∈ Finset.range T, S.η (k + 1) ^ 2 ≤ L * u ^ 2 / 2 * Q :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
      have h7 := hFinf (S.W ζ (T + 1))
      linarith
    exact hpsi
  · have hpsi : Summable (fun t : ℕ => S.η (t + 1) * psi S.ε ‖S.g ζ (t + 1)‖) := by
      refine summable_of_sum_range_le (c := (S.F S.W₁ - Finf + (ℓ + u) * A
        + L * u ^ 2 / 2 * Q) / ℓ) hpsinn ?_
      intro T
      rw [le_div_iff₀ hℓ]
      have h1 := tele T
      have h3 : ∑ k ∈ Finset.range T, S.η (k + 1) * ‖S.r ζ (k + 1)‖ ≤ A :=
        hr.sum_le_tsum _ (fun k _ => hrnn k)
      have h4 : ∑ k ∈ Finset.range T, S.η (k + 1) ^ 2 ≤ Q :=
        hsq.sum_le_tsum _ (fun k _ => sq_nonneg _)
      have h5 : (ℓ + u) * ∑ k ∈ Finset.range T, S.η (k + 1) * ‖S.r ζ (k + 1)‖ ≤ (ℓ + u) * A :=
        mul_le_mul_of_nonneg_left h3 (by linarith)
      have h6 : L * u ^ 2 / 2 * ∑ k ∈ Finset.range T, S.η (k + 1) ^ 2 ≤ L * u ^ 2 / 2 * Q :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
      have h7 := hFinf (S.W ζ (T + 1))
      linarith
    set R := S.F S.W₁ - Finf + (ℓ + u) * A + L * u ^ 2 / 2 * Q
    set K := Real.sqrt (2 * L * R)
    have hgb : ∀ t : ℕ, ‖S.g ζ (t + 1)‖ ≤ K := by
      intro t
      have h1 := lemma_a_1 S.F L Finf hF' (S.W ζ (t + 1))
      have h2 := RA (t + 1) (by omega)
      have h3 : ‖S.g ζ (t + 1)‖ ^ 2 ≤ 2 * L * R := by
        have : 2 * L * (S.F (S.W ζ (t + 1)) - Finf) ≤ 2 * L * R :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
        unfold Muon.g; linarith
      exact Real.le_sqrt_of_sq_le h3
    refine Summable.of_nonneg_of_le (fun t => mul_nonneg (hadm (t + 1) (by omega)).1.le
      (sq_nonneg _)) (fun t => ?_) (hpsi.mul_left (K + S.ε))
    rw [sq_eq_psi S.ε _ hε (norm_nonneg _)]
    have hη := (hadm (t + 1) (by omega)).1.le
    have hp := psi_nonneg S.ε ‖S.g ζ (t + 1)‖ hε (norm_nonneg _)
    have := hgb t
    have : (‖S.g ζ (t + 1)‖ + S.ε) * (S.η (t + 1) * psi S.ε ‖S.g ζ (t + 1)‖) ≤
        (K + S.ε) * (S.η (t + 1) * psi S.ε ‖S.g ζ (t + 1)‖) :=
      mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hη hp)
    linarith [show S.η (t + 1) * ((‖S.g ζ (t + 1)‖ + S.ε) * psi S.ε ‖S.g ζ (t + 1)‖) =
      (‖S.g ζ (t + 1)‖ + S.ε) * (S.η (t + 1) * psi S.ε ‖S.g ζ (t + 1)‖) by ring]
