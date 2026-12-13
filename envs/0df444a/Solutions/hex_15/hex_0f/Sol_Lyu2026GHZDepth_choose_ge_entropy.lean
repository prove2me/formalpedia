-- Prove2me | solution 1 for Lyu2026GHZDepth.choose_ge_entropy
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T18:03:03.745856+00:00
-- url     : https://prove2.me/submissions/dfa043f2-9ff4-4c92-91df-f8232add7a4e

import Definitions.hex_76.hex_ac.Def_Lyu2026GHZDepth_Defs
import Mathlib
set_option autoImplicit false

namespace Lyu2026GHZDepth
open Finset

/-- `b k = C(N,k) g^k (N-g)^(N-k)`, the binomial terms scaled by `N^N`. -/
def bterm (N g k : ℕ) : ℕ := Nat.choose N k * g ^ k * (N - g) ^ (N - k)

theorem bterm_step (N g k : ℕ) (hk : k < N) :
    bterm N g (k + 1) * ((k + 1) * (N - g)) = bterm N g k * ((N - k) * g) := by
  unfold bterm
  have h1 := Nat.choose_succ_right_eq N k
  have h2 : N - k = (N - (k + 1)) + 1 := by omega
  rw [h2, pow_succ, pow_succ]
  have h3 : N - (k + 1) + 1 = N - k := by omega
  calc Nat.choose N (k + 1) * (g ^ k * g) * (N - g) ^ (N - (k + 1)) * ((k + 1) * (N - g))
      = (Nat.choose N (k + 1) * (k + 1)) * g ^ k * g * (N - g) ^ (N - (k + 1)) * (N - g) := by ring
    _ = (Nat.choose N k * (N - k)) * g ^ k * g * (N - g) ^ (N - (k + 1)) * (N - g) := by rw [h1]
    _ = Nat.choose N k * g ^ k * ((N - g) ^ (N - (k + 1)) * (N - g)) * ((N - (k + 1) + 1) * g) := by
        rw [h3]; ring

theorem bterm_up (N g k : ℕ) (hgN : g ≤ N) (hk : k + 1 ≤ g) : bterm N g k ≤ bterm N g (k + 1) := by
  rcases Nat.eq_or_lt_of_le hgN with h | h
  · subst h
    have : bterm g g k = 0 := by
      unfold bterm; simp [zero_pow (show g - k ≠ 0 by omega)]
    omega
  · have hpos : 0 < (k + 1) * (N - g) := Nat.mul_pos (by omega) (by omega)
    have hle : (k + 1) * (N - g) ≤ (N - k) * g := by
      have e1 : (N - k) * g = (N - g) * g + (g - k) * g := by
        rw [← add_mul]; congr 1; omega
      have e2 : (k + 1) * (N - g) ≤ g * (N - g) := Nat.mul_le_mul_right _ hk
      have e3 : (N - g) * g ≤ (N - k) * g := by rw [e1]; exact Nat.le_add_right _ _
      calc (k + 1) * (N - g) ≤ g * (N - g) := e2
        _ = (N - g) * g := by ring
        _ ≤ (N - k) * g := e3
    have := bterm_step N g k (by omega)
    have h4 : bterm N g k * ((k + 1) * (N - g)) ≤ bterm N g (k + 1) * ((k + 1) * (N - g)) := by
      rw [this]; exact Nat.mul_le_mul_left _ hle
    exact Nat.le_of_mul_le_mul_right h4 hpos

theorem bterm_down (N g k : ℕ) (hk1 : g ≤ k) (hk : k < N) : bterm N g (k + 1) ≤ bterm N g k := by
  rcases Nat.eq_zero_or_pos g with h | h
  · subst h
    have : bterm N 0 (k + 1) = 0 := by unfold bterm; simp
    omega
  · have hpos : 0 < (N - k) * g := Nat.mul_pos (by omega) h
    have hle : (N - k) * g ≤ (k + 1) * (N - g) := by
      have e1 : (N - k) * g ≤ (N - g) * g := Nat.mul_le_mul_right _ (by omega)
      have e2 : (N - g) * g ≤ (N - g) * (k + 1) := Nat.mul_le_mul_left _ (by omega)
      calc (N - k) * g ≤ (N - g) * (k + 1) := e1.trans e2
        _ = (k + 1) * (N - g) := by ring
    have := bterm_step N g k hk
    have h4 : bterm N g (k + 1) * ((N - k) * g) ≤ bterm N g k * ((N - k) * g) := by
      rw [← this]; exact Nat.mul_le_mul_left _ hle
    exact Nat.le_of_mul_le_mul_right h4 hpos

theorem bterm_climb (N g k : ℕ) (hgN : g ≤ N) : ∀ d, k + d ≤ g → bterm N g k ≤ bterm N g (k + d) := by
  intro d
  induction d with
  | zero => intro _; simp
  | succ d ih =>
    intro h
    exact (ih (by omega)).trans (bterm_up N g (k + d) hgN (by omega))

theorem bterm_descend (N g : ℕ) : ∀ d, g + d ≤ N → bterm N g (g + d) ≤ bterm N g g := by
  intro d
  induction d with
  | zero => intro _; simp
  | succ d ih =>
    intro h
    exact (bterm_down N g (g + d) (by omega) (by omega)).trans (ih (by omega))

theorem bterm_le_mode (N g k : ℕ) (hgN : g ≤ N) (hkN : k ≤ N) : bterm N g k ≤ bterm N g g := by
  rcases le_total k g with h | h
  · have := bterm_climb N g k hgN (g - k) (by omega)
    rwa [show k + (g - k) = g by omega] at this
  · have := bterm_descend N g (k - g) (by omega)
    rwa [show g + (k - g) = k by omega] at this

theorem sum_bterm (N g : ℕ) (hgN : g ≤ N) :
    ∑ k ∈ range (N + 1), bterm N g k = N ^ N := by
  have := (add_pow g (N - g) N).symm
  rw [show g + (N - g) = N by omega] at this
  rw [← this]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold bterm; simp only [Nat.cast_id]; ring


theorem two_rpow_nat_mul_logb (x : ℝ) (hx : 0 < x) (c : ℕ) :
    (2 : ℝ) ^ ((c : ℝ) * Real.logb 2 x) = x ^ c := by
  rw [mul_comm, Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hx,
    Real.rpow_natCast]

theorem entropy_identity (N g : ℕ) (hgN : g ≤ N) :
    (2 : ℝ) ^ ((N : ℝ) * binEntropy2 ((g : ℝ) / N)) * ((g : ℝ) ^ g * ((N - g : ℕ) : ℝ) ^ (N - g))
      = (N : ℝ) ^ N := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hgN
  rw [show g + m - g = m by omega]
  rcases Nat.eq_zero_or_pos g with hg | hg
  · subst hg; simp [binEntropy2]
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    have : (g : ℝ) ≠ 0 := by exact_mod_cast hg.ne'
    simp [binEntropy2, this]
  have hgR : (0 : ℝ) < g := by exact_mod_cast hg
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hNR : (0 : ℝ) < (g : ℝ) + m := by linarith
  have hp : ((g + m : ℕ) : ℝ) = (g : ℝ) + m := by push_cast; ring
  have h1 : 1 - (g : ℝ) / ((g : ℝ) + m) = (m : ℝ) / ((g : ℝ) + m) := by
    field_simp; ring
  have hH : ((g + m : ℕ) : ℝ) * binEntropy2 ((g : ℝ) / ((g + m : ℕ) : ℝ))
      = ((g + m : ℕ) : ℝ) * Real.logb 2 ((g : ℝ) + m) - (g : ℝ) * Real.logb 2 g
        - (m : ℝ) * Real.logb 2 m := by
    rw [hp, binEntropy2, h1, Real.logb_div hgR.ne' hNR.ne', Real.logb_div hmR.ne' hNR.ne']
    field_simp
    ring
  rw [hH, Real.rpow_sub (by norm_num), Real.rpow_sub (by norm_num),
    two_rpow_nat_mul_logb _ hNR, two_rpow_nat_mul_logb _ hgR, two_rpow_nat_mul_logb _ hmR, hp]
  field_simp


theorem bterm_cast (N g k : ℕ) :
    ((bterm N g k : ℕ) : ℝ) = (Nat.choose N k : ℝ) * (g : ℝ) ^ k * ((N - g : ℕ) : ℝ) ^ (N - k) := by
  simp only [bterm, Nat.cast_mul, Nat.cast_pow]

theorem weight_pos (N g : ℕ) : 0 < (g : ℝ) ^ g * ((N - g : ℕ) : ℝ) ^ (N - g) := by
  have h1 : 0 < (g : ℝ) ^ g := by
    rcases Nat.eq_zero_or_pos g with h | h
    · simp [h]
    · positivity
  have h2 : 0 < ((N - g : ℕ) : ℝ) ^ (N - g) := by
    rcases Nat.eq_zero_or_pos (N - g) with h | h
    · simp [h]
    · positivity
  exact mul_pos h1 h2

theorem nat_lower (N g : ℕ) (hgN : g ≤ N) : N ^ N ≤ (N + 1) * bterm N g g := by
  rw [← sum_bterm N g hgN]
  have := Finset.sum_le_card_nsmul (range (N + 1)) (fun k => bterm N g k) (bterm N g g)
    (fun k hk => bterm_le_mode N g k hgN (by simpa [Nat.lt_succ_iff] using hk))
  simpa [smul_eq_mul] using this

theorem nat_upper (N g : ℕ) (hg : 2 * g ≤ N) :
    (∑ s ∈ range (g + 1), Nat.choose N s) * (g ^ g * (N - g) ^ (N - g)) ≤ N ^ N := by
  rw [← sum_bterm N g (by omega), Finset.sum_mul]
  calc ∑ s ∈ range (g + 1), Nat.choose N s * (g ^ g * (N - g) ^ (N - g))
      ≤ ∑ s ∈ range (g + 1), bterm N g s := by
        refine Finset.sum_le_sum fun s hs => ?_
        have hs' : s ≤ g := by simpa [Nat.lt_succ_iff] using hs
        unfold bterm
        rw [mul_assoc]
        refine Nat.mul_le_mul_left _ ?_
        have e1 : g ^ g = g ^ s * g ^ (g - s) := by rw [← pow_add]; congr 1; omega
        have e2 : (N - g) ^ (N - s) = (N - g) ^ (N - g) * (N - g) ^ (g - s) := by
          rw [← pow_add]; congr 1; omega
        rw [e1, e2]
        have e3 : g ^ (g - s) ≤ (N - g) ^ (g - s) := Nat.pow_le_pow_left (by omega) _
        calc g ^ s * g ^ (g - s) * (N - g) ^ (N - g)
            = g ^ s * ((N - g) ^ (N - g) * g ^ (g - s)) := by ring
          _ ≤ g ^ s * ((N - g) ^ (N - g) * (N - g) ^ (g - s)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ e3)
    _ ≤ ∑ s ∈ range (N + 1), bterm N g s :=
        Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 (by omega))

theorem choose_ge_entropy_arch {N g : ℕ} (hgN : g ≤ N) :
    (2 : ℝ) ^ ((N : ℝ) * binEntropy2 ((g : ℝ) / N)) / (N + 1) ≤ Nat.choose N g := by
  have hW := weight_pos N g
  have hI := entropy_identity N g hgN
  have hL : ((N ^ N : ℕ) : ℝ) ≤ (((N + 1) * bterm N g g : ℕ) : ℝ) := by
    exact_mod_cast nat_lower N g hgN
  rw [Nat.cast_mul, bterm_cast, Nat.cast_pow] at hL
  rw [div_le_iff₀ (by positivity)]
  refine le_of_mul_le_mul_right ?_ hW
  rw [hI]
  push_cast at hL
  calc (N : ℝ) ^ N ≤ ((N : ℝ) + 1) * ((Nat.choose N g : ℝ) * (g : ℝ) ^ g * ((N - g : ℕ) : ℝ) ^ (N - g)) := hL
    _ = (Nat.choose N g : ℝ) * ((N : ℝ) + 1) * ((g : ℝ) ^ g * ((N - g : ℕ) : ℝ) ^ (N - g)) := by ring

end Lyu2026GHZDepth

open Finset

open Lyu2026GHZDepth in
theorem solution {N g : ℕ} (hgN : g ≤ N) :
    (2 : ℝ) ^ ((N : ℝ) * binEntropy2 ((g : ℝ) / N)) / (N + 1) ≤ Nat.choose N g :=
  Lyu2026GHZDepth.choose_ge_entropy_arch hgN
