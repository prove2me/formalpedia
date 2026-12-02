-- Prove2me | solution 1 for PoWMining.Equilibrium.at_least_two_active
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:12:26.536213+00:00
-- url     : https://prove2.me/submissions/fb1b6602-7b16-44b7-b160-cd2919f9e473

import Mathlib
import Definitions.hex_5d.hex_18.Def_PoWMining_Equilibrium_Setting

open PoWMining.Equilibrium

theorem solution {N : ℕ} (P : Params N) (hP : P.Standing) (h : Fin N → ℝ)
    (hh : IsMiningEq P h) : 2 ≤ activeCount h := by
  rw [Params.Standing] at hP
  rcases hP with ⟨hN, hR, hγ, hc, _hmono⟩
  rw [IsMiningEq, CachonCoord.Proportional.IsNash] at hh
  rcases hh with ⟨hnonneg, hbest⟩

  by_contra hnot
  have hlt : activeCount h < 2 := Nat.lt_of_not_ge hnot
  have hcases : activeCount h = 0 ∨ activeCount h = 1 := by omega
  rcases hcases with h0 | h1

  · -- No active miners.
    have hcard0 : (active h).card = 0 := by
      simpa [activeCount] using h0
    have hA_empty : active h = ∅ := Finset.card_eq_zero.mp hcard0

    have hzero : ∀ j : Fin N, h j = 0 := by
      intro j
      apply le_antisymm
      · by_contra hle
        have hjpos : 0 < h j := lt_of_not_ge hle
        have hmem : j ∈ active h := by
          simp [active, hjpos]
        rw [hA_empty] at hmem
        simpa using hmem
      · exact hnonneg j

    let i : Fin N := ⟨0, by omega⟩

    let D : ℝ := P.c i + P.γ + 1
    let x : ℝ := min 1 (P.R / (2 * D))

    have hD_pos : 0 < D := by
      dsimp [D]
      nlinarith [hc i, hγ]

    have hx_pos : 0 < x := by
      dsimp [x]
      exact lt_min zero_lt_one (div_pos hR (mul_pos (by norm_num) hD_pos))

    have hx_nonneg : 0 ≤ x := le_of_lt hx_pos

    have hx_le_one : x ≤ 1 := by
      dsimp [x]
      exact min_le_left _ _

    have hx_le : x ≤ P.R / (2 * D) := by
      dsimp [x]
      exact min_le_right _ _

    have h2Dx : 2 * D * x ≤ P.R := by
      calc
        2 * D * x ≤ 2 * D * (P.R / (2 * D)) := by
          exact mul_le_mul_of_nonneg_left hx_le (by positivity)
        _ = P.R := by
          field_simp [hD_pos.ne']

    have hcx : P.c i * x ≤ P.R / 2 := by
      calc
        P.c i * x ≤ D * x := by
          exact mul_le_mul_of_nonneg_right (by dsimp [D]; linarith [hγ]) hx_nonneg
        _ ≤ P.R / 2 := by nlinarith [h2Dx]

    have hx_sq_le : x ^ 2 ≤ x := by
      nlinarith [mul_nonneg hx_nonneg (by linarith : 0 ≤ 1 - x)]

    have hg_x_sq : P.γ * x ^ 2 ≤ P.γ * x :=
      mul_le_mul_of_nonneg_left hx_sq_le hγ

    have hgx : P.γ * x ≤ P.R / 2 := by
      calc
        P.γ * x ≤ D * x := by
          exact mul_le_mul_of_nonneg_right (by dsimp [D]; linarith [hc i]) hx_nonneg
        _ ≤ P.R / 2 := by nlinarith [h2Dx]

    have hγterm : P.γ / 2 * x ^ 2 ≤ P.R / 4 := by
      nlinarith [hg_x_sq, hgx]

    have hsmp : P.c i * x + P.γ / 2 * x ^ 2 < P.R := by
      nlinarith [hcx, hγterm, hR]

    have hH0 : aggH h = 0 := by
      rw [aggH]
      exact Finset.sum_eq_zero (fun j _ => hzero j)

    have hHx : aggH (Function.update h i x) = x := by
      rw [aggH]
      apply Finset.sum_eq_single i
      · intro b _ hbi
        simp [Function.update, hbi, hzero b]
      · intro hi
        exact False.elim (hi (Finset.mem_univ i))

    have hcur : payoff P h i = 0 := by
      simp [payoff, hH0]

    have hupd : payoff P (Function.update h i x) i =
        P.R - P.c i * x - P.γ / 2 * x ^ 2 := by
      simp [payoff, hHx, hx_pos.ne', Function.update]

    have hupd_pos : 0 < payoff P (Function.update h i x) i := by
      rw [hupd]
      nlinarith [hsmp]

    have hbest_i := hbest i x hx_nonneg
    rw [hcur] at hbest_i
    linarith

  · -- Exactly one active miner.
    have hcard1 : (active h).card = 1 := by
      simpa [activeCount] using h1
    rcases Finset.card_eq_one.mp hcard1 with ⟨a, hA_singleton⟩

    have hactive_mem : a ∈ active h := by
      rw [hA_singleton]
      simp

    have hactive : 0 < h a := by
      simpa [active] using hactive_mem

    have hother : ∀ j, j ≠ a → h j = 0 := by
      intro j hja
      apply le_antisymm
      · by_contra hle
        have hjpos : 0 < h j := lt_of_not_ge hle
        have hmem : j ∈ active h := by
          simp [active, hjpos]
        rw [hA_singleton] at hmem
        have hja' : j = a := by
          simpa using hmem
        exact False.elim (hja hja')
      · exact hnonneg j

    let y : ℝ := h a / 2

    have hy_pos : 0 < y := by
      dsimp [y]
      positivity

    have hy_nonneg : 0 ≤ y := le_of_lt hy_pos

    have hy_lt : y < h a := by
      dsimp [y]
      linarith

    have hH_eq : aggH h = h a := by
      rw [aggH]
      apply Finset.sum_eq_single a
      · intro b _ hba
        exact hother b hba
      · intro ha
        exact False.elim (ha (Finset.mem_univ a))

    have hH_update : aggH (Function.update h a y) = y := by
      rw [aggH]
      calc
        (∑ j, Function.update h a y j) = Function.update h a y a := by
          apply Finset.sum_eq_single a
          · intro b _ hba
            simp [Function.update, hba, hother b hba]
          · intro ha
            exact False.elim (ha (Finset.mem_univ a))
        _ = y := Function.update_self a y h

    have hpay_cur : payoff P h a =
        P.R - P.c a * h a - P.γ / 2 * h a ^ 2 := by
      simp [payoff, hH_eq, hactive.ne']

    have hpay_upd : payoff P (Function.update h a y) a =
        P.R - P.c a * y - P.γ / 2 * y ^ 2 := by
      simp [payoff, hH_update, hy_pos.ne', Function.update]

    have hpay_lt : payoff P h a < payoff P (Function.update h a y) a := by
      rw [hpay_cur, hpay_upd]
      dsimp [y]
      nlinarith [mul_pos (hc a) hactive, mul_nonneg hγ (sq_nonneg (h a))]

    have hbest_a := hbest a y hy_nonneg
    linarith
