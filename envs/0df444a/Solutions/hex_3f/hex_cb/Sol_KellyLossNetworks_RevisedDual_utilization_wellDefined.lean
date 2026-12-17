-- Prove2me | solution 1 for KellyLossNetworks.RevisedDual.utilization_wellDefined
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-07T09:58:27.628483+00:00
-- url     : https://prove2.me/submissions/47fc2a7b-83d7-4fe4-81b6-f0cae7c68c66

import Mathlib
import Definitions.hex_44.hex_02.Def_KellyStochasticNetworks_Erlang
import Definitions.hex_87.hex_39.Def_KellyLossNetworks_RevisedDual_Problem
import Theorems.hex_19.hex_80.Thm_KellyStochasticNetworks_erlang_strictMono

namespace UtilWellDefAux

open KellyStochasticNetworks

/-- The partial exponential sum `∑_{j < m} ν^j / j!`. -/
noncomputable def S (m : ℕ) (ν : ℝ) : ℝ := ∑ j ∈ Finset.range m, ν ^ j / (Nat.factorial j : ℝ)

theorem S_ge_one (m : ℕ) (ν : ℝ) (hν : 0 ≤ ν) : 1 ≤ S (m + 1) ν := by
  unfold S
  rw [Finset.sum_range_succ']
  have : 0 ≤ ∑ j ∈ Finset.range m, ν ^ (j + 1) / (Nat.factorial (j + 1) : ℝ) :=
    Finset.sum_nonneg fun j _ => by positivity
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
  linarith

theorem one_sub_erlang (n : ℕ) (ν : ℝ) (hν : 0 ≤ ν) :
    1 - erlang ν (n + 1) = S (n + 1) ν / S (n + 2) ν := by
  have hD : 0 < S (n + 2) ν := by have := S_ge_one (n + 1) ν hν; linarith
  have hsplit : S (n + 2) ν = S (n + 1) ν + ν ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) := by
    unfold S; rw [Finset.sum_range_succ]
  unfold erlang
  change 1 - ν ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) / S (n + 2) ν = _
  rw [eq_div_iff hD.ne', sub_mul, div_mul_cancel₀ _ hD.ne', hsplit]
  ring

theorem one_sub_erlang_pos (n : ℕ) (ν : ℝ) (hν : 0 ≤ ν) : 0 < 1 - erlang ν (n + 1) := by
  rw [one_sub_erlang n ν hν]
  have := S_ge_one n ν hν
  have := S_ge_one (n + 1) ν hν
  apply div_pos <;> linarith

theorem erlang_zero (n : ℕ) : erlang 0 (n + 1) = 0 := by
  simp [erlang]

theorem erlang_pos (n : ℕ) (ν : ℝ) (hν : 0 < ν) : 0 < erlang ν (n + 1) := by
  unfold erlang
  have h1 := S_ge_one (n + 1) ν hν.le
  unfold S at h1
  apply div_pos (by positivity) (by linarith)

theorem erlang_lt_one (n : ℕ) (ν : ℝ) (hν : 0 ≤ ν) : erlang ν (n + 1) < 1 := by
  have := one_sub_erlang_pos n ν hν; linarith

/-- Upper bound `1 - E(ν, n+1) ≤ (n+1) (n+1)! / ν` for `ν ≥ 1`. -/
theorem one_sub_erlang_le (n : ℕ) (ν : ℝ) (hν : 1 ≤ ν) :
    1 - erlang ν (n + 1) ≤ (n + 1) * (Nat.factorial (n + 1) : ℝ) / ν := by
  have hν0 : 0 < ν := by linarith
  rw [one_sub_erlang n ν hν0.le]
  have hF : (0 : ℝ) < (Nat.factorial (n + 1) : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hSn : S (n + 1) ν ≤ (n + 1) * ν ^ n := by
    unfold S
    have : ∀ j ∈ Finset.range (n + 1), ν ^ j / (Nat.factorial j : ℝ) ≤ ν ^ n := by
      intro j hj
      have hj' : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hfj : (1 : ℝ) ≤ (Nat.factorial j : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero j)
      calc ν ^ j / (Nat.factorial j : ℝ) ≤ ν ^ j := div_le_self (by positivity) hfj
        _ ≤ ν ^ n := pow_le_pow_right₀ hν hj'
    calc ∑ j ∈ Finset.range (n + 1), ν ^ j / (Nat.factorial j : ℝ)
        ≤ ∑ _j ∈ Finset.range (n + 1), ν ^ n := Finset.sum_le_sum this
      _ = (n + 1) * ν ^ n := by simp
  have hSn0 : 0 ≤ S (n + 1) ν := by have := S_ge_one n ν hν0.le; linarith
  have hsplit : S (n + 2) ν = S (n + 1) ν + ν ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) := by
    unfold S; rw [Finset.sum_range_succ]
  have hDge : ν ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) ≤ S (n + 2) ν := by
    rw [hsplit]; linarith
  have hN : 0 < ν ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) := by positivity
  calc S (n + 1) ν / S (n + 2) ν ≤ S (n + 1) ν / (ν ^ (n + 1) / (Nat.factorial (n + 1) : ℝ)) :=
        div_le_div_of_nonneg_left hSn0 hN hDge
    _ ≤ (n + 1) * ν ^ n / (ν ^ (n + 1) / (Nat.factorial (n + 1) : ℝ)) :=
        div_le_div_of_nonneg_right hSn hN.le
    _ = (n + 1) * (Nat.factorial (n + 1) : ℝ) / ν := by
        field_simp
        ring

theorem erlang_continuousOn (n : ℕ) : ContinuousOn (fun ν => erlang ν (n + 1)) (Set.Ici 0) := by
  have h : ∀ ν ∈ Set.Ici (0 : ℝ), erlang ν (n + 1) = ν ^ (n + 1) / (Nat.factorial (n + 1) : ℝ) / S (n + 2) ν :=
    fun ν _ => rfl
  apply ContinuousOn.congr _ h
  apply ContinuousOn.div (by fun_prop)
  · unfold S; fun_prop
  · intro ν hν
    have := S_ge_one (n + 1) ν hν
    linarith

end UtilWellDefAux

open UtilWellDefAux KellyStochasticNetworks KellyLossNetworks.RevisedDual in
theorem solution (C : ℕ) (hC : 1 ≤ C) :
    StrictMonoOn (fun ν : ℝ => -Real.log (1 - KellyStochasticNetworks.erlang ν C)) (Set.Ici 0) ∧
    ContinuousOn (fun ν : ℝ => -Real.log (1 - KellyStochasticNetworks.erlang ν C)) (Set.Ici 0) ∧
    Set.BijOn (fun ν : ℝ => -Real.log (1 - KellyStochasticNetworks.erlang ν C))
      (Set.Ici 0) (Set.Ici 0) ∧
    (∀ ν : ℝ, 0 ≤ ν →
      U (-Real.log (1 - KellyStochasticNetworks.erlang ν C)) C
        = ν * (1 - KellyStochasticNetworks.erlang ν C)) ∧
    (∀ y : ℝ, 0 ≤ y → 0 ≤ U y C) := by
  obtain ⟨n, rfl⟩ : ∃ n, C = n + 1 := ⟨C - 1, by omega⟩
  set E : ℝ → ℝ := fun ν => erlang ν (n + 1) with hE
  set f : ℝ → ℝ := fun ν => -Real.log (1 - E ν) with hf
  set g : ℝ → ℝ := fun ν => ν * (1 - E ν) with hg
  obtain ⟨hEm, hgm⟩ := erlang_strictMono n
  -- strict monotonicity on [0, ∞)
  have hEmono : StrictMonoOn E (Set.Ici 0) := by
    intro a ha b hb hab
    have ha0 : (0 : ℝ) ≤ a := ha
    rcases ha0.eq_or_lt with h | h
    · subst h
      show erlang 0 (n + 1) < erlang b (n + 1)
      rw [erlang_zero]; exact erlang_pos n b hab
    · exact hEm h (show (0 : ℝ) < b by linarith) hab
  have hgmono : StrictMonoOn g (Set.Ici 0) := by
    intro a ha b hb hab
    have ha0 : (0 : ℝ) ≤ a := ha
    rcases ha0.eq_or_lt with h | h
    · subst h
      show 0 * (1 - erlang 0 (n + 1)) < b * (1 - erlang b (n + 1))
      have := one_sub_erlang_pos n b (by linarith)
      rw [zero_mul]; exact mul_pos hab this
    · exact hgm h (show (0 : ℝ) < b by linarith) hab
  have hfmono : StrictMonoOn f (Set.Ici 0) := by
    intro a ha b hb hab
    have h1 := hEmono ha hb hab
    have hpb := one_sub_erlang_pos n b hb
    simp only [hf]
    have : Real.log (1 - E b) < Real.log (1 - E a) :=
      Real.log_lt_log hpb (by simp only [hE] at h1 ⊢; linarith)
    linarith
  have hfcont : ContinuousOn f (Set.Ici 0) := by
    apply ContinuousOn.neg
    apply ContinuousOn.log
    · exact continuousOn_const.sub (erlang_continuousOn n)
    · intro ν hν; exact (one_sub_erlang_pos n ν hν).ne'
  have hf0 : f 0 = 0 := by simp [hf, hE, erlang_zero]
  -- surjectivity onto [0, ∞)
  have hsurj : ∀ y : ℝ, 0 ≤ y → ∃ ν, 0 ≤ ν ∧ f ν = y := by
    intro y hy
    set K : ℝ := (n + 1) * (Nat.factorial (n + 1) : ℝ) with hK
    have hK1 : 1 ≤ K := by
      have : (1 : ℝ) ≤ (Nat.factorial (n + 1) : ℝ) := by
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
      have : (1 : ℝ) ≤ (n : ℝ) + 1 := by have := (Nat.cast_nonneg n : (0 : ℝ) ≤ n); linarith
      nlinarith
    set ν1 : ℝ := K * Real.exp y with hν1
    have hey : 1 ≤ Real.exp y := Real.one_le_exp hy
    have hν1ge : 1 ≤ ν1 := by nlinarith
    have hb := one_sub_erlang_le n ν1 hν1ge
    have hpos := one_sub_erlang_pos n ν1 (by linarith)
    have hle : 1 - E ν1 ≤ Real.exp (-y) := by
      have : K / ν1 = Real.exp (-y) := by
        rw [hν1, Real.exp_neg]; field_simp
      simp only [hE]; rw [← this]; exact hb
    have hfy : y ≤ f ν1 := by
      simp only [hf]
      have := Real.log_le_log hpos hle
      rw [Real.log_exp] at this
      linarith
    have hsub : Set.Icc 0 ν1 ⊆ Set.Ici 0 := fun x hx => hx.1
    obtain ⟨ν, hνI, hν⟩ := intermediate_value_Icc (by linarith) (hfcont.mono hsub)
      ⟨by rw [hf0]; exact hy, hfy⟩
    exact ⟨ν, hνI.1, hν⟩
  -- U on the image
  have hU : ∀ ν, 0 ≤ ν → U (f ν) (n + 1) = g ν := by
    intro ν hν
    have hex : ∃ μ : ℝ, 0 ≤ μ ∧ -Real.log (1 - erlang μ (n + 1)) = f ν := ⟨ν, hν, rfl⟩
    unfold U
    rw [dif_pos hex]
    have hspec := hex.choose_spec
    have heq : hex.choose = ν := hfmono.injOn hspec.1 hν hspec.2
    rw [heq]
  refine ⟨hfmono, hfcont, ⟨?_, hfmono.injOn, ?_⟩, hU, ?_⟩
  · intro ν hν
    show 0 ≤ f ν
    rcases (show (0:ℝ) ≤ ν from hν).eq_or_lt with h | h
    · rw [← h, hf0]
    · rw [← hf0]; exact (hfmono (Set.mem_Ici.mpr le_rfl) hν h).le
  · intro y hy
    obtain ⟨ν, hν, hfν⟩ := hsurj y hy
    exact ⟨ν, hν, hfν⟩
  · intro y hy
    obtain ⟨ν, hν, rfl⟩ := hsurj y hy
    rw [hU ν hν]
    exact mul_nonneg hν (one_sub_erlang_pos n ν hν).le
