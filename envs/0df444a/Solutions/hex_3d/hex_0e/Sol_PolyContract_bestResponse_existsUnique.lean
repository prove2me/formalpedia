-- Prove2me | solution 1 for PolyContract.bestResponse_existsUnique
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T11:35:56.123718+00:00
-- url     : https://prove2.me/submissions/762f8777-58df-4b33-a192-d6cd6c60c2c9

import Mathlib
import Definitions.hex_08.hex_fc.Def_PolyContract_QuadInstance


open PolyContract PolyContract.QuadInstance

theorem solution {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (I : QuadInstance ι) (hI : I.Valid) (α : ℝ) (hα : 0 ≤ α) :
    (∃! x : ι → ℝ, I.IsBestResponse α x) ∧
      ∀ x : ι → ℝ, I.IsBestResponse α x → I.brReward α = I.reward x := by
  obtain ⟨⟨_, hf0, hmono⟩, _, hβ⟩ := hI
  set K := indepPoly I.f with hK
  have hclosed : IsClosed K := by
    have : K = (⋂ e, {x : ι → ℝ | 0 ≤ x e}) ∩ ⋂ S : Finset ι, {x | setSum x S ≤ I.f S} := by
      ext x; simp [K, indepPoly]
    rw [this]
    refine IsClosed.inter (isClosed_iInter fun e => ?_) (isClosed_iInter fun S => ?_)
    · exact isClosed_le continuous_const (continuous_apply e)
    · unfold setSum
      exact isClosed_le (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const
  have hsub : K ⊆ Set.Icc 0 (fun e => I.f {e}) := by
    intro x hx
    refine ⟨fun e => hx.1 e, fun e => ?_⟩
    have := hx.2 {e}
    simpa [setSum] using this
  have hcpt : IsCompact K := (isCompact_Icc).of_isClosed_subset hclosed hsub
  have h0 : (0 : ι → ℝ) ∈ K := by
    refine ⟨fun e => le_refl _, fun S => ?_⟩
    simp only [setSum, Pi.zero_apply, Finset.sum_const_zero]
    rw [← hf0]; exact hmono _ _ (Finset.empty_subset S)
  have hcont : Continuous (I.agentUtility α) := by
    unfold agentUtility reward cost
    fun_prop
  obtain ⟨x0, hx0K, hx0max⟩ := hcpt.exists_isMaxOn ⟨0, h0⟩ hcont.continuousOn
  have hBR0 : I.IsBestResponse α x0 := ⟨hx0K, fun y hy => hx0max hy⟩
  -- strict concavity at the midpoint
  have huniq : ∀ x y, I.IsBestResponse α x → I.IsBestResponse α y → x = y := by
    intro x y hx hy
    set z : ι → ℝ := fun e => (x e + y e) / 2
    have hz : z ∈ K := by
      refine ⟨fun e => by have := hx.1.1 e; have := hy.1.1 e; simp only [z]; linarith,
        fun S => ?_⟩
      have h1 := hx.1.2 S; have h2 := hy.1.2 S
      simp only [setSum, z, ← Finset.sum_div, Finset.sum_add_distrib] at h1 h2 ⊢
      linarith
    have hxy : I.agentUtility α y ≤ I.agentUtility α x := hx.2 y hy.1
    have hzx : I.agentUtility α z ≤ I.agentUtility α x := hx.2 z hz
    have hyx : I.agentUtility α x ≤ I.agentUtility α y := hy.2 x hx.1
    have hid : I.agentUtility α z - (I.agentUtility α x + I.agentUtility α y) / 2
        = ∑ e, I.β e * (x e - y e) ^ 2 / 8 := by
      have hterm : ∀ e, (α * (I.m e * z e) - I.β e * z e ^ 2 / 2) -
          ((α * (I.m e * x e) - I.β e * x e ^ 2 / 2) + (α * (I.m e * y e) - I.β e * y e ^ 2 / 2)) / 2
          = I.β e * (x e - y e) ^ 2 / 8 := fun e => by simp only [z]; ring
      rw [← Finset.sum_congr rfl fun e _ => hterm e]
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_div,
        ← Finset.mul_sum, agentUtility, reward, cost]
    have hnn : ∀ e, 0 ≤ I.β e * (x e - y e) ^ 2 / 8 := fun e =>
      div_nonneg (mul_nonneg (hβ e).le (sq_nonneg _)) (by norm_num)
    have hsum0 : ∑ e, I.β e * (x e - y e) ^ 2 / 8 = 0 := by
      apply le_antisymm _ (Finset.sum_nonneg fun e _ => hnn e)
      linarith
    funext e
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun e _ => hnn e)).1 hsum0 e (Finset.mem_univ e)
    have hb := (hβ e).ne'
    have : (x e - y e) ^ 2 = 0 := by
      rcases mul_eq_zero.1 ((div_eq_zero_iff).1 this |>.resolve_right (by norm_num)) with h | h
      · exact absurd h hb
      · exact h
    linarith [pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this]
  refine ⟨⟨x0, hBR0, fun y hy => huniq _ _ hy hBR0⟩, fun x hx => ?_⟩
  have : {x | I.IsBestResponse α x} = {x} := by
    ext y; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact ⟨fun hy => huniq _ _ hy hx, fun h => h ▸ hx⟩
  simp only [brReward, this, Set.image_singleton, csSup_singleton]
