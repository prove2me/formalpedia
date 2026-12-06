-- Prove2me | solution 1 for ParetoIneff.lemma_2
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T00:12:58.296351+00:00
-- url     : https://prove2.me/submissions/6a29a86a-02a1-470a-929b-99c9fa0a42d4

import Mathlib
import Definitions.hex_f2.hex_e0.Def_ParetoIneff_Mech_Q
import Definitions.hex_b9.hex_c2.Def_ParetoIneff_SP

open NNReal ParetoIneff

/-- Single-task core: at an equilibrium of a second-price component, the winner's true cost is at
most `α` times the smallest true cost. -/
theorem paretoIneff_lemma_2_core {n : ℕ} (hn : 2 ≤ n) (α : ℝ) (hα : 1 ≤ α)
    (σ : (Fin n → ℝ≥0) → Fin n) (hσ : ∀ (v : Fin n → ℝ≥0) (i : Fin n), v (σ v) ≤ v i)
    (w v : Fin n → ℝ≥0)
    (heq : ∀ (i : Fin n) (b : ℝ≥0),
      (((SPComp α σ).pay (Function.update v i b) i : ℝ) -
          if σ (Function.update v i b) = i then (w i : ℝ) else 0) ≤
        ((SPComp α σ).pay v i : ℝ) - if σ v = i then (w i : ℝ) else 0) :
    (w (σ v) : ℝ) ≤ α * ((⨅ i, w i : ℝ≥0) : ℝ) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hαc : ((α.toNNReal : ℝ≥0) : ℝ) = α := Real.coe_toNNReal α (by linarith)
  have hα1 : (1 : ℝ≥0) ≤ α.toNNReal := by
    rw [← NNReal.coe_le_coe, hαc]; simpa using hα
  set ι := σ v with hι
  set a := v ι with ha
  have hinf : (⨅ i, v i) = a := le_antisymm (ciInf_le (Finite.bddBelow_range _) ι)
    (le_ciInf fun i => hσ v i)
  -- Step A: the winner is paid at least its true cost.
  obtain ⟨ι', hι'⟩ : ∃ ι' : Fin n, ι' ≠ ι := by
    by_cases h : ι = ⟨0, by omega⟩
    · exact ⟨⟨1, by omega⟩, by rw [h]; simp [Fin.ext_iff]⟩
    · exact ⟨⟨0, by omega⟩, fun e => h e.symm⟩
  have hA := heq ι (v ι' + 1)
  have hne1 : σ (Function.update v ι (v ι' + 1)) ≠ ι := by
    intro e
    have := hσ (Function.update v ι (v ι' + 1)) ι'
    rw [e, Function.update_self, Function.update_of_ne hι'] at this
    exact absurd this (by simp)
  have hpay1 : (SPComp α σ).pay (Function.update v ι (v ι' + 1)) ι = 0 := by
    simp only [SPComp]; rw [if_neg (Ne.symm hne1)]
  rw [hpay1, if_neg hne1] at hA
  have hP : (SPComp α σ).pay v ι =
      min (⨅ i' : {i' : Fin n // i' ≠ σ v}, v i') (α.toNNReal * ⨅ i', v i') := by
    simp only [SPComp]; rw [if_pos rfl]
  rw [if_pos rfl, hP] at hA
  have hwι : w ι ≤ α.toNNReal * a := by
    have h1 : (w ι : ℝ) ≤ (min (⨅ i' : {i' : Fin n // i' ≠ σ v}, v i') (α.toNNReal * ⨅ i', v i')
      : ℝ≥0) := by push_cast at hA ⊢; linarith
    rw [NNReal.coe_le_coe, hinf] at h1
    exact h1.trans (min_le_right _ _)
  -- Step B: a cheaper machine would undercut the winner.
  obtain ⟨k, hk⟩ := exists_eq_ciInf_of_finite (f := w)
  rw [← hk]
  by_contra hcon
  push Not at hcon
  have hlt : α.toNNReal * w k < w ι := by
    rw [← NNReal.coe_lt_coe]; push_cast; rw [hαc]; exact hcon
  have hka : w k < a := by
    by_contra h; push Not at h
    exact absurd (hwι.trans (by gcongr)) (not_le.mpr hlt)
  have hkι : k ≠ ι := by
    intro e; rw [e] at hlt
    exact absurd (le_mul_of_one_le_left (by positivity) hα1) (not_le.mpr hlt)
  set b := (w k + a) / 2 with hb
  have hb1 : w k < b := by rw [hb]; apply lt_div_iff₀ (by norm_num) |>.mpr; linarith
  have hb2 : b < a := by rw [hb]; apply div_lt_iff₀ (by norm_num) |>.mpr; linarith
  have hB := heq k b
  set v2 := Function.update v k b with hv2
  have hge : ∀ i, i ≠ k → a ≤ v2 i := by
    intro i hi; rw [hv2, Function.update_of_ne hi, ha, hι]; exact hσ v i
  have hσ2 : σ v2 = k := by
    by_contra e
    have := hσ v2 k
    rw [hv2, Function.update_self] at this
    exact absurd ((hge _ e).trans this) (not_le.mpr hb2)
  have hmin2 : b ≤ ⨅ i, v2 i := le_ciInf fun i => by
    by_cases hi : i = k
    · rw [hi, hv2, Function.update_self]
    · exact hb2.le.trans (hge i hi)
  have hpay2 : b ≤ (SPComp α σ).pay v2 k := by
    simp only [SPComp]; rw [if_pos hσ2.symm]
    refine le_min ?_ ?_
    · have : Nonempty {i' : Fin n // i' ≠ σ v2} := ⟨⟨ι, by rw [hσ2]; exact Ne.symm hkι⟩⟩
      exact le_ciInf fun i' => hb2.le.trans (hge i' (by rw [← hσ2]; exact i'.2))
    · exact hmin2.trans (le_mul_of_one_le_left (by positivity) hα1)
  have hpay0 : (SPComp α σ).pay v k = 0 := by
    simp only [SPComp]; rw [if_neg hkι]
  rw [hσ2, if_pos rfl, hpay0, if_neg (Ne.symm hkι)] at hB
  push_cast at hB
  have : (b : ℝ) ≤ ((SPComp α σ).pay v2 k : ℝ) := by exact_mod_cast hpay2
  have : (w k : ℝ) < b := by exact_mod_cast hb1
  linarith

theorem solution {n : ℕ} (hn : 2 ≤ n) (α : ℝ) (hα : 1 ≤ α) (τ : TieRule n) (m : ℕ)
    (t s : Fin n → Fin m → ℝ≥0) (hs : s ∈ (SP α τ).Q m t) (j : Fin m) :
    (t ((SP α τ).alloc m s j) j : ℝ) ≤ α * ((⨅ i, t i j : ℝ≥0) : ℝ) := by
  -- Utility splits over tasks.
  set u : (Fin n → Fin m → ℝ≥0) → Fin n → Fin m → ℝ := fun s i j' =>
    ((SPComp α (τ.pick m j')).pay (col s j') i : ℝ) -
      if τ.pick m j' (col s j') = i then (t i j' : ℝ) else 0 with hu
  have hsplit : ∀ s i, (SP α τ).utility m t s i = ∑ j', u s i j' := by
    intro s i
    simp only [Mech.utility, MatousekLP.Scheduling.load, costMatrix, Finset.sum_filter]
    simp only [SP, hu, Finset.sum_sub_distrib]
    push_cast
    congr 1
  have hcol : ∀ i b, col (Function.update s i (Function.update (s i) j b)) j =
      Function.update (col s j) i b := by
    intro i b; funext i'
    by_cases h : i' = i
    · subst h; simp [col]
    · simp [col, Function.update_of_ne h]
  have hcol' : ∀ i b j', j' ≠ j →
      col (Function.update s i (Function.update (s i) j b)) j' = col s j' := by
    intro i b j' hj; funext i'
    by_cases h : i' = i
    · subst h; simp [col, Function.update_of_ne hj]
    · simp [col, Function.update_of_ne h]
  apply paretoIneff_lemma_2_core hn α hα (τ.pick m j) (τ.pick_min m j) (col t j) (col s j)
  intro i b
  have h := hs i (Function.update (s i) j b)
  rw [hsplit, hsplit, ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at h
  have hrest : ∑ j' ∈ Finset.univ.erase j, u (Function.update s i (Function.update (s i) j b)) i j'
      = ∑ j' ∈ Finset.univ.erase j, u s i j' := by
    apply Finset.sum_congr rfl
    intro j' hj'
    simp only [hu, hcol' i b j' (Finset.ne_of_mem_erase hj')]
  rw [hrest] at h
  have h2 : u (Function.update s i (Function.update (s i) j b)) i j ≤ u s i j := by linarith
  simpa only [hu, hcol, col] using h2
