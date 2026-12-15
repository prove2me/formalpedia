-- Prove2me | solution 1 for CascadeCC.lemma_4_stationary_optimum
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T04:41:53.943316+00:00
-- url     : https://prove2.me/submissions/15e16369-9423-47f1-97ee-026f78275130

import Mathlib
import Definitions.hex_d2.hex_a3.Def_CascadeCC_Analysis

open CascadeCC

namespace CascadeCCAux

variable {J : ℕ}

lemma arrival_zero (M : Instance J) (a : Fin J → ℝ) (h : 0 < J) :
    arrival M a ⟨0, h⟩ = M.lam := by
  unfold arrival
  have : (Finset.univ.filter (fun i : Fin J => i < ⟨0, h⟩)) = ∅ := by
    ext i; simp [Fin.lt_def]
  rw [this]; simp

lemma arrival_succ (M : Instance J) (a : Fin J → ℝ) (j : ℕ) (h : j + 1 < J) :
    arrival M a ⟨j + 1, h⟩ =
      arrival M a ⟨j, by omega⟩ * ((1 - a ⟨j, by omega⟩) * M.zeta ⟨j, by omega⟩) := by
  unfold arrival
  have : (Finset.univ.filter (fun i : Fin J => i < ⟨j + 1, h⟩)) =
      insert (⟨j, by omega⟩ : Fin J) (Finset.univ.filter (fun i : Fin J => i < ⟨j, by omega⟩)) := by
    ext i; simp [Fin.lt_def, Fin.ext_iff]; omega
  rw [this, Finset.prod_insert (by simp)]
  ring

lemma arrival_nonneg (M : Instance J) (a : Fin J → ℝ) (ha : ∀ j, a j ∈ Set.Icc 0 M.u) (j : Fin J) :
    0 ≤ arrival M a j := by
  unfold arrival
  apply mul_nonneg M.lam_mem.1
  apply Finset.prod_nonneg
  intro i _
  have := (ha i).2
  have := M.u_mem.2
  exact mul_nonneg (by linarith) (M.zeta_mem i).1.le

lemma price_nonneg (M : Instance J) (j : Fin J) {x : ℝ} (hx : x ∈ Set.Ioc 0 M.u) :
    0 ≤ M.price j x := by
  rcases eq_or_lt_of_le hx.2 with h | h
  · rw [h, M.price_u]
  · have := M.price_anti j hx ⟨M.u_mem.1, le_rfl⟩ h
    rw [M.price_u] at this; exact this.le

lemma r_concave (M : Instance J) (j : Fin J) : ConcaveOn ℝ (Set.Icc 0 M.u) (M.r j) := by
  refine ⟨convex_Icc _ _, ?_⟩
  -- star-shape fact
  have star : ∀ x ∈ Set.Ioc 0 M.u, ∀ t : ℝ, 0 ≤ t → t ≤ 1 → t * M.r j x ≤ M.r j (t * x) := by
    intro x hx t ht0 ht1
    rcases eq_or_lt_of_le ht0 with h | h
    · subst h; simp [Instance.r]
    rcases eq_or_lt_of_le ht1 with h1 | h1
    · subst h1; simp
    have hx' : t * x ∈ Set.Ioc 0 M.u := ⟨mul_pos h hx.1, by nlinarith [hx.1, hx.2]⟩
    have hlt : t * x < x := by nlinarith [hx.1]
    have := (M.price_anti j hx' hx hlt).le
    unfold Instance.r
    have : t * x * M.price j x ≤ t * x * M.price j (t * x) :=
      mul_le_mul_of_nonneg_left this (mul_pos h hx.1).le
    linarith
  have r0 : M.r j 0 = 0 := by simp [Instance.r]
  intro x hx y hy p q hp hq hpq
  rcases eq_or_lt_of_le hx.1 with hx0 | hx0
  · rcases eq_or_lt_of_le hy.1 with hy0 | hy0
    · rw [← hx0, ← hy0]; simp [r0]
    · rw [← hx0]
      simp only [smul_eq_mul, mul_zero, zero_add, r0]
      exact star y ⟨hy0, hy.2⟩ q hq (by linarith)
  · rcases eq_or_lt_of_le hy.1 with hy0 | hy0
    · rw [← hy0]
      simp only [smul_eq_mul, mul_zero, add_zero, r0]
      exact star x ⟨hx0, hx.2⟩ p hp (by linarith)
    · exact (M.concave j).concaveOn.2 ⟨hx0, hx.2⟩ ⟨hy0, hy.2⟩ hp hq hpq

/-- Weighted Jensen in perspective form. -/
lemma persp (M : Instance J) (j : Fin J) {N : ℕ} (σ α : Fin N → ℝ) (hσ : ∀ t, 0 ≤ σ t)
    (hα : ∀ t, α t ∈ Set.Icc 0 M.u) :
    ∑ t, σ t * M.r j (α t) ≤ (∑ t, σ t) * M.r j ((∑ t, σ t * α t) / ∑ t, σ t) := by
  rcases eq_or_lt_of_le (Finset.sum_nonneg (fun t _ => hσ t) : (0:ℝ) ≤ ∑ t, σ t) with h | h
  · have h0 : ∀ t, σ t = 0 := by
      intro t
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun t _ => hσ t)).1 h.symm t (Finset.mem_univ t)
    simp [h0]
  · have key := (r_concave M j).le_map_sum (t := Finset.univ) (w := fun t => σ t / ∑ t, σ t)
      (p := α) (fun t _ => div_nonneg (hσ t) h.le)
      (by rw [← Finset.sum_div]; exact div_self h.ne') (fun t _ => hα t)
    simp only [smul_eq_mul] at key
    have e1 : ∑ t, σ t / (∑ t, σ t) * M.r j (α t) = (∑ t, σ t * M.r j (α t)) / ∑ t, σ t := by
      rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro t _; ring
    have e2 : ∑ t, σ t / (∑ t, σ t) * α t = (∑ t, σ t * α t) / ∑ t, σ t := by
      rw [Finset.sum_div]; apply Finset.sum_congr rfl; intro t _; ring
    rw [e1, e2, div_le_iff₀ h] at key
    linarith

/-- The averaged stationary rates of a schedule. -/
noncomputable def avg (M : Instance J) {N : ℕ} (α : Fin N → Fin J → ℝ) (j : Fin J) : ℝ :=
  (∑ t, purchase M (α t) j) / ∑ t, arrival M (α t) j

lemma dom_core (M : Instance J) (N : ℕ) (hN : 0 < N) (α : Fin N → Fin J → ℝ)
    (hα : ∀ t j, α t j ∈ Set.Icc 0 M.u) :
    (∀ j, avg M α j ∈ Set.Icc 0 M.u) ∧
    (∀ j, (N : ℝ) * arrival M (avg M α) j = ∑ t, arrival M (α t) j) ∧
    (∀ j, (N : ℝ) * purchase M (avg M α) j = ∑ t, purchase M (α t) j) := by
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hS : ∀ j, 0 ≤ ∑ t, arrival M (α t) j :=
    fun j => Finset.sum_nonneg fun t _ => arrival_nonneg M _ (hα t) j
  have hV0 : ∀ j, 0 ≤ ∑ t, purchase M (α t) j :=
    fun j => Finset.sum_nonneg fun t _ => mul_nonneg (arrival_nonneg M _ (hα t) j) (hα t j).1
  have hVu : ∀ j, ∑ t, purchase M (α t) j ≤ M.u * ∑ t, arrival M (α t) j := by
    intro j
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro t _
    unfold purchase
    nlinarith [arrival_nonneg M _ (hα t) j, (hα t j).2]
  have hmem : ∀ j, avg M α j ∈ Set.Icc 0 M.u := by
    intro j
    unfold avg
    rcases eq_or_lt_of_le (hS j) with h | h
    · rw [← h]; simp [M.u_mem.1.le]
    · exact ⟨div_nonneg (hV0 j) h.le, by rw [div_le_iff₀ h]; exact hVu j⟩
  have harr : ∀ (j : ℕ) (h : j < J),
      (N : ℝ) * arrival M (avg M α) ⟨j, h⟩ = ∑ t, arrival M (α t) ⟨j, h⟩ := by
    intro j
    induction j with
    | zero =>
      intro h
      simp [arrival_zero]
    | succ j ih =>
      intro h
      have ih' := ih (by omega)
      rw [arrival_succ, ← mul_assoc, ih']
      simp_rw [arrival_succ]
      set jj : Fin J := ⟨j, by omega⟩
      have hSj := hS jj
      have e : ∑ t, arrival M (α t) jj * ((1 - α t jj) * M.zeta jj) =
          M.zeta jj * ((∑ t, arrival M (α t) jj) - ∑ t, purchase M (α t) jj) := by
        rw [← Finset.sum_sub_distrib, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro t _; unfold purchase; ring
      rw [e]
      unfold avg
      rcases eq_or_lt_of_le hSj with h0 | h0
      · have : ∑ t, purchase M (α t) jj = 0 := by
          have := hVu jj; have := hV0 jj; rw [← h0] at *; linarith
        rw [← h0, this]; simp
      · field_simp
  refine ⟨hmem, fun j => harr j.1 j.2, ?_⟩
  intro j
  have := harr j.1 j.2
  unfold purchase
  rw [← mul_assoc, this]
  unfold avg
  rcases eq_or_lt_of_le (hS j) with h0 | h0
  · have : ∑ t, purchase M (α t) j = 0 := by
      have := hVu j; have := hV0 j; rw [← h0] at *; linarith
    unfold purchase at this
    rw [← h0, this]; simp
  · unfold purchase; field_simp

lemma dom_obj (M : Instance J) (N : ℕ) (hN : 0 < N) (α : Fin N → Fin J → ℝ)
    (hα : ∀ t j, α t j ∈ Set.Icc 0 M.u) :
    detObjective M N α ≤ (N : ℝ) * statObjective M (avg M α) := by
  obtain ⟨_, h2, _⟩ := dom_core M N hN α hα
  unfold detObjective statObjective
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  rw [← mul_assoc, h2 j]
  have := persp M j (fun t => arrival M (α t) j) (fun t => α t j)
    (fun t => arrival_nonneg M _ (hα t) j) (fun t => hα t j)
  exact this


lemma dom (M : Instance J) (N : ℕ) (hN : 0 < N) (Y : Fin J → ℝ)
    (α : Fin N → Fin J → ℝ) (hα : Feasible M N Y α) :
    ∃ a : Fin J → ℝ, (∀ j, a j ∈ Set.Icc 0 M.u) ∧ (∀ j, (N : ℝ) * purchase M a j ≤ Y j) ∧
      detObjective M N α ≤ (N : ℝ) * statObjective M a := by
  obtain ⟨h1, _, h3⟩ := dom_core M N hN α hα.1
  exact ⟨avg M α, h1, fun j => by rw [h3 j]; exact hα.2 j, dom_obj M N hN α hα.1⟩

lemma arrival_cont (M : Instance J) (j : Fin J) : Continuous (fun a : Fin J → ℝ => arrival M a j) := by
  unfold arrival
  fun_prop

lemma purchase_cont (M : Instance J) (j : Fin J) : Continuous (fun a : Fin J → ℝ => purchase M a j) := by
  unfold purchase
  exact (arrival_cont M j).mul (continuous_apply j)

end CascadeCCAux

open CascadeCCAux in
theorem solution {J : ℕ} (M : Instance J)
    (hr : ∀ j, ContinuousOn (M.r j) (Set.Icc 0 M.u)) (T : ℕ) (hT : 0 < T) (y : Fin J → ℝ)
    (hy : ∀ j, 0 ≤ y j) : ∃ a : Fin J → ℝ, IsStationaryOptimal M T y a := by
  have hTR : (0 : ℝ) < T := by exact_mod_cast hT
  set K : Set (Fin J → ℝ) := Set.pi Set.univ (fun _ => Set.Icc 0 M.u) ∩
    ⋂ j, {a | (T : ℝ) * purchase M a j ≤ y j} with hK
  have hKc : IsCompact K := by
    apply (isCompact_univ_pi (fun _ => isCompact_Icc)).inter_right
    apply isClosed_iInter
    intro j
    exact isClosed_le (continuous_const.mul (purchase_cont M j)) continuous_const
  have hKne : K.Nonempty := by
    refine ⟨fun _ => 0, ?_, ?_⟩
    · intro j _; exact ⟨le_rfl, M.u_mem.1.le⟩
    · simp only [Set.mem_iInter, Set.mem_setOf_eq]
      intro j; simp [purchase, hy j]
  have hcont : ContinuousOn (statObjective M) K := by
    unfold statObjective
    apply continuousOn_finset_sum
    intro j _
    apply ContinuousOn.mul (arrival_cont M j).continuousOn
    apply (hr j).comp (continuous_apply j).continuousOn
    intro a ha
    exact ha.1 j (Set.mem_univ j)
  obtain ⟨a, haK, hmax⟩ := hKc.exists_isMaxOn hKne hcont
  refine ⟨a, fun j => haK.1 j (Set.mem_univ j), fun j => ?_, ?_⟩
  · have := haK.2; simp only [Set.mem_iInter, Set.mem_setOf_eq] at this; exact this j
  · intro α hα
    obtain ⟨b, hb1, hb2, hb3⟩ := dom M T hT y α hα
    have hbK : b ∈ K := ⟨fun j _ => hb1 j, by simp only [Set.mem_iInter, Set.mem_setOf_eq]; exact hb2⟩
    have := hmax hbK
    simp only [Set.mem_setOf_eq] at this
    nlinarith
