-- Prove2me | solution 1 for RefractedLevy2010.Bridges.rationalSolutionExtension
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T11:40:22.36327+00:00
-- url     : https://prove2.me/submissions/99b7aa58-b88a-4cff-9442-d07074148dae

import Mathlib

open MeasureTheory Set Filter
open scoped Topology
noncomputable section

theorem solution (F : ℝ → ℝ) (V : ℚ → ℝ → ℝ) (hVm : ∀ r, Measurable (V r))
    (δ b : ℝ) (hδ : 0 ≤ δ)
    (heq : ∀ r : ℚ, ∀ t ≥ 0, V r t = (r : ℝ) + F t -
      δ * ∫ s in (0 : ℝ)..t, if b < V r s then (1 : ℝ) else 0)
    (hMon : ∀ t ≥ 0, Monotone (fun r : ℚ => V r t)) :
    ∀ x : ℝ, let U : ℝ → ℝ := fun t =>
        if 0 ≤ t then sSup {z | ∃ r : ℚ, (r : ℝ) < x ∧ V r t = z} else 0
      Measurable U ∧
        (∀ t ≥ 0, U t = x + F t - δ * ∫ s in (0 : ℝ)..t, if b < U s then (1 : ℝ) else 0) := by
  classical
  intro x
  let U : ℝ → ℝ := fun t =>
    if 0 ≤ t then sSup {z | ∃ r : ℚ, (r : ℝ) < x ∧ V r t = z} else 0
  obtain ⟨r,hR,hrlt,hrLim⟩ := Real.exists_seq_rat_strictMono_tendsto x
  let R (j : ℚ) (s : ℝ) : ℝ := if b < V j s then 1 else 0
  let Rt (s : ℝ) : ℝ := if b < U s then 1 else 0
  have hRMeas (j : ℚ) : Measurable (R j) :=
    measurable_const.ite (measurableSet_lt measurable_const (hVm j)) measurable_const
  have hRPos (j : ℚ) (s : ℝ) : 0 ≤ R j s := by dsimp [R]; split_ifs <;> norm_num
  have hR1 (j : ℚ) (s : ℝ) : R j s ≤ 1 := by dsimp [R]; split_ifs <;> norm_num
  have hB (t : ℝ) (ht : 0 ≤ t) :
      BddAbove {z | ∃ j : ℚ, (j : ℝ) < x ∧ V j t = z} := by
    refine ⟨x + F t,?_⟩
    rintro _ ⟨j,hjx,rfl⟩
    have hI := intervalIntegral.integral_nonneg (μ := volume) ht (fun s _ => hRPos j s)
    change 0 ≤ (∫ s in (0 : ℝ)..t, if b < V j s then (1 : ℝ) else 0) at hI
    rw [heq j t ht]
    linarith [mul_nonneg hδ hI]
  have hJ (t : ℝ) (ht : 0 ≤ t) (j : ℚ) (hj : (j : ℝ) < x) : V j t ≤ U t := by
    simp only [U,if_pos ht]
    exact le_csSup (hB t ht) ⟨j,hj,rfl⟩
  have hLim (t : ℝ) (ht : 0 ≤ t) : Tendsto (fun n => V (r n) t) atTop (𝓝 (U t)) := by
    have hmon : Monotone (fun n => V (r n) t) := (hMon t ht).comp hR.monotone
    have hBd : BddAbove (range fun n => V (r n) t) :=
      ⟨U t, by rintro _ ⟨n,rfl⟩; exact hJ t ht (r n) (hrlt n)⟩
    have he : (⨆ n, V (r n) t) = U t := by
      apply le_antisymm
      · exact ciSup_le fun n => hJ t ht (r n) (hrlt n)
      · rw [show U t = sSup {z | ∃ j : ℚ, (j : ℝ) < x ∧ V j t = z} by simp [U,ht]]
        have hne : ({z : ℝ | ∃ j : ℚ, (j : ℝ) < x ∧ V j t = z} : Set ℝ).Nonempty :=
          ⟨V (r 0) t,⟨r 0,hrlt 0,rfl⟩⟩
        apply csSup_le hne
        rintro _ ⟨j,hj,rfl⟩
        obtain ⟨n,hn⟩ := (hrLim.eventually (lt_mem_nhds hj)).exists
        have hjn : j ≤ r n := by exact_mod_cast (le_of_lt hn)
        exact ((hMon t ht) hjn).trans (le_ciSup hBd n)
    simpa only [he] using tendsto_atTop_ciSup hmon hBd
  have hUm : Measurable U := by
    let A (n : ℕ) (t : ℝ) := if 0 ≤ t then V (r n) t else 0
    apply measurable_of_tendsto_metrizable (f := A)
      (fun n => (hVm (r n)).ite measurableSet_Ici measurable_const)
    apply tendsto_pi_nhds.mpr
    intro t
    by_cases ht : 0 ≤ t
    · simpa only [A,if_pos ht] using hLim t ht
    · simpa only [A,U,if_neg ht] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  refine ⟨hUm,fun t ht => ?_⟩
  have hD : Tendsto (fun n => ∫ s in (0 : ℝ)..t, R (r n) s) atTop
      (𝓝 (∫ s in (0 : ℝ)..t, Rt s)) := by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence (bound := fun _ => (1 : ℝ))
    · exact Eventually.of_forall fun n => (hRMeas (r n)).aestronglyMeasurable
    · exact Eventually.of_forall fun n => Eventually.of_forall fun s _ => by
        simpa only [Real.norm_eq_abs,abs_of_nonneg (hRPos (r n) s)] using hR1 (r n) s
    · exact intervalIntegrable_const
    · rw [uIoc_of_le ht]
      refine Eventually.of_forall fun s hs => ?_
      by_cases hb : b < U s
      · have H := (hLim s hs.1.le).eventually (lt_mem_nhds hb)
        simpa only [Rt,if_pos hb] using
          (tendsto_const_nhds (x := (1 : ℝ))).congr' (H.mono fun n hn => (if_pos hn).symm)
      · have H (n : ℕ) : ¬ b < V (r n) s :=
          fun hn => hb (hn.trans_le (hJ s hs.1.le (r n) (hrlt n)))
        simpa only [R,Rt,if_neg hb,if_neg (H _)] using
          (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
  apply tendsto_nhds_unique (hLim t ht)
  exact ((hrLim.add_const (F t)).sub (hD.const_mul δ)).congr (fun n => (heq (r n) t ht).symm)
