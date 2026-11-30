-- Prove2me | solution 1 for AvramDividend.Classical.avram_locmoll_stopped_dividend_strategy_min
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T22:28:03.121164+00:00
-- url     : https://prove2.me/submissions/4267bd58-3d7b-427e-8659-cbbe9271814e

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Theorems.hex_0c.hex_4d.Thm_AvramDividend_Classical_adapted_leftContinuous_isStronglyProgressive
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false
/-- Freeze the dividend process using the finite stopped time. -/
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] (𝓕 : Filtration ℝ≥0 mΩ)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy 𝓕 D)
    (τ : Ω → ℝ≥0) (hτ : IsStoppingTime 𝓕.rightCont (fun ω => (τ ω : WithTop ℝ≥0))) :
    let E : ℝ≥0 → Ω → ℝ := fun t ω => D (min t (τ ω)) ω
    IsDividendStrategy 𝓕.rightCont E ∧
      (∀ ω t, t < τ ω → rightLimit E t ω = rightLimit D t ω) ∧
      (∀ ω t, τ ω ≤ t → rightLimit E t ω = D (τ ω) ω) := by
  intro E
  have hmono (ω : Ω) : Monotone (fun t => E t ω) :=
    fun _ _ h => hD.2.1 ω (min_le_min_right _ h)
  have hLeft (ω : Ω) (t : ℝ≥0) :
      ContinuousWithinAt (fun s => E s ω) (Iic t) t := by
    by_cases h : t ≤ τ ω
    · apply (hD.2.2.1 ω t).congr
      · intro s hs
        exact congrArg (fun u => D u ω) (min_eq_left (le_trans hs h))
      · exact congrArg (fun u => D u ω) (min_eq_left h)
    · have ht : τ ω < t := lt_of_not_ge h
      apply (continuousWithinAt_const (b := D (τ ω) ω)).congr_of_eventuallyEq
      · filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds ht)] with s hs
        exact congrArg (fun u => D u ω) (min_eq_right (le_of_lt hs))
      · exact congrArg (fun u => D u ω) (min_eq_right ht.le)
  have hAdapt : Adapted 𝓕.rightCont D := fun t =>
    (hD.2.2.2 t).mono (𝓕.le_rightCont t) le_rfl
  have hp := adapted_leftContinuous_isStronglyProgressive 𝓕.rightCont D
    hAdapt.stronglyAdapted hD.2.2.1
  have hE : Adapted 𝓕.rightCont E := by
    have hs := (hp.stronglyAdapted_stoppedProcess hτ).adapted
    have he : stoppedProcess D (fun ω => (τ ω : WithTop ℝ≥0)) = E := by
      funext t ω
      by_cases h : t ≤ τ ω
      · rw [stoppedProcess_eq_of_le (by exact_mod_cast h)]
        simp [E,min_eq_left h]
      · have ht : τ ω ≤ t := le_of_not_ge h
        rw [stoppedProcess_eq_of_ge (by exact_mod_cast ht)]
        rw [show (WithTop.untopA (↑(τ ω) : WithTop ℝ≥0)) = τ ω from rfl]
        simp [E,min_eq_right ht]
    rwa [he] at hs
  refine ⟨⟨fun ω => by simp [E,hD.1],hmono,hLeft,hE⟩,?_,?_⟩
  · intro ω t ht
    unfold rightLimit
    letI : Nonempty (Ioi t) := ⟨⟨t+1,lt_add_of_pos_right t zero_lt_one⟩⟩
    have hbD : BddBelow (range (fun s : Ioi t => D s ω)) := by
      refine ⟨D t ω,?_⟩
      rintro y ⟨s,rfl⟩
      exact hD.2.1 ω s.2.le
    have hbE : BddBelow (range (fun s : Ioi t => E s ω)) := by
      refine ⟨E t ω,?_⟩
      rintro y ⟨s,rfl⟩
      exact hmono ω s.2.le
    apply le_antisymm
    · apply le_ciInf
      intro s
      exact (ciInf_le hbE s).trans (hD.2.1 ω (min_le_left _ _))
    · apply le_ciInf
      intro s
      have hmin : t < min (s : ℝ≥0) (τ ω) := lt_min s.2 ht
      exact ciInf_le hbD (⟨min (s : ℝ≥0) (τ ω),hmin⟩ : Ioi t)
  · intro ω t ht
    unfold rightLimit
    have he : (fun s : Ioi t => E s ω) = fun _ => D (τ ω) ω := by
      funext s
      exact congrArg (fun u => D u ω) (min_eq_right (ht.trans s.2.le))
    rw [he]
    simp
