-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.continuous_adapted_process_running_sup
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T12:29:43.275523+00:00
-- url     : https://prove2.me/submissions/6450cf33-7437-45d8-94a8-c184062f15e8

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Theorems.hex_4c.hex_df.Thm_AvramDividend_Classical_dense_timeSup_with_endpoint
import Mathlib.Topology.Order.Compact

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
open Kyprianou.Ch08

/-- The full closed-prefix maximum of a continuous adapted process is
continuous and adapted. Scaling the interval to [0,1] proves continuity. -/
theorem solution
    {Ω : Type} [mΩ : MeasurableSpace Ω]
    (F : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → ℝ)
    (hB : Adapted F B)
    (hCont : ∀ w, Continuous (fun t => B t w))
    (S : Set ℝ≥0) (hS : S.Countable) (hDense : Dense S) (h0 : (0 : ℝ≥0) ∈ S) :
    Adapted F (runningSup B) ∧ ∀ w, Continuous fun t => runningSup B t w := by
  have hSup (w : Ω) (t : ℝ≥0) :
      runningSup B t w = sSup ((fun u => B u w) '' Icc 0 t) := by
    unfold runningSup
    apply congrArg sSup
    ext y
    exact ⟨fun ⟨u, hu, hY⟩ => ⟨u, ⟨bot_le, hu⟩, hY.symm⟩,
      fun ⟨u, hu, hY⟩ => ⟨u, hu.2, hY.symm⟩⟩
  constructor
  · intro t
    let J := {u : ℝ≥0 // u ∈ S ∧ u ≤ t}
    haveI : Countable J := (hS.mono (by intro x hx; exact hx.1)).to_subtype
    have hEq (w : Ω) :
        runningSup B t w = max (⨆ u : J, B u.1 w) (B t w) := by
      have heq : ((fun u => B u w) '' Icc 0 t) =
          range (fun u : Icc (0 : ℝ≥0) t => B u.1 w) := by
        ext y
        exact ⟨fun ⟨u, hu, he⟩ => ⟨⟨u, hu⟩, he⟩,
          fun ⟨u, he⟩ => ⟨u.1, u.2, he⟩⟩
      have hb : BddAbove (range (fun u : Icc (0 : ℝ≥0) t => B u.1 w)) := by
        rw [← heq]
        exact ((isCompact_Icc (α := ℝ≥0) (a := 0) (b := t)).image (hCont w)).bddAbove
      have hf := AvramDividend.Classical.dense_timeSup_with_endpoint (fun u => B u w)
        (fun u => (hCont w).continuousWithinAt) S hDense h0 t hb
      rw [hSup, heq]
      exact hf
    have hm (u : J) : Measurable[F t] (B u.1) :=
      (hB u.1).mono (F.mono u.2.2) le_rfl
    have hmax : Measurable[F t] (fun w => max (⨆ u : J, B u.1 w) (B t w)) :=
      (Measurable.iSup hm).max (hB t)
    rw [funext hEq]
    exact hmax
  · intro w
    have hJoint : Continuous (fun p : ℝ≥0 × ℝ≥0 => B (p.1 * p.2) w) :=
      (hCont w).comp (continuous_fst.mul continuous_snd)
    have hh := (isCompact_Icc (α := ℝ≥0) (a := 0) (b := 1)).continuous_sSup
      (f := fun t u => B (t * u) w) hJoint
    refine hh.congr ?_
    intro t
    rw [hSup]
    apply congrArg sSup
    ext y
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨t * u, ⟨bot_le, (mul_le_mul_of_nonneg_left hu.2 bot_le).trans_eq (mul_one t)⟩, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      by_cases ht : t = 0
      · have hu0 : u = 0 := le_antisymm (ht ▸ hu.2) (bot_le)
        subst t
        subst u
        exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩
      · have htp : 0 < t := pos_iff_ne_zero.mpr ht
        refine ⟨u / t, ⟨bot_le, (div_le_iff₀ htp).2 (by simpa using hu.2)⟩, ?_⟩
        change B (t * (u / t)) w = B u w
        rw [mul_comm t, div_mul_cancel₀ _ ht]
