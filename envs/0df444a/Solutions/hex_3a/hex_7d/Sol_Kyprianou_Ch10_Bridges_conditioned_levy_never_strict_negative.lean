-- Prove2me | solution 1 for Kyprianou.Ch10.Bridges.conditioned_levy_never_strict_negative
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T00:17:57.059794+00:00
-- url     : https://prove2.me/submissions/82de1c17-34be-4677-821b-5168175a05ef

import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2
import Theorems.hex_0b.hex_6d.Thm_Kyprianou_Ch10_Bridges_clean_prepassage_past_measurable
import Theorems.hex_9d.hex_84.Thm_Kyprianou_Ch10_Bridges_levy_real_natural_history_is_increasing

open MeasureTheory Set Filter
open scoped NNReal ENNReal
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (levyNaturalPast levyDensity)
set_option autoImplicit false

theorem solution
    {Ω : Type*} [m : MeasurableSpace Ω]
    (X : Levy.PositiveJumpPaths Ω) (hX : Levy.HasLevyLaw X) (x : Time)
    (Q : Measure Ω)
    (hD : ∀ (r : Time) (E : Set Ω), 0 < r → MeasurableSet[levyNaturalPast X r] E →
      Q E = ∫⁻ w in E, levyDensity X x r w ∂X.law (x : ℝ)) :
    ∀ᵐ w ∂Q, Levy.firstStrictNegative X.path w = ⊤ := by
  let τ := Levy.firstStrictNegative X.path
  let A := fun n : ℕ => {w | τ w < (((n : Time) + 1) : Mass)}
  have hA (n : ℕ) : MeasurableSet[levyNaturalPast X ((n : Time)+1)] (A n) := by
    have he : A n = {w | ∀ r : Time, r < ((n : Time)+1) → 0 ≤ X.path r w}ᶜ := by
      ext w
      change τ w < _ ↔ ¬ ∀ r : Time, r < ((n : Time)+1) → 0 ≤ X.path r w
      push_neg
      constructor
      · intro h
        obtain ⟨s,⟨hf,hs⟩,hr⟩ := sInf_lt_iff.mp
          (show sInf {t : Mass | t ≠ ⊤ ∧ X.path t.toNNReal w < 0} < (((n : Time)+1) : Mass) from h)
        have hr' : (s.toNNReal : Mass) < (((n : Time) + 1) : Mass) := by
          rw [ENNReal.coe_toNNReal hf]
          exact hr
        exact ⟨s.toNNReal, ENNReal.coe_lt_coe.mp hr', hs⟩
      · rintro ⟨s,hs,hn⟩
        apply sInf_lt_iff.mpr
        exact ⟨(s : Mass), ⟨ENNReal.coe_ne_top, by simpa using hn⟩, ENNReal.coe_lt_coe.mpr hs⟩
    rw [he]
    exact (Kyprianou.Ch10.Bridges.clean_prepassage_past_measurable X hX _).compl
  have hn (n : ℕ) : Q (A n) = 0 := by
    rw [hD _ _ (by positivity) (hA n)]
    have hAm := (Kyprianou.Ch10.Bridges.levy_real_natural_history_is_increasing X).2.1 _ _ (hA n)
    have he : levyDensity X x ((n : Time)+1) =ᵐ[(X.law (x : ℝ)).restrict (A n)] (fun _ => 0) := by
      filter_upwards [ae_restrict_mem (μ := X.law (x : ℝ)) hAm] with w hw
      have h : τ w < (((n : Time)+1) : Mass) := hw
      change (if (((n : Time) + 1) : Mass) < τ w then _ else 0) = 0
      rw [if_neg (not_lt_of_ge h.le)]
    rw [lintegral_congr_ae he, lintegral_zero]
  rw [ae_iff]
  have hU : {w | ¬ Levy.firstStrictNegative X.path w = ⊤} = ⋃ n, A n := by
    ext w
    constructor
    · intro hw
      obtain ⟨k,hk⟩ := ENNReal.exists_nat_gt (show τ w ≠ ⊤ from hw)
      exact mem_iUnion.mpr ⟨k, show τ w < (((k : Time)+1) : Mass) by
        simpa only [ENNReal.coe_add, ENNReal.coe_natCast, ENNReal.coe_one] using
          hk.trans_le (le_self_add : (k : Mass) ≤ k + 1)⟩
    · intro hw
      obtain ⟨k,hk⟩ := mem_iUnion.mp hw
      exact ne_top_of_lt (show τ w < (((k : Time)+1) : Mass) from hk)
  rw [hU, measure_iUnion_null_iff]
  exact hn
