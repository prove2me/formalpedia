-- Prove2me | solution 1 for Kyprianou.Ch10.Exercise102Repair.actual_conditioned_escape
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T05:52:18.360778+00:00
-- url     : https://prove2.me/submissions/679f77bc-2351-4d9f-ab03-537a8e246f9f

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Definitions.hex_91.hex_92.Def_Kyprianou_Ch10_ConditioningRepairV2
import Theorems.hex_9d.hex_84.Thm_Kyprianou_Ch10_Bridges_levy_real_natural_history_is_increasing
import Theorems.hex_e7.hex_7c.Thm_Kyprianou_Ch10_Exercise102Repair_levy_density_measurable_natural_past
import Theorems.hex_ee.hex_7f.Thm_Kyprianou_Ch10_Exercise102Repair_unbounded_conditioned_density_escapes
import Theorems.hex_47.hex_5b.Thm_Kyprianou_Ch10_Exercise102Repair_right_open_observed_on_positive_rational
import Theorems.hex_27.hex_81.Thm_Kyprianou_Ch10_Exercise102Repair_right_continuous_rational_escape

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageDConditioning (levyNaturalPast levyDensity)
open Kyprianou.Ch10.StageDExercises (IsLevyConditioning)

theorem solution {Ω : Type} [m : MeasurableSpace Ω]
    (X : Levy.PositiveJumpPaths Ω) (hX : Levy.HasLevyLaw X)
    (x : Time) (hx : 0 < x)
    (C : Conditioning.CandidateLaw Ω) (hC : IsLevyConditioning X x C)
    (hQ : C.tilted univ ≤ 1)
    (hSafe : ∀ᵐ w ∂C.tilted, Levy.firstStrictNegative X.path w = ⊤)
    (hUnbounded : ∀ᵐ w ∂C.tilted, ∀ b : ℝ, ∃ t : ℝ, 0 ≤ t ∧ b < X.path (Real.toNNReal t) w) :
    ∀ᵐ w ∂C.tilted, Tendsto (fun t : Time => X.path t w) atTop atTop := by
  let I := {q : ℚ // 0 < q}
  let s (q : I) := Real.toNNReal (q.1 : ℝ)
  have hs0 (q : I) : 0 < s q := Real.toNNReal_pos.mpr (by exact_mod_cast q.2)
  have hs : Monotone s := fun i j h =>
    Real.toNNReal_mono (by exact_mod_cast (show i.1 ≤ j.1 from h))
  have hxR : 0 < (x : ℝ) := by exact_mod_cast hx
  let P := X.law (x : ℝ)
  let Q := C.tilted
  let past := fun q : I => levyNaturalPast X (s q)
  let D := fun q : I => levyDensity X x (s q)
  have hD (q : I) : Measurable[past q] (D q) :=
    Kyprianou.Ch10.Exercise102Repair.levy_density_measurable_natural_past X hX x (s q) (hs0 q)
  have hr (q : I) (B : Set Ω) (hB : MeasurableSet[past q] B) :
      Q B = ∫⁻ w in B, D q w ∂P :=
    hC.2.2 (s q) B (hs0 q) (by rwa [hC.2.1])
  have hForm (w : Ω) (hS : Levy.firstStrictNegative X.path w = ⊤) (q : I) :
      D q w = ENNReal.ofReal (X.path (s q) w / (x : ℝ)) := by
    simp [D,levyDensity,hS,ENNReal.coe_lt_top]
  have hU : ∀ᵐ w ∂Q, ∀ n : ℕ, ∃ q : I, (n : Mass) ≤ D q w := by
    filter_upwards [hSafe,hUnbounded] with w hwS hwU n
    obtain ⟨t,_,ht⟩ := hwU ((n : ℝ) * (x : ℝ))
    obtain ⟨q,hq,_,hqL⟩ := Kyprianou.Ch10.Exercise102Repair.right_open_observed_on_positive_rational
      (fun r : Time => X.path r w) (hX.1 w) (Real.toNNReal t)
      (Ioi ((n : ℝ) * (x : ℝ))) isOpen_Ioi ht
    let j : I := ⟨q,hq⟩
    refine ⟨j,?_⟩
    rw [hForm w hwS]
    simpa using ENNReal.ofReal_le_ofReal (le_div_iff₀ hxR |>.2
      (le_of_lt (show (n : ℝ)* (x : ℝ) < X.path (s j) w from hqL)))
  have hE := Kyprianou.Ch10.Exercise102Repair.unbounded_conditioned_density_escapes P Q past
    ((Kyprianou.Ch10.Bridges.levy_real_natural_history_is_increasing X).1.comp hs)
    (fun q => (Kyprianou.Ch10.Bridges.levy_real_natural_history_is_increasing X).2.1 (s q)) D hD hr hQ hU
  filter_upwards [hE,hSafe] with w hw hS
  have hRat (b : ℕ) : ∃ q : ℚ, 0 < q ∧ ∀ r : ℚ, q ≤ r →
      (b : ℝ) < X.path (Real.toNNReal (r : ℝ)) w / (x : ℝ) := by
    obtain ⟨q,hq⟩ := hw b
    refine ⟨q.1,q.2,fun r hqr => ?_⟩
    let j : I := ⟨r,q.2.trans_le hqr⟩
    have H := hq j (show q ≤ j from hqr)
    rw [hForm w hS] at H
    exact lt_of_not_ge (fun h => H.not_ge (ENNReal.ofReal_le_natCast.mpr h))
  have hh : Tendsto (fun t : Time => X.path t w / (x : ℝ)) atTop atTop :=
    Kyprianou.Ch10.Exercise102Repair.right_continuous_rational_escape _ (fun t => (hX.1 w t).div_const _) hRat
  apply tendsto_atTop.2
  intro b
  filter_upwards [tendsto_atTop.1 hh (b/(x : ℝ))] with t ht
  exact le_of_not_gt (fun h => (not_lt_of_ge ht) (div_lt_div_of_pos_right h hxR))
