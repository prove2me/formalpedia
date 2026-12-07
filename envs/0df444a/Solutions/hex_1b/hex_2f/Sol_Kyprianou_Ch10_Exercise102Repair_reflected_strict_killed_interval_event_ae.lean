-- Prove2me | solution 1 for Kyprianou.Ch10.Exercise102Repair.reflected_strict_killed_interval_event_ae
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T20:47:18.606911+00:00
-- url     : https://prove2.me/submissions/1b5356dc-764c-4a5c-9465-0e6471832e0a

import Definitions.hex_58.hex_e9.Def_Kyprianou_Ch10_Core03
import Definitions.hex_c8.hex_47.Def_Kyprianou_Ch08_StageCFoundation_B
import Mathlib.Tactic.Linarith
open MeasureTheory Filter Set
open scoped NNReal ENNReal
open Kyprianou.Ch10 Kyprianou.Ch08 Kyprianou.Ch08.StageB
open Kyprianou.Ch10.StageDExercises (firstAbove firstBelow)
set_option autoImplicit false

theorem solution {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) (X : Levy.PositiveJumpPaths Ω) (Z : Time → Ω → ℝ) (x a : ℝ)
    (hx : 0 ≤ x) (hZ : ∀ t w, Z t w = X.path 0 w - X.path t w)
    (hstart : ∀ᵐ w ∂P, X.path 0 w = x) (B : Set ℝ) (t : Time) :
    {w | (t : WithTop Time) <
        min (tauMinus (shifted Z (a-x)) 0 w) (tauPlus (shifted Z (a-x)) a w) ∧
        shifted Z (a-x) t w ∈ (fun y : ℝ => a-y) ⁻¹' B} =ᵐ[P]
      {w | (t : Mass) < min (Levy.firstStrictNegative X.path w) (firstAbove X a w) ∧
        X.path t w ∈ B} := by
  filter_upwards [hstart] with w hw
  have hshift (s : Time) : shifted Z (a-x) s w = a - X.path s w := by
    rw [shifted, hZ, hw]
    ring
  have hDown : tauMinus (shifted Z (a-x)) 0 w = (firstAbove X a w : WithTop Time) := by
    unfold tauMinus firstAbove
    change sInf (_ : Set (WithTop Time)) = sInf (_ : Set (WithTop Time))
    congr 1
    ext r
    constructor
    · rintro ⟨u, hu, rfl, hEntry⟩
      change ((u : Mass) ≠ ⊤ ∧ 0 < (u : Mass) ∧ a < X.path (u : Mass).toNNReal w)
      rw [ENNReal.toNNReal_coe, ENNReal.coe_pos]
      exact ⟨ENNReal.coe_ne_top, hu, by rw [hshift] at hEntry; linarith⟩
    · intro hr
      change (r : Mass) ≠ ⊤ ∧ 0 < (r : Mass) ∧ a < X.path (ENNReal.toNNReal r) w at hr
      refine ⟨ENNReal.toNNReal r, ?_, ENNReal.coe_toNNReal hr.1, ?_⟩
      · rw [← ENNReal.coe_pos, ENNReal.coe_toNNReal hr.1]
        exact hr.2.1
      · rw [hshift]
        linarith [hr.2.2]
  have hUp : tauPlus (shifted Z (a-x)) a w =
      (Levy.firstStrictNegative X.path w : WithTop Time) := by
    unfold tauPlus Levy.firstStrictNegative
    change sInf (_ : Set (WithTop Time)) = sInf (_ : Set (WithTop Time))
    congr 1
    ext r
    constructor
    · rintro ⟨u, _, rfl, hEntry⟩
      change ((u : Mass) ≠ ⊤ ∧ X.path (u : Mass).toNNReal w < 0)
      rw [ENNReal.toNNReal_coe]
      exact ⟨ENNReal.coe_ne_top, by rw [hshift] at hEntry; linarith⟩
    · intro hr
      change (r : Mass) ≠ ⊤ ∧ X.path (ENNReal.toNNReal r) w < 0 at hr
      refine ⟨ENNReal.toNNReal r, ?_, ENNReal.coe_toNNReal hr.1, ?_⟩
      · by_contra! h
        have hr0 : ENNReal.toNNReal r = 0 := le_antisymm h zero_le
        rw [hr0, hw] at hr
        exact hr.2.not_ge hx
      · rw [hshift]
        linarith [hr.2]
  apply propext
  change ((t : WithTop Time) <
        min (tauMinus (shifted Z (a-x)) 0 w) (tauPlus (shifted Z (a-x)) a w) ∧
        a - shifted Z (a-x) t w ∈ B) ↔ _
  change _ ↔ ((t : WithTop Time) <
    min (Levy.firstStrictNegative X.path w : WithTop Time) (firstAbove X a w : WithTop Time) ∧
    X.path t w ∈ B)
  rw [hDown, hUp, min_comm, hshift, sub_sub_cancel]
  exact Iff.rfl
