-- Prove2me | solution 1 for Kyprianou.Ch10.Bridges.forward_lamperti_recovers_alive_height_at_reciprocal_time
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T23:15:00.20198+00:00
-- url     : https://prove2.me/submissions/ecf1ed43-52e0-4768-8303-528882951abb

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Theorems.hex_e2.hex_b3.Thm_Kyprianou_Ch10_Bridges_finite_positive_integrated_clock_inverse
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Kyprianou.Ch10
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    {Ω : Type*} [MeasurableSpace Ω] (X : Levy.PositiveJumpPaths Ω) (kill : Ω → Mass) (ω : Ω)
    (r b : Time) (hr : r < b)
    (hPath : Measurable (fun s : ℝ => Clock.positiveReciprocal (X.path s.toNNReal ω)))
    (hFinite : Clock.reciprocal X.path ω b ≠ ⊤)
    (hk : (r : Mass) < kill ω) (ht : (r : Mass) < Levy.firstStrictNegative X.path ω) :
    lampertiForward X kill ω (Clock.reciprocal X.path ω r).toNNReal = ENNReal.ofReal (X.path r ω) := by
  let A := Clock.reciprocal X.path ω
  have hM : Monotone A := fun _ _ h => lintegral_mono_set (Icc_subset_Icc_right (by exact_mod_cast h))
  have hFr : A r ≠ ⊤ := ne_top_of_le_ne_top hFinite (hM hr.le)
  have hPos (s : ℝ) (_ : s ∈ Ioc (r : ℝ) (b : ℝ)) :
      0 < Clock.positiveReciprocal (X.path s.toNNReal ω) := by
    unfold Clock.positiveReciprocal
    split
    · exact ENNReal.ofReal_pos.mpr (inv_pos.mpr ‹0 < X.path s.toNNReal ω›)
    · simp
  have hI : Clock.inverse A (A r) = (r : Mass) :=
    Kyprianou.Ch10.Bridges.finite_positive_integrated_clock_inverse (fun s => Clock.positiveReciprocal (X.path s.toNNReal ω))
      hPath r b hr hFinite hPos
  change lampertiForward X kill ω (A r).toNNReal = _
  unfold lampertiForward
  simp only [← show A = Clock.reciprocal X.path ω from rfl, ENNReal.coe_toNNReal hFr, hI]
  simp [hk.not_ge, ht.not_ge]
