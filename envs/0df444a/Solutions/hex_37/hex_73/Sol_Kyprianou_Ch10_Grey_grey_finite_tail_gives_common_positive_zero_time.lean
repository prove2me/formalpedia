-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.grey_finite_tail_gives_common_positive_zero_time
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T11:03:45.339506+00:00
-- url     : https://prove2.me/submissions/0347d5ba-1edd-4ccb-9f8b-a37336ecd150

import Definitions.hex_8f.hex_65.Def_Kyprianou_Ch10_Core02
import Theorems.hex_26.hex_18.Thm_Kyprianou_Ch10_Grey_branching_psi_continuous_convex
import Theorems.hex_b5.hex_c8.Thm_Kyprianou_Ch10_Grey_cumulant_below_level_with_finite_reciprocal_tail
import Theorems.hex_54.hex_71.Thm_Kyprianou_Ch10_Grey_positive_zero_probability_of_bounded_cumulant
import Mathlib.Topology.Instances.NNReal.Lemmas

set_option autoImplicit false
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10
open Kyprianou.Ch10.StageD (GreyAtInfinity MechanismGrows inversePositiveMechanism)

theorem solution {Ω : Type*} [MeasurableSpace Ω] (Y : CSBPRaw Ω)
    (T : Mechanism.Parameters) (hY : HasIdentifiedMechanism Y T)
    (hg : MechanismGrows T) (hG : GreyAtInfinity T) :
    ∃ t : Time, 0 < t ∧ ∀ x : Time, 0 < Y.law x {w | Y.process t w = 0} := by
  obtain ⟨u, hu, hL⟩ := hY
  obtain ⟨A,_,hA⟩ := hG
  let g := fun v : ℝ => inversePositiveMechanism T (Real.toNNReal v)
  have hGrow := hg.comp Real.tendsto_toNNReal_atTop
  obtain ⟨B,hB⟩ := eventually_atTop.mp (hGrow.eventually_gt_atTop 0)
  let a : ℝ := max (A : ℝ) B
  let L := ∫⁻ v in Ici a, g v ∂(volume : Measure ℝ)
  have hLle : L ≤ ∫⁻ v in Ici (A : ℝ), g v ∂(volume : Measure ℝ) :=
    lintegral_mono_set (Ici_subset_Ici.mpr (le_max_left _ _))
  have hLfin : L < ⊤ := hLle.trans_lt hA
  let t : Time := Real.toNNReal (L.toReal + 1)
  have ht : 0 < L.toReal + 1 := by linarith [ENNReal.toReal_nonneg (a := L)]
  have ht' : (t : ℝ) = L.toReal + 1 := Real.coe_toNNReal _ ht.le
  have hLt : L < ENNReal.ofReal (t : ℝ) := by
    rw [← ENNReal.ofReal_toReal hLfin.ne,ht']
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity : (0 : ℝ) < L.toReal + 1)).mpr (by linarith)
  have hψ := (Kyprianou.Ch10.Grey.branching_psi_continuous_convex T).2.1.comp continuous_real_toNNReal
  have hpos (v : ℝ) (hv : a ≤ v) : 0 < Mechanism.psi T (Real.toNNReal v) :=
    hB v ((le_max_right _ _).trans hv)
  have hb (θ : Time) : u (t : ℝ) θ ≤ a + 1 := (Kyprianou.Ch10.Grey.cumulant_below_level_with_finite_reciprocal_tail
    T u hu θ t.coe_nonneg (by linarith : a < a + 1) hψ hpos hLt).le
  exact ⟨t, Real.toNNReal_pos.mpr ht, fun x =>
    Kyprianou.Ch10.Grey.positive_zero_probability_of_bounded_cumulant Y
      (u (t : ℝ)) x t (fun θ => (hu.2 _ t.coe_nonneg θ).1) hb (hL x t)⟩
