-- Prove2me | solution 1 for realLevyRunningMaximumPathwiseControlsV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-04T00:07:53.230581+00:00
-- url     : https://prove2.me/submissions/4b04e43b-d6b2-4ff3-8a74-ec75f473451e

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Theorems.hex_79.hex_c3.Thm_AvramDividend_Classical_one_sided_limits_bddAbove_Icc
import Theorems.hex_f0.hex_c2.Thm_AvramDividend_Classical_runningSup_right_continuous_of_right_continuous
import Mathlib.Topology.Instances.NNReal.Lemmas

open Set Filter MeasureTheory Kyprianou.Ch06
open scoped NNReal Topology
set_option autoImplicit false

/-- On almost every Lévy path, its prefix is bounded above and its
running maximum is nonnegative, nondecreasing and right-continuous. -/
theorem solution
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (X : NNReal → Ω → ℝ) (hX : IsRealLevyProcess P X) :
    ∀ᵐ w ∂P, X 0 w = 0 ∧
      (∀ t : NNReal, ContinuousWithinAt (fun u => X u w) (Ici t) t) ∧
      (∀ t : NNReal, BddAbove ((fun u => X u w) '' Icc 0 t)) ∧
      (∀ t : NNReal, 0 ≤ runningMaximum X t w) ∧
      Monotone (fun t => runningMaximum X t w) ∧
      (∀ t : NNReal, ContinuousWithinAt (fun u => runningMaximum X u w) (Ici t) t) := by
  filter_upwards [hX.2.1,hX.2.2.2.2] with w h0 hpath
  let M (t : NNReal) := runningMaximum X t w
  have hb (t : NNReal) : BddAbove ((fun u => X u w) '' Icc 0 t) := by
    have h := AvramDividend.Classical.one_sided_limits_bddAbove_Icc
      (fun u => X u w) (fun u => (hpath u).1) (fun u => by
        rcases (hpath u).2 with h | h
        · subst u
          exact ⟨X 0 w, by simp⟩
        · exact h) t
    obtain ⟨b, hb⟩ := h
    exact ⟨b, fun y ⟨v, hv, hy⟩ => hy ▸ hb ⟨⟨v, hv⟩, rfl⟩⟩
  have hMmono : Monotone M := by
    intro s t hst
    change sSup ((fun u => X u w) '' Icc 0 s) ≤
      sSup ((fun u => X u w) '' Icc 0 t)
    apply csSup_le
    · exact ⟨X 0 w, 0, ⟨le_rfl, zero_le⟩, rfl⟩
    · rintro _ ⟨u, hu, rfl⟩
      exact le_csSup (hb t) ⟨u, ⟨hu.1, hu.2.trans hst⟩, rfl⟩
  have hMdom (t : NNReal) : X t w ≤ M t :=
    le_csSup (hb t) ⟨t, ⟨zero_le, le_rfl⟩, rfl⟩
  have hMrepr (t : NNReal) : M t = ⨆ u : Icc (0 : NNReal) t, X u.1 w := by
    unfold M runningMaximum
    rw [Set.image_eq_range]
    rfl
  have hMrc := AvramDividend.Classical.runningSup_right_continuous_of_right_continuous
    (fun t => X t w) M hMmono hMdom hMrepr (fun t => (hpath t).1)
  have hMpos (t : NNReal) : 0 ≤ M t := by
    rw [← h0]
    exact le_csSup (hb t) ⟨0,⟨le_rfl,zero_le⟩,rfl⟩
  exact ⟨h0,(fun t => (hpath t).1),hb,hMpos,hMmono,hMrc⟩
