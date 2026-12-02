-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.canonicalExcursionInverseClockMeshLimitV3
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-02T15:32:27.947808+00:00
-- url     : https://prove2.me/submissions/4f13a4ed-c8bc-4549-b2a7-8e51f1313343

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Theorems.hex_60.hex_4a.Thm_Kyprianou_Ch06_Bridges_canonicalExcursionInverseClockValueContinuousV2
import Theorems.hex_c6.hex_81.Thm_Kyprianou_Ch06_inverseLocalTimeStoppingTimesComplete
import Mathlib.Analysis.SpecificLimits.Basic
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06 Set

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega)
    (L : NNReal -> Omega -> NNReal)
    (hMono : ∀ᵐ w ∂P, Monotone (fun t : NNReal => L t w))
    (hContinuous : ∀ᵐ w ∂P, Continuous (fun t : NNReal => L t w))
    (hZero : ∀ᵐ w ∂P, L 0 w = 0)
    (s : NNReal) :
    ∀ᵐ w ∂P, Tendsto
      (fun n : Nat => excursionInverseClockV2 L (s + 1 / ((n : NNReal) + 1)) w)
      atTop (nhds (excursionInverseClockV2 L s w)) := by
  have hLevelLt (n : Nat) : s < s + 1 / ((n : NNReal) + 1) := by
    exact lt_add_of_pos_right _ (by positivity)
  have hInverseMono (n : Nat) (w : Omega) :
      excursionInverseClockV2 L s w ≤
        excursionInverseClockV2 L (s + 1 / ((n : NNReal) + 1)) w := by
    change inverseLocalTime L s w ≤
      inverseLocalTime L (s + 1 / ((n : NNReal) + 1)) w
    unfold inverseLocalTime
    apply le_sInf
    intro x hx
    rcases hx with ⟨t, ht, rfl⟩
    apply sInf_le
    exact Set.mem_image_of_mem _ (lt_trans (hLevelLt n) ht)
  have hLim : ∀ᵐ w ∂P, Tendsto
      (fun n : Nat => excursionInverseClockV2 L (s + 1 / ((n : NNReal) + 1)) w)
      atTop (nhds (excursionInverseClockV2 L s w)) := by
    filter_upwards [hMono, hContinuous, hZero] with w hmon hcont hzero
    by_cases hTop : excursionInverseClockV2 L s w = ⊤
    · have hSeq : ∀ n : Nat,
          excursionInverseClockV2 L (s + 1 / ((n : NNReal) + 1)) w = ⊤ := by
        intro n
        have hTopLE : (⊤ : WithTop NNReal) ≤
            excursionInverseClockV2 L (s + 1 / ((n : NNReal) + 1)) w := by
          simpa [hTop] using hInverseMono n w
        exact top_unique hTopLE
      have hConst : (fun n : Nat =>
          excursionInverseClockV2 L (s + 1 / ((n : NNReal) + 1)) w) =
          fun _ => (⊤ : WithTop NNReal) := by
        funext n
        exact hSeq n
      rw [hConst, hTop]
      exact tendsto_const_nhds
    · apply tendsto_order.2
      constructor
      · intro a ha
        filter_upwards [] with n
        exact lt_of_lt_of_le ha (hInverseMono n w)
      · intro b hb
        have hSinf : excursionInverseClockV2 L s w =
            sInf ((fun t : NNReal => (t : WithTop NNReal)) ''
              {t | s < L t w}) := rfl
        have hExists : ∃ t : NNReal, s < L t w ∧
            (t : WithTop NNReal) < b := by
          by_contra hNone
          have hLower : b ≤ sInf ((fun t : NNReal => (t : WithTop NNReal)) ''
              {t | s < L t w}) := by
            apply le_sInf
            intro z hz
            rcases hz with ⟨t, ht, rfl⟩
            exact le_of_not_gt (fun htb => hNone ⟨t, ht, htb⟩)
          rw [← hSinf] at hLower
          exact (not_le_of_gt hb) hLower
        obtain ⟨t, ht, htb⟩ := hExists
        have hDelta : 0 < L t w - s := tsub_pos_of_lt ht
        have hSmall : ∀ᶠ n : Nat in atTop,
            (1 : NNReal) / (n : NNReal) < L t w - s := by
          exact (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := NNReal)).eventually
            (Iio_mem_nhds hDelta)
        rw [eventually_atTop] at hSmall
        obtain ⟨N, hN⟩ := hSmall
        have hLevelEventually : ∀ᶠ n : Nat in atTop,
            s + 1 / ((n : NNReal) + 1) < L t w := by
          rw [eventually_atTop]
          refine ⟨N, fun n hn => ?_⟩
          have hSmall' := hN (n + 1) (le_trans hn (Nat.le_succ n))
          have hAdd : s + (L t w - s) = L t w :=
            add_tsub_cancel_of_le (le_of_lt ht)
          have hCast : ((n + 1 : Nat) : NNReal) = (n : NNReal) + 1 := by
            simp
          rw [hCast] at hSmall'
          calc
            s + 1 / ((n : NNReal) + 1) < s + (L t w - s) :=
              (add_lt_add_iff_left s).2 hSmall'
            _ = L t w := hAdd
        filter_upwards [hLevelEventually] with n hn
        have hRle : excursionInverseClockV2 L
            (s + 1 / ((n : NNReal) + 1)) w ≤ (t : WithTop NNReal) := by
          change sInf ((fun r : NNReal => (r : WithTop NNReal)) ''
              {r | s + 1 / ((n : NNReal) + 1) < L r w}) ≤ _
          apply sInf_le
          exact Set.mem_image_of_mem _ hn
        exact lt_of_le_of_lt hRle htb
  exact hLim
