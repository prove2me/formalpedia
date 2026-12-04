-- Prove2me | solution 1 for vigonTailFromCommonRenewalOvershootKernelV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T15:55:29.069303+00:00
-- url     : https://prove2.me/submissions/dd2b2528-fbec-41e6-a3f7-83b5fa129f5e

import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Analysis.SpecialFunctions.Pow.Real
open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

private noncomputable def offsets (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private theorem offset_pos (n : ℕ) : 0 < offsets n := by unfold offsets; positivity

private theorem offset_anti : Antitone offsets := by
  intro a b hab
  unfold offsets
  apply one_div_le_one_div_of_le (by positivity)
  gcongr

private theorem strictRightTailEqualsSupOfSmallerTailsV1 (Pi : Measure ℝ) (y : ℝ) :
    Pi (Ioi y) = ⨆ n : ℕ, Pi (Ioi (y + 1 / ((n : ℝ) + 1))) := by
  let B (n : ℕ) : Set ℝ := Ioi (y + offsets n)
  have hmono : Monotone B := fun i j hij z hz =>
    lt_of_le_of_lt (add_le_add_right (offset_anti hij) y) hz
  have he : (⋃ n, B n) = Ioi y := by
    ext z
    rw [mem_iUnion, mem_Ioi]
    constructor
    · rintro ⟨n,hn⟩
      exact (lt_add_of_pos_right y (offset_pos n)).trans hn
    · intro h
      obtain ⟨n,hn⟩ := exists_nat_one_div_lt (sub_pos.mpr h)
      exact ⟨n,by exact Set.mem_Ioi.mpr (by linarith [show offsets n < z-y from hn])⟩
  rw [← he]
  simpa only [lintegral_one, Measure.restrict_apply_univ, B, offsets] using
    (setLIntegral_iUnion_of_directed (μ := Pi) (fun _ : ℝ => (1 : ENNReal)) hmono.directed_le)

private theorem shiftedTailRightSupUnderPotentialV1 (Pi U : Measure ℝ) (y : ℝ) :
    (∫⁻ z in Ici 0, Pi (Ioi (y+z)) ∂U) =
      ⨆ n : ℕ, ∫⁻ z in Ici 0, Pi (Ioi (y + 1 / ((n : ℝ) + 1) + z)) ∂U := by
  have hf (n : ℕ) : Antitone (fun z : ℝ => Pi (Ioi (y + offsets n + z))) :=
    fun a b hab => measure_mono (Ioi_subset_Ioi (by linarith))
  have hs (z : ℝ) : Pi (Ioi (y+z)) = ⨆ n, Pi (Ioi (y + offsets n + z)) := by
    simpa only [offsets,add_assoc,add_comm z] using strictRightTailEqualsSupOfSmallerTailsV1 Pi (y+z)
  simp_rw [hs]
  exact lintegral_iSup (fun n => (hf n).measurable) (fun a b hab z =>
    measure_mono (Ioi_subset_Ioi (by linarith [offset_anti hab])))

private theorem tailsOfCommonSmallLevelRenewalIntegralsAgreeV1
    (U : Measure ℝ) (f g : ℝ → ENNReal)
    (hf : Antitone f) (hg : Antitone g)
    (hFR : ∀ y > (0 : ℝ), f y = ⨆ n : ℕ, f (y + 1 / ((n : ℝ) + 1)))
    (hGR : ∀ y > (0 : ℝ), g y = ⨆ n : ℕ, g (y + 1 / ((n : ℝ) + 1)))
    (hMass : ∀ x > (0 : ℝ), U (Icc 0 x) ≠ 0 ∧ U (Icc 0 x) ≠ ⊤)
    (hId : ∀ x y : ℝ, 0 < x → 0 < y →
      (∫⁻ h in Icc 0 x, f (y+x-h) ∂U) = ∫⁻ h in Icc 0 x, g (y+x-h) ∂U) :
    ∀ y > (0 : ℝ), f y = g y := by
  have hLe (a b : ℝ → ENNReal) (ha : Antitone a) (hb : Antitone b)
      (he : ∀ x y : ℝ, 0 < x → 0 < y →
          (∫⁻ h in Icc 0 x, a (y+x-h) ∂U) = ∫⁻ h in Icc 0 x, b (y+x-h) ∂U)
      (x y : ℝ) (hx : 0 < x) (hy : 0 < y) : a (y+x) ≤ b y := by
    have h0 : (a (y+x) * U (Icc 0 x)) ≤ b y * U (Icc 0 x) := calc
      _ = ∫⁻ _h in Icc 0 x, a (y+x) ∂U := by simp
      _ ≤ ∫⁻ h in Icc 0 x, a (y+x-h) ∂U := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (μ := U) (measurableSet_Icc : MeasurableSet (Icc (0 : ℝ) x))] with h hh
        exact ha (by linarith [hh.1])
      _ = ∫⁻ h in Icc 0 x, b (y+x-h) ∂U := he x y hx hy
      _ ≤ ∫⁻ _h in Icc 0 x, b y ∂U := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (μ := U) (measurableSet_Icc : MeasurableSet (Icc (0 : ℝ) x))] with h hh
        exact hb (by linarith [hh.2])
      _ = _ := by simp
    exact (ENNReal.mul_le_mul_iff_left (hMass x hx).1 (hMass x hx).2).mp h0
  intro y hy
  apply le_antisymm
  · rw [hFR y hy]
    exact iSup_le (fun n => hLe f g hf hg hId (offsets n) y (offset_pos n) hy)
  · rw [hGR y hy]
    exact iSup_le (fun n => hLe g f hg hf (fun x y hx hy => (hId x y hx hy).symm)
      (offsets n) y (offset_pos n) hy)

theorem solution
    (U Uhat Pi PiH : Measure ℝ)
    (hMass : ∀ x > (0 : ℝ), U (Icc 0 x) ≠ 0 ∧ U (Icc 0 x) ≠ ⊤)
    (hCommon : ∀ x y : ℝ, 0 < x → 0 < y →
      (∫⁻ h in Icc 0 x, PiH (Ioi (y+x-h)) ∂U) =
        ∫⁻ h in Icc 0 x, ∫⁻ z in Ici 0, Pi (Ioi (y+x-h+z)) ∂Uhat ∂U) :
    ∀ y > (0 : ℝ), PiH (Ioi y) = ∫⁻ z in Ici 0, Pi (Ioi (y+z)) ∂Uhat := by
  let f (y : ℝ) := PiH (Ioi y)
  let g (y : ℝ) := ∫⁻ z in Ici 0, Pi (Ioi (y+z)) ∂Uhat
  have hf : Antitone f := fun a b h => measure_mono (Ioi_subset_Ioi h)
  have hg : Antitone g := by
    intro a b h
    apply lintegral_mono
    intro z
    exact measure_mono (Ioi_subset_Ioi (by linarith))
  exact tailsOfCommonSmallLevelRenewalIntegralsAgreeV1 U f g hf hg
    (fun y _ => strictRightTailEqualsSupOfSmallerTailsV1 PiH y)
    (fun y _ => shiftedTailRightSupUnderPotentialV1 Pi Uhat y) hMass hCommon
