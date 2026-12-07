-- Prove2me | solution 1 for Kyprianou.Ch10.LampertiRepair.early_splice_cylinder_adapted_versions
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-07T09:57:42.419607+00:00
-- url     : https://prove2.me/submissions/987b5c47-232c-4270-b4e4-b312904775e4

import Mathlib.Probability.Process.Filtration
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Topology.Instances.ENNReal.Lemmas

open MeasureTheory Set Filter
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω ξ β ι : Type} [m : MeasurableSpace Ω] [MeasurableSpace β]
    [Countable ι] (P : Measure Ω) (F : Filtration ℝ≥0 m)
    (Hs H : ℝ≥0 → Ω → β) (had : ∀ s, Measurable[F s] (Hs s))
    (hVersions : ∀ s, Hs s =ᵐ[P] H s)
    (W : ℝ≥0 → Ω × ξ → β) (L : Ω → ℝ≥0∞)
    (he : ∀ᵐ w ∂P, ∀ (t : ℝ≥0) (z : ξ), (t : ℝ≥0∞) ≤ L w → W t (w,z) = H t w)
    (a : ℝ≥0) (D : Set Ω) (hD : MeasurableSet[F a] D)
    (hL : ∀ᵐ w ∂P, w ∈ D ↔ (a : ℝ≥0∞) ≤ L w)
    (times : ι → ℝ≥0) (ha : ∀ i, times i ≤ a)
    (B : Set (ι → β)) (hB : MeasurableSet B) :
    ∃ A : Set Ω, MeasurableSet[F a] A ∧
      ∀ᵐ w ∂P, ∀ z : ξ, ((fun i => W (times i) (w,z)) ∈ B ∧
        (a : ℝ≥0∞) ≤ L w) ↔ w ∈ A := by
  let A := D ∩ {w | (fun i => Hs (times i) w) ∈ B}
  have hM : Measurable[F a] (fun w : Ω => fun i => Hs (times i) w) := by
    letI : MeasurableSpace Ω := F a
    apply measurable_pi_lambda
    intro i
    exact (had (times i)).mono (F.mono (ha i)) le_rfl
  refine ⟨A,hD.inter (hM hB),?_⟩
  have hAll : ∀ᵐ w ∂P, ∀ i : ι, Hs (times i) w = H (times i) w :=
    ae_all_iff.mpr (fun i => hVersions (times i))
  filter_upwards [hAll,hL,he] with w hW hD' hE
  intro z
  change _ ∧ _ ↔ w ∈ D ∧ _
  rw [hD',and_comm]
  apply and_congr_right
  intro hw
  have hEq : (fun i => W (times i) (w,z)) = fun i => Hs (times i) w :=
    funext fun i => (hE _ _ ((ENNReal.coe_le_coe.mpr (ha i)).trans hw)).trans (hW i).symm
  rw [hEq]
  rfl
