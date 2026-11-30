-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.scaleIndependentExponentialClockV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T22:51:41.713977+00:00
-- url     : https://prove2.me/submissions/7e49fcac-508a-47f2-b1e9-ba797aad8a7a

import Mathlib
open MeasureTheory Set
open scoped NNReal ENNReal
set_option autoImplicit false

/-- Scaling one independent exponential clock supplies all positive rates
without enlarging the probability space or modifying the process. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (e : Omega → NNReal) (he : Measurable e) (p : Real) (hp : 0 < p)
    (hExp : ∀ t : NNReal, P {w | t < e w} =
      ENNReal.ofReal (Real.exp (-p*(t : Real))))
    (hind : ∀ (m : Nat) (times : Fin m → NNReal)
      (A : Fin m → Set Real) (B : Set NNReal),
      (∀ i, MeasurableSet (A i)) → MeasurableSet B →
      P {w | e w ∈ B ∧ ∀ i, X (times i) w ∈ A i} =
        P {w | e w ∈ B} * P {w | ∀ i, X (times i) w ∈ A i}) :
    ∀ q : Real, 0 < q →
    let E := fun w => (p/q).toNNReal * e w
    Measurable E ∧
    (∀ t : NNReal, P {w | t < E w} =
      ENNReal.ofReal (Real.exp (-q*(t : Real)))) ∧
    (∀ (m : Nat) (times : Fin m → NNReal)
      (A : Fin m → Set Real) (B : Set NNReal),
      (∀ i, MeasurableSet (A i)) → MeasurableSet B →
      P {w | E w ∈ B ∧ ∀ i, X (times i) w ∈ A i} =
        P {w | E w ∈ B} * P {w | ∀ i, X (times i) w ∈ A i}) := by
  intro q hq
  dsimp only
  have hc : 0 < p/q := div_pos hp hq
  refine ⟨measurable_const.mul he,?_,?_⟩
  · intro t
    let r : NNReal := ((q/p)*(t : Real)).toNNReal
    have hr : (r : Real) = q/p*(t : Real) :=
      Real.coe_toNNReal _ (mul_nonneg (div_nonneg hq.le hp.le) t.2)
    have hs : {w | t < (p/q).toNNReal * e w} = {w | r < e w} := by
      ext w
      simp only [mem_setOf_eq]
      rw [← NNReal.coe_lt_coe,NNReal.coe_mul,Real.coe_toNNReal _ hc.le,
        ← NNReal.coe_lt_coe,hr]
      constructor <;> intro h
      · have h' : (t : Real)/(p/q) < (e w : Real) := (div_lt_iff₀ hc).mpr (by simpa [mul_comm] using h)
        convert h' using 1
        field_simp
      · have h' := mul_lt_mul_of_pos_left h hc
        have hh : p/q*(q/p*(t : Real)) = (t : Real) := by field_simp
        rwa [hh] at h'
    rw [hs,hExp r,hr]
    congr 2
    field_simp
  · intro m times A B hA hB
    let f : NNReal → NNReal := fun s => (p/q).toNNReal*s
    have hf : Measurable f := measurable_const.mul measurable_id
    exact hind m times A (f ⁻¹' B) hA (hf hB)
