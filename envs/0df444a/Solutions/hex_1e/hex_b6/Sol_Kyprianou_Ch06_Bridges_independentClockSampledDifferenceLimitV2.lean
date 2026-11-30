-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.independentClockSampledDifferenceLimitV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T15:09:26.334145+00:00
-- url     : https://prove2.me/submissions/084c7284-5850-4ffc-b1a8-16a01a6ea18e

import Theorems.hex_d9.hex_df.Thm_Kyprianou_Ch06_Bridges_independentClockLiftsAEPathSectionsV2
import Mathlib.MeasureTheory.Constructions.Polish.Basic
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal Topology
set_option autoImplicit false

/-- Independent random sampling preserves almost-sure limits of differences
of countably indexed path observations. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) (e : Omega → NNReal)
    (hX : ∀ t, Measurable (X t)) (he : Measurable e)
    (hind : ∀ (m : Nat) (times : Fin m → NNReal)
      (A : Fin m → Set Real) (B : Set NNReal),
      (∀ i, MeasurableSet (A i)) → MeasurableSet B →
      P {w | e w ∈ B ∧ ∀ i, X (times i) w ∈ A i} =
        P {w | e w ∈ B} * P {w | ∀ i, X (times i) w ∈ A i})
    (s : Nat → Nat → NNReal) (a b : Nat → NNReal → Nat)
    (ha : ∀ n, Measurable (a n)) (hb : ∀ n, Measurable (b n))
    (hf : ∀ t, ∀ᵐ w ∂P,
      Tendsto (fun n => X (s n (a n t)) w-X (s n (b n t)) w) atTop (𝓝 0)) :
    ∀ᵐ w ∂P,
      Tendsto (fun n => X (s n (a n (e w))) w-X (s n (b n (e w))) w)
        atTop (𝓝 0) := by
  let Z := NNReal × (NNReal → Real)
  have hm (n : Nat) (k : NNReal → Nat) (hk : Measurable k) :
      Measurable (fun z : Z => z.2 (s n (k z.1))) := by
    intro A hA
    have heq : {z : Z | z.2 (s n (k z.1)) ∈ A} =
        ⋃ j : Nat, {z : Z | k z.1 = j} ∩ {z : Z | z.2 (s n j) ∈ A} := by
      ext z
      simp only [mem_ofPred_eq,mem_iUnion,mem_inter_iff]
      exact ⟨fun h => ⟨k z.1,rfl,h⟩,fun ⟨j,hj,h⟩ => hj ▸ h⟩
    change MeasurableSet {z : Z | z.2 (s n (k z.1)) ∈ A}
    rw [heq]
    exact MeasurableSet.iUnion fun j =>
      (measurableSet_eq_fun (hk.comp measurable_fst) measurable_const).inter
        (((measurable_pi_apply (s n j)).comp measurable_snd) hA)
  let f (n : Nat) (z : Z) := z.2 (s n (a n z.1))-z.2 (s n (b n z.1))
  have hfm (n : Nat) : Measurable (f n) :=
    (hm n (a n) (ha n)).sub (hm n (b n) (hb n))
  let A := {z : Z | Tendsto (fun n => f n z) atTop (𝓝 0)}
  have hA : MeasurableSet A :=
    measurableSet_tendsto_fun hfm measurable_const
  exact Bridges.independentClockLiftsAEPathSectionsV2 P X e hX he hind A hA hf
