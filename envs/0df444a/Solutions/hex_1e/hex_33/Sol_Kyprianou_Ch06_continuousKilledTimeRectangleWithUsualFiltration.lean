-- Prove2me | solution 1 for Kyprianou.Ch06.continuousKilledTimeRectangleWithUsualFiltration
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T20:35:00.001958+00:00
-- url     : https://prove2.me/submissions/abd1575c-86cb-4314-87bd-859612a8e273

import Theorems.hex_a3.hex_6b.Thm_Kyprianou_Ch06_WorkerC_continuousKilledLadderStoppedInterface
import Theorems.hex_62.hex_2e.Thm_Kyprianou_Ch06_Bridges_genericCadlag
import Theorems.hex_5a.hex_b2.Thm_Kyprianou_Ch03_reflectionSignedCompactBoundV1
import Mathlib.Tactic
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- Transfer the usual-filtration stopped ladder law to real-height time rectangles. -/
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → ℝ) (hX : IsRealLevyProcess P X)
    (L : NNReal → Omega → NNReal) (F : NNReal → MeasurableSpace Omega)
    (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hComplete : ∀ (t : NNReal) (A : Set Omega), P A = 0 →
      @MeasurableSet Omega (F t) A)
    (hAdapted : ∀ t : NNReal,
      @Measurable Omega Real (F t) inferInstance (X t))
    (hInd : ∀ (s : NNReal) (k : Nat)
      (times : Fin k → NNReal) (A : Fin k → Set Real) (B : Set Omega),
      (∀ i, MeasurableSet (A i)) → @MeasurableSet Omega (F s) B →
      P {w | w ∈ B ∧ (∀ i : Fin k, X (s+times i) w-X s w ∈ A i)} =
        P B * P {w | ∀ i : Fin k, X (times i) w ∈ A i})
    (hc : ∀ᵐ w ∂P, Continuous (fun t => L t w) ∧ L 0 w = 0) :
    ∀ (s t : NNReal) (A : Set (NNReal × ℝ)) (B : Set NNReal),
      MeasurableSet A → MeasurableSet B →
      P {w | inverseLocalTime L (s+t) w ≠ ⊤ ∧
        (((inverseLocalTime L s w).untopD 0,
          runningMaximum X ((inverseLocalTime L s w).untopD 0) w) ∈ A ∧
        (inverseLocalTime L (s+t) w).untopD 0 -
          (inverseLocalTime L s w).untopD 0 ∈ B)} =
      P {w | inverseLocalTime L s w ≠ ⊤ ∧
        ((inverseLocalTime L s w).untopD 0,
          runningMaximum X ((inverseLocalTime L s w).untopD 0) w) ∈ A} *
      P {w | inverseLocalTime L t w ≠ ⊤ ∧
        (inverseLocalTime L t w).untopD 0 ∈ B} := by
  classical
  let T (r : NNReal) (w : Omega) := inverseLocalTime L r w
  let Y (r : NNReal) (w : Omega) :=
    ((T r w).untopD 0,(runningMaximum X ((T r w).untopD 0) w).toNNReal)
  let S (r : NNReal) : Set Omega := {w | T r w ≠ ⊤}
  let G (r : NNReal) := InformationAtStop F (T r) ⊓ (inferInstance : MeasurableSpace Omega)
  have h := WorkerC.continuousKilledLadderStoppedInterface P F X L hX hL
    hComplete hAdapted hInd hc
  change Monotone G ∧ (∀ t, G t ≤ (inferInstance : MeasurableSpace Omega)) ∧
    (∀ t, @Measurable Omega (NNReal × NNReal) (G t) inferInstance (Y t)) ∧
    (∀ t, @MeasurableSet Omega (G t) (S t)) ∧ Antitone S ∧
    (∀ s t : NNReal, ∀ D : Set Omega, @MeasurableSet Omega (G s) D →
      ∀ B : Set (NNReal × NNReal), MeasurableSet B →
        P (D ∩ S (s+t) ∩ {w | Y (s+t) w - Y s w ∈ B}) =
          P (D ∩ S s) * P (S t ∩ Y t ⁻¹' B)) at h
  have hn : ∀ᵐ w ∂P, ∀ t, 0 ≤ runningMaximum X t w := by
    filter_upwards [Bridges.genericCadlag P X hX.2.2.2.2,hX.2.1] with w hw hz
    intro t
    have hb : BddAbove ((fun s => X s w) '' Icc 0 t) := by
      simpa using Kyprianou.Ch03.reflectionSignedCompactBoundV1 (fun s => X s w) hw 1 t
    rw [runningMaximum,← hz]
    exact le_csSup hb ⟨0,⟨le_rfl,zero_le⟩,rfl⟩
  intro s t A B hA hB
  let A' : Set (NNReal × NNReal) := (fun a : NNReal × NNReal => (a.1,(a.2:ℝ))) ⁻¹' A
  let B' : Set (NNReal × NNReal) := Prod.fst ⁻¹' B
  have hA' : MeasurableSet A' := (show Measurable (fun a : NNReal × NNReal =>
    (a.1,(a.2:ℝ))) by fun_prop) hA
  have hB' : MeasurableSet B' := measurable_fst hB
  have he := h.2.2.2.2.2 s t (Y s ⁻¹' A') (h.2.2.1 s hA') B' hB'
  have hleft : P (Y s ⁻¹' A' ∩ S (s+t) ∩ {w | Y (s+t) w-Y s w ∈ B'}) =
      P {w | T (s+t) w ≠ ⊤ ∧
        (((T s w).untopD 0,runningMaximum X ((T s w).untopD 0) w) ∈ A ∧
          (T (s+t) w).untopD 0 - (T s w).untopD 0 ∈ B)} := by
    apply measure_congr
    filter_upwards [hn] with w hw
    change (((((T s w).untopD 0,
      ((runningMaximum X ((T s w).untopD 0) w).toNNReal:ℝ)) ∈ A) ∧
      T (s+t) w ≠ ⊤) ∧
      (T (s+t) w).untopD 0 - (T s w).untopD 0 ∈ B) =
      (T (s+t) w ≠ ⊤ ∧
        (((T s w).untopD 0,runningMaximum X ((T s w).untopD 0) w) ∈ A ∧
          (T (s+t) w).untopD 0 - (T s w).untopD 0 ∈ B))
    rw [Real.coe_toNNReal _ (hw _)]
    exact propext (by tauto)
  have hright : P (Y s ⁻¹' A' ∩ S s) =
      P {w | T s w ≠ ⊤ ∧ ((T s w).untopD 0,runningMaximum X ((T s w).untopD 0) w) ∈ A} := by
    apply measure_congr
    filter_upwards [hn] with w hw
    change (((T s w).untopD 0,
      ((runningMaximum X ((T s w).untopD 0) w).toNNReal:ℝ)) ∈ A ∧ T s w ≠ ⊤) =
      (T s w ≠ ⊤ ∧ ((T s w).untopD 0,runningMaximum X ((T s w).untopD 0) w) ∈ A)
    rw [Real.coe_toNNReal _ (hw _),and_comm]
  rw [hleft,hright] at he
  exact he
