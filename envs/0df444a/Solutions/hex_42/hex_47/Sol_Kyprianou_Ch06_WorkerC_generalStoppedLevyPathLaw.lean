-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.generalStoppedLevyPathLaw
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T13:52:21.973683+00:00
-- url     : https://prove2.me/submissions/08cf0fb5-623c-4748-b177-7e2880a3aaa7

import Theorems.hex_6f.hex_f8.Thm_Kyprianou_Ch03_strongMarkovExtendedUpperGridV1
import Theorems.hex_ce.hex_10.Thm_Kyprianou_Ch03_strongMarkovCountableGridRestrictedLawV1
import Theorems.hex_6c.hex_a4.Thm_Kyprianou_Ch03_strongMarkovPathLawOfCommonAELimitsV1
import Theorems.hex_cb.hex_65.Thm_Kyprianou_Ch03_strongMarkovFiniteStoppedEventMeasV1
import Theorems.hex_4d.hex_62.Thm_AvramDividend_Classical_piPathMeasure_eq_of_finite_cylinder_masses
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Mathlib.Probability.Process.Stopping
import Mathlib.MeasureTheory.MeasurableSpace.Pi
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06
open Kyprianou.Ch03
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : Filtration NNReal (inferInstance : MeasurableSpace Omega))
    (X : NNReal → Omega → Real)
    (hX : IsRealLevyProcess P X)
    (hIndependent : ∀ (s : NNReal) (k : Nat) (times : Fin k → NNReal)
      (A : Fin k → Set Real) (B : Set Omega),
      (∀ i, MeasurableSet (A i)) → MeasurableSet[F s] B →
      P {w | w ∈ B ∧ (∀ i, X (s+times i) w-X s w ∈ A i)} =
        P B * P {w | ∀ i, X (times i) w ∈ A i})
    (tau : Omega → WithTop NNReal)
    (hTau : IsStoppingTime F tau)
    (finiteTime : Omega → NNReal)
    (hFiniteTime : ∀ omega, tau omega ≠ ⊤ →
      tau omega = (finiteTime omega : WithTop NNReal)) :
    AEMeasurable (fun omega : Omega => fun u : NNReal =>
      X (finiteTime omega + u) omega - X (finiteTime omega) omega) (P.restrict {omega : Omega | tau omega ≠ ⊤}) ∧
    ∀ B : Set Omega, (∀ s : NNReal, MeasurableSet[F s]
      (B ∩ {omega : Omega | tau omega ≤ (s : WithTop NNReal)})) →
      Measure.map (fun omega : Omega => fun u : NNReal =>
      X (finiteTime omega + u) omega - X (finiteTime omega) omega)
        (P.restrict (B ∩ {omega : Omega | tau omega ≠ ⊤})) =
      P (B ∩ {omega : Omega | tau omega ≠ ⊤}) • Measure.map (fun omega u => X u omega) P := by
  classical
  have hMeas : ∀ t : NNReal, Measurable (X t) := hX.1
  have hDet (s : NNReal) (B : Set Omega) (hB : MeasurableSet[F s] B) :
      Measure.map (fun w u => X (s + u) w - X s w) (P.restrict B) =
        P B • Measure.map (fun w u => X u w) P := by
    let Y : Omega → (NNReal → Real) := fun w u => X (s + u) w - X s w
    let Z : Omega → (NNReal → Real) := fun w u => X u w
    have hY : Measurable Y := measurable_pi_iff.mpr (fun u => (hMeas _).sub (hMeas _))
    have hZ : Measurable Z := measurable_pi_iff.mpr hMeas
    have hm : (Measure.map Y (P.restrict B)) Set.univ ≠ ⊤ := measure_ne_top _ _
    apply AvramDividend.Classical.piPathMeasure_eq_of_finite_cylinder_masses _ _ hm
    intro J C hC
    have hPi : MeasurableSet (Set.pi (J : Set NNReal) C) :=
      MeasurableSet.pi J.countable_toSet hC
    rw [Measure.map_apply hY hPi,Measure.restrict_apply (hY hPi),
      Measure.smul_apply,Measure.map_apply hZ hPi,smul_eq_mul]
    let e : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm
    have he (W : Omega → NNReal → Real) (w : Omega) :
        W w ∈ Set.pi (J : Set NNReal) C ↔
          ∀ i, W w (e i).val ∈ C (e i).val := by
      constructor
      · intro h i
        exact h (e i).val (e i).property
      · intro h j hj
        obtain ⟨i,hi⟩ := e.surjective ⟨j,hj⟩
        simpa only [hi] using h i
    have hYP : Y ⁻¹' Set.pi (J : Set NNReal) C ∩ B =
        {w | w ∈ B ∧ ∀ i, X (s+(e i).val) w-X s w ∈ C (e i).val} := by
      ext w
      change Y w ∈ Set.pi (J : Set NNReal) C ∧ w ∈ B ↔
        w ∈ B ∧ ∀ i, Y w (e i).val ∈ C (e i).val
      rw [he Y w, and_comm]
    have hZP : Z ⁻¹' Set.pi (J : Set NNReal) C =
        {w | ∀ i, X (e i).val w ∈ C (e i).val} := by
      ext w
      exact he Z w
    rw [hYP,hZP]
    exact hIndependent s _ (fun i => (e i).val) (fun i => C (e i).val) B
      (fun i => hC _ (e i).property) hB
  obtain ⟨T, hCount, hFib, hZero, hT⟩ :=
    strongMarkovExtendedUpperGridV1 F tau hTau finiteTime hFiniteTime
  let D : Set Omega := {w | tau w ≠ ⊤}
  let Y : ℕ → Omega → (NNReal → ℝ) :=
    fun n w u => X (T n w + u) w - X (T n w) w
  let Z : Omega → (NNReal → ℝ) :=
    fun w u => X (finiteTime w + u) w - X (finiteTime w) w
  let nu := Measure.map (fun w u => X u w) P
  have hGrid := fun n => strongMarkovCountableGridRestrictedLawV1 F tau hTau
    finiteTime hFiniteTime P X hMeas hDet (T n) (hCount n) (hFib n)
    (hZero n) (fun w hw => (hT w hw).1 n)
  have hConv : ∀ B : Set Omega, MeasurableSet (B ∩ D) →
      ∀ᵐ w ∂P.restrict (B ∩ D), ∀ u : NNReal,
        Tendsto (fun n => Y n w u) atTop (nhds (Z w u)) := by
    intro B hB
    filter_upwards [ae_restrict_mem hB,
      ae_mono Measure.restrict_le_self hX.2.2.2.2] with w hw hc u
    obtain ⟨hAbove, hlim⟩ := hT w hw.2
    have h1 := (hc (finiteTime w)).1.tendsto
    have h2 := (hc (finiteTime w + u)).1.tendsto
    have h3 : Tendsto (fun n => T n w + u) atTop (nhds (finiteTime w + u)) :=
      hlim.add tendsto_const_nhds
    have hm1 : Tendsto (fun n => T n w) atTop (nhdsWithin (finiteTime w) (Set.Ici (finiteTime w))) :=
      tendsto_nhdsWithin_iff.mpr ⟨hlim, Eventually.of_forall hAbove⟩
    have hm2 : Tendsto (fun n => T n w + u) atTop
        (nhdsWithin (finiteTime w + u) (Set.Ici (finiteTime w + u))) :=
      tendsto_nhdsWithin_iff.mpr ⟨h3, Eventually.of_forall (fun n => by exact add_le_add (hAbove n) le_rfl)⟩
    exact (h2.comp hm2).sub (h1.comp hm1)
  have hAll : ∀ B : Set Omega, (∀ s : NNReal, MeasurableSet[F s]
      (B ∩ {w | tau w ≤ (s : WithTop NNReal)})) →
      AEMeasurable Z (P.restrict (B ∩ D)) ∧
      Measure.map Z (P.restrict (B ∩ D)) = P (B ∩ D) • nu := by
    intro B hB
    exact strongMarkovPathLawOfCommonAELimitsV1 (P.restrict (B ∩ D)) Y Z
      (P (B ∩ D) • nu) (fun n => (hGrid n).1)
      (fun n => (hGrid n).2 B hB)
      (hConv B (strongMarkovFiniteStoppedEventMeasV1 F tau hTau B hB))
  refine ⟨?_, fun B hB => (hAll B hB).2⟩
  simpa [D, Z] using (hAll Set.univ (fun s => by simpa using hTau s)).1
