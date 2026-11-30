-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.genuineKilledLawFromRegeneration
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T19:52:05.135803+00:00
-- url     : https://prove2.me/submissions/fa246b86-0032-4dd7-b6e9-ba52784dd01a

import Theorems.hex_8e.hex_29.Thm_Kyprianou_Ch06_WorkerC_normalisedSurvivalClampedLawExists
import Theorems.hex_3b.hex_3d.Thm_Kyprianou_Ch06_WorkerC_genuinePathLawOfBoundedMonotoneProcess
import Theorems.hex_79.hex_05.Thm_Kyprianou_Ch06_WorkerC_normalisedSurvivalIncrementLaws
import Theorems.hex_d2.hex_95.Thm_Kyprianou_Ch06_WorkerC_genuineSubordinatorIndependentLifetime
import Theorems.hex_84.hex_bd.Thm_Kyprianou_Ch06_WorkerC_killedLifetimeCylinderLaw
import Theorems.hex_3a.hex_89.Thm_Kyprianou_Ch06_WorkerC_jointKilledCylinderMeasureExt
import Mathlib.Topology.MetricSpace.Polish
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06

/-- Regeneration with positive finite lifetime yields the genuine killed
subordinator law, including the joint law of lifetime and the entire killed path. -/
theorem solution {Omega : Type} [m : MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega) (hF : Monotone F) (hFm : ∀ t, F t ≤ m)
    (T : Omega → NNReal) (hT : Measurable T)
    (hT0 : ∀ᵐ w ∂P, 0 < T w)
    (hPos : ∀ t : NNReal, P {w | t < T w} ≠ 0)
    (Y : NNReal → Omega → NNReal × NNReal)
    (hY : ∀ t, @Measurable Omega (NNReal × NNReal) (F t) inferInstance (Y t))
    (hS : ∀ t, @MeasurableSet Omega (F t) {w | t < T w})
    (hReg : ∀ s t : NNReal, ∀ D : Set Omega, @MeasurableSet Omega (F s) D →
      ∀ B : Set (NNReal × NNReal), MeasurableSet B →
        P (D ∩ {w | s+t < T w} ∩ {w | Y (s+t) w - Y s w ∈ B}) =
          P (D ∩ {w | s < T w}) * P ({w | t < T w} ∩ Y t ⁻¹' B))
    (h0 : ∀ᵐ w ∂P, Y 0 w = (0,0))
    (hGood : ∀ H : NNReal, ∀ᵐ w ∂P, H < T w →
      Monotone (fun t => (Y (min t H) w).1) ∧
      Monotone (fun t => (Y (min t H) w).2) ∧
      ∀ t, ContinuousWithinAt (fun u => Y (min u H) w) (Ici t) t) :
    let Path := {p : NNReal → NNReal × NNReal //
      p 0 = (0,0) ∧ Monotone (fun t => (p t).1) ∧
      Monotone (fun t => (p t).2) ∧
      ∀ t, ContinuousWithinAt p (Ici t) t ∧
        (t = 0 ∨ ∃ x, Tendsto p (nhdsWithin t (Iio t)) (nhds x))}
    let killed (w : Omega) (t : NNReal) : WithTop NNReal × WithTop NNReal :=
      if t < T w then (↑(Y t w).1,↑(Y t w).2) else (⊤,⊤)
    let killPath (z : Path × NNReal) (t : NNReal) : WithTop NNReal × WithTop NNReal :=
      if t < z.2 then (↑(z.1.1 t).1,↑(z.1.1 t).2) else (⊤,⊤)
    ∃ W : Measure (Path × NNReal), IsProbabilityMeasure W ∧
      IsBivariateSubordinator W (fun t z => z.1.1 t) ∧
      W.map Prod.snd = P.map T ∧
      (∀ (k : Nat) (times : Fin k → NNReal) (A : Fin k → Set (NNReal × NNReal))
        (B : Set NNReal), (∀ i, MeasurableSet (A i)) → MeasurableSet B →
        W {z | z.2 ∈ B ∧ ∀ i, z.1.1 (times i) ∈ A i} =
          W {z | z.2 ∈ B} * W {z | ∀ i, z.1.1 (times i) ∈ A i}) ∧
      (∀ (k : Nat) (times : Fin k → NNReal)
        (A : Fin k → Set (WithTop NNReal × WithTop NNReal)),
        (∀ i, MeasurableSet (A i)) →
          P {w | ∀ i, killed w (times i) ∈ A i} =
            W {z | ∀ i, killPath z (times i) ∈ A i}) ∧
      P.map (fun w => (T w,killed w)) = W.map (fun z => (z.2,killPath z)) := by
  classical
  dsimp only
  let S (t : NNReal) : Set Omega := {w | t < T w}
  have hTail : ∀ s t : NNReal, s ≤ t → ∀ D : Set Omega,
      @MeasurableSet Omega (F s) D → P (D ∩ S t) = P (D ∩ S s) * P (S (t-s)) := by
    intro s t hst D hD
    simpa only [S, add_tsub_cancel_of_le hst, mem_univ, setOf_true, inter_univ, preimage_univ] using
      hReg s (t-s) D hD univ MeasurableSet.univ
  obtain ⟨Q,hQ,hLaw⟩ := Kyprianou.Ch06.WorkerC.normalisedSurvivalClampedLawExists
    P F Y S hF hFm hY hPos hTail
  letI := hQ
  let R (H : NNReal) := (P (S H))⁻¹ • P.restrict (S H)
  have hYm (t : NNReal) : Measurable (Y t) := (hY t).mono (hFm t) le_rfl
  have hGoodR (H : NNReal) : ∀ᵐ w ∂(R H),
      Monotone (fun t => (Y (min t H) w).1) ∧
      Monotone (fun t => (Y (min t H) w).2) ∧
      ∀ t, ContinuousWithinAt (fun u => Y (min u H) w) (Ici t) t :=
    Measure.ae_smul_measure ((ae_restrict_iff' ((hFm H) _ (hS H))).2 (hGood H)) _
  have hQ0 : ∀ᵐ z ∂Q, z 0 = (0,0) := by
    have hm : MeasurableSet {z : NNReal → NNReal × NNReal | z 0 ≠ (0,0)} :=
      (measurableSet_eq_fun (measurable_pi_apply 0) measurable_const).compl
    have he := congrArg (fun mu : Measure (NNReal → NNReal × NNReal) => mu {z | z 0 ≠ (0,0)}) (hLaw 0)
    rw [Measure.map_apply (measurable_pi_lambda _ fun t => measurable_pi_apply (min t 0)) hm,
      Measure.map_apply (measurable_pi_lambda _ fun t => hYm (min t 0)) hm] at he
    rw [ae_iff]
    have hz : ∀ᵐ w ∂(R 0), Y 0 w = (0,0) :=
      Measure.ae_smul_measure (ae_restrict_of_ae h0) _
    rw [ae_iff] at hz
    simp only [preimage_setOf_eq, min_self] at he
    exact he.trans hz
  let d := TopologicalSpace.denseSeq NNReal
  have hd (a b : NNReal) (hab : a < b) : ∃ i, a < d i ∧ d i < b := by
    have hD : Dense (range d) := TopologicalSpace.denseRange_denseSeq NNReal
    obtain ⟨x,hx⟩ := hD.exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr hab)
    rcases hx with ⟨hx,hax⟩
    rcases hx with ⟨i,rfl⟩
    exact ⟨i,hax⟩
  obtain ⟨U,hU,hUmap⟩ := Kyprianou.Ch06.WorkerC.genuinePathLawOfBoundedMonotoneProcess
    R Q Y hYm hLaw hGoodR hQ0 d hd
  have hAnti : Antitone S := fun a b hab w hw => lt_of_le_of_lt hab hw
  obtain ⟨hs,hi⟩ := Kyprianou.Ch06.WorkerC.normalisedSurvivalIncrementLaws
    P F Y S hF hFm hY hS hAnti hPos hReg Q h0 hLaw
  letI : IsProbabilityMeasure (P.map T) := Measure.isProbabilityMeasure_map hT.aemeasurable
  obtain ⟨W,hW,hSub,hRaw,hInd⟩ := Kyprianou.Ch06.WorkerC.genuineSubordinatorIndependentLifetime
    Q (P.map T) hs hi U hU hUmap
  letI := hW
  let Path := {p : NNReal → NNReal × NNReal //
      p 0 = (0,0) ∧ Monotone (fun t => (p t).1) ∧
      Monotone (fun t => (p t).2) ∧
      ∀ t, ContinuousWithinAt p (Ici t) t ∧
        (t = 0 ∨ ∃ x, Tendsto p (nhdsWithin t (Iio t)) (nhds x))}
  let proj : Path × NNReal → (NNReal → NNReal × NNReal) × NNReal := fun z => (z.1.1,z.2)
  have hproj : Measurable proj := (measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd
  have hLife : W.map Prod.snd = P.map T := by
    change W.map (Prod.snd ∘ proj) = P.map T
    rw [← Measure.map_map measurable_snd hproj,hRaw,Measure.map_snd_prod,measure_univ,one_smul]
  let e (x : NNReal × NNReal) : WithTop NNReal × WithTop NNReal := (↑x.1,↑x.2)
  have hem : Measurable e := (WithTop.measurable_coe.comp measurable_fst).prodMk
    (WithTop.measurable_coe.comp measurable_snd)
  let kill (w : Omega) (t : NNReal) := if t < T w then e (Y t w) else (⊤,⊤)
  let killRaw (z : (NNReal → NNReal × NNReal) × NNReal) (t : NNReal) :=
    if t < z.2 then e (z.1 t) else (⊤,⊤)
  have hkill : Measurable kill := measurable_pi_lambda _ fun t =>
    (hem.comp (hYm t)).ite (measurableSet_lt measurable_const hT) measurable_const
  have hkillRaw : Measurable killRaw := measurable_pi_lambda _ fun t =>
    (hem.comp ((measurable_pi_apply t).comp measurable_fst)).ite
      (measurableSet_lt measurable_const measurable_snd) measurable_const
  let K (z : Path × NNReal) := killRaw (proj z)
  have hK : Measurable K := hkillRaw.comp hproj
  have hcyl (k : Nat) (times : Fin k → NNReal)
      (A : Fin k → Set (WithTop NNReal × WithTop NNReal)) (hA : ∀ i, MeasurableSet (A i))
      (B : Set NNReal) (hB : MeasurableSet B) :
      P {w | T w ∈ B ∧ ∀ i, kill w (times i) ∈ A i} =
        W {z | z.2 ∈ B ∧ ∀ i, K z (times i) ∈ A i} := by
    have h := Kyprianou.Ch06.WorkerC.killedLifetimeCylinderLaw
      P F hF hFm T hT hT0 hPos hTail Y hY Q hLaw k times A hA B hB
    let D : Set ((NNReal → NNReal × NNReal) × NNReal) :=
      {z | z.2 ∈ B ∧ ∀ i, killRaw z (times i) ∈ A i}
    have hm : MeasurableSet D := by
      change MeasurableSet (Prod.snd ⁻¹' B ∩ {z | ∀ i, killRaw z (times i) ∈ A i})
      refine (measurable_snd hB).inter ?_
      rw [show {z | ∀ i, killRaw z (times i) ∈ A i} =
        ⋂ i, (fun z => killRaw z (times i)) ⁻¹' A i from by ext z; simp]
      exact MeasurableSet.iInter fun i => ((measurable_pi_apply (times i)).comp hkillRaw) (hA i)
    change P {w | T w ∈ B ∧ ∀ i, kill w (times i) ∈ A i} = W (proj ⁻¹' D)
    rw [← Measure.map_apply hproj hm,hRaw]
    exact h
  refine ⟨W,hW,hSub,hLife,hInd,?_,?_⟩
  · intro k times A hA
    simpa only [mem_univ,true_and] using hcyl k times A hA univ MeasurableSet.univ
  · change P.map (fun w => (T w,kill w)) = W.map (fun z => (z.2,K z))
    letI : IsProbabilityMeasure (P.map (fun w => (T w,kill w))) :=
      Measure.isProbabilityMeasure_map (hT.prodMk hkill).aemeasurable
    letI : IsProbabilityMeasure (W.map (fun z => (z.2,K z))) :=
      Measure.isProbabilityMeasure_map (measurable_snd.prodMk hK).aemeasurable
    apply Kyprianou.Ch06.WorkerC.jointKilledCylinderMeasureExt
    intro k times A B hA hB
    have hm : MeasurableSet {p : NNReal → WithTop NNReal × WithTop NNReal | ∀ i, p (times i) ∈ A i} := by
      rw [show {p : NNReal → WithTop NNReal × WithTop NNReal | ∀ i, p (times i) ∈ A i} =
        ⋂ i, (fun p => p (times i)) ⁻¹' A i from by ext p; simp]
      exact MeasurableSet.iInter fun i => (measurable_pi_apply (times i)) (hA i)
    rw [Measure.map_apply (hT.prodMk hkill) (hB.prod hm),
      Measure.map_apply (measurable_snd.prodMk hK) (hB.prod hm)]
    exact hcyl k times A hA B hB
