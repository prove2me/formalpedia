-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.finiteCylindersImplyPathIndependence
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T12:15:50.88255+00:00
-- url     : https://prove2.me/submissions/8cf068b4-1f54-4eb2-8e89-714d8cf8bcb7

import Mathlib.Probability.Independence.Process.Basic
import Mathlib.MeasureTheory.MeasurableSpace.Pi

set_option autoImplicit false
open MeasureTheory ProbabilityTheory MeasurableSpace Set

/-- Finite measurable rectangle independence extends to independence of the
entire process from the external random variable. -/
theorem solution
    {Ω I E H : Type} [MeasurableSpace Ω] [MeasurableSpace E] [MeasurableSpace H]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (X : I → Ω → E) (T : Ω → H)
    (hX : ∀ i, Measurable (X i)) (hT : Measurable T)
    (hrect : ∀ (k : Nat) (times : Fin k → I) (A : Fin k → Set E) (B : Set H),
      (∀ i, MeasurableSet (A i)) → MeasurableSet B →
      P {w | T w ∈ B ∧ ∀ i, X (times i) w ∈ A i} =
        P {w | T w ∈ B} * P {w | ∀ i, X (times i) w ∈ A i}) :
    IndepFun T (fun w i => X i w) P := by
  classical
  apply IndepFun.indepFun_process hT hX
  intro J
  let F : Ω → (J → E) := fun w j => X j.val w
  have hF : Measurable F := measurable_pi_lambda _ fun j => hX j.val
  let S : Set (Set H) := {s | MeasurableSet s}
  let R : Set (Set (J → E)) :=
    Set.pi univ '' Set.pi univ (fun _ : J => {s : Set E | MeasurableSet s})
  let C : Set (Set Ω) := Set.preimage T '' S
  let D : Set (Set Ω) := Set.preimage F '' R
  have hC : IsPiSystem C := by
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩ _
    exact ⟨s ∩ t, hs.inter ht, rfl⟩
  have hR : IsPiSystem R := isPiSystem_pi
  have hD : IsPiSystem D := by
    rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩ hst
    refine ⟨s ∩ t, hR s hs t ht ?_, rfl⟩
    obtain ⟨w, hw⟩ := hst
    exact ⟨F w, hw⟩
  have hgenC : (inferInstance : MeasurableSpace H).comap T = generateFrom C := by
    rw [← comap_generateFrom]
    congr 1
    exact generateFrom_measurableSet.symm
  have hgenD : (inferInstance : MeasurableSpace (J → E)).comap F = generateFrom D := by
    rw [← comap_generateFrom]
    congr 1
    exact generateFrom_pi.symm
  have h : IndepSets C D P := by
    simp only [IndepSets, Kernel.IndepSets, ae_dirac_eq, Filter.eventually_pure, Kernel.const_apply]
    rintro _ _ ⟨B, hB, rfl⟩ ⟨_, ⟨A, hA, rfl⟩, rfl⟩
    let e : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm
    have hA' : ∀ j : J, MeasurableSet (A j) := fun j => hA j (mem_univ j)
    have he : ∀ w : Ω, (∀ i, X (e i).val w ∈ A (e i)) ↔
        ∀ j : J, X j.val w ∈ A j := by
      intro w
      exact (e.surjective.forall (p := fun j : J => X j.val w ∈ A j)).symm
    simpa only [he, Set.preimage, Set.mem_ofPred_eq, Set.mem_inter_iff,
      Set.mem_univ_pi, F, Set.ofPred_and] using
      hrect _ (fun i => (e i).val) (fun i => A (e i)) B (fun i => hA' (e i)) hB
  exact h.indep hT.comap_le hF.comap_le hC hD hgenC hgenD
