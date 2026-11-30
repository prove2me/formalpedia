-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.jointKilledCylinderMeasureExt
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T19:46:07.512607+00:00
-- url     : https://prove2.me/submissions/6e50f37e-0854-4052-830c-575843655350

import Mathlib.Probability.Process.FiniteDimensionalLaws
import Mathlib.MeasureTheory.Measure.Prod
open MeasureTheory Set MeasurableSpace ProbabilityTheory
set_option autoImplicit false

/-- Finite joint coordinate cylinders with a lifetime rectangle determine the entire law. -/
theorem solution {I E V : Type} [MeasurableSpace E] [MeasurableSpace V]
    (mu nu : Measure (V × (I → E))) [IsFiniteMeasure mu] [IsFiniteMeasure nu]
    (h : ∀ (k : Nat) (times : Fin k → I) (A : Fin k → Set E)
      (B : Set V), (∀ j, MeasurableSet (A j)) → MeasurableSet B →
      mu (B ×ˢ {z | ∀ j, z (times j) ∈ A j}) =
        nu (B ×ˢ {z | ∀ j, z (times j) ∈ A j})) :
    mu = nu := by
  classical
  apply Measure.ext_prod
  intro B C hB hC
  let r (rho : Measure (V × (I → E))) :=
    (rho.restrict (B ×ˢ (Set.univ : Set (I → E)))).map Prod.snd
  have hr (rho : Measure (V × (I → E))) (D : Set (I → E)) (hD : MeasurableSet D) :
      r rho D = rho (B ×ˢ D) := by
    rw [Measure.map_apply measurable_snd hD,
      Measure.restrict_apply (measurable_snd hD)]
    congr 1
    ext x
    simp [and_comm]
  letI : IsFiniteMeasure (r mu) := by dsimp [r]; infer_instance
  letI : IsFiniteMeasure (r nu) := by dsimp [r]; infer_instance
  have hf (J : Finset I) : (r mu).map J.restrict = (r nu).map J.restrict := by
    let G : Set (Set (J → E)) :=
      Set.pi univ '' Set.pi univ (fun _ : J => {s : Set E | MeasurableSet s})
    have hg : IsPiSystem G := isPiSystem_pi
    have hgen : (inferInstance : MeasurableSpace (J → E)) = generateFrom G := generateFrom_pi.symm
    apply Measure.ext_of_generateFrom_of_iUnion G (fun _ => univ) hgen hg
    · ext z
      simp only [mem_iUnion,mem_univ,exists_const]
    · intro n
      refine ⟨fun _ => univ, ?_, ?_⟩
      · exact fun _ _ => MeasurableSet.univ
      · ext z; simp only [mem_univ_pi,mem_univ]; exact ⟨fun _ => True.intro,fun _ _ => True.intro⟩
    · intro n
      exact measure_ne_top _ _
    · rintro D ⟨A,hA,rfl⟩
      have hmA (j : J) : MeasurableSet (A j) := hA j (mem_univ j)
      have hm : MeasurableSet (Set.pi univ A) :=
        MeasurableSet.pi (Set.countable_univ) (fun j _ => hmA j)
      rw [Measure.map_apply (Finset.measurable_restrict J) hm,
        Measure.map_apply (Finset.measurable_restrict J) hm,
        hr _ _ (Finset.measurable_restrict J hm),
        hr _ _ (Finset.measurable_restrict J hm)]
      let e : Fin (Fintype.card J) ≃ J := (Fintype.equivFin J).symm
      have he : J.restrict ⁻¹' Set.pi univ A =
        {z : I → E | ∀ j : Fin (Fintype.card J), z (e j).val ∈ A (e j)} := by
        ext z
        simp only [mem_preimage,mem_univ_pi,mem_setOf_eq]
        change (∀ j : J, z j.val ∈ A j) ↔ ∀ j : Fin (Fintype.card J), z (e j).val ∈ A (e j)
        exact e.surjective.forall
      rw [he]
      exact h _ (fun j => (e j).val) (fun j => A (e j)) B (fun j => hmA (e j)) hB
  let f (J : Finset I) : Measure (J → E) := (r nu).map J.restrict
  letI (J : Finset I) : IsFiniteMeasure (f J) := by dsimp [f]; infer_instance
  have hmu : IsProjectiveLimit (α := fun _ : I => E) (r mu) f := hf
  have hnu : IsProjectiveLimit (α := fun _ : I => E) (r nu) f := fun _ => rfl
  have he := hmu.unique hnu
  rw [← hr mu C hC, ← hr nu C hC, he]
