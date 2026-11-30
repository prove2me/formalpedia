-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.markedClockFullPathIndependence
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T15:33:24.645184+00:00
-- url     : https://prove2.me/submissions/f3da69fe-1be9-44bb-9910-9efe179e1349

import Mathlib.Probability.Independence.Process.Basic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.Algebra.BigOperators.Fin
open MeasureTheory ProbabilityTheory MeasurableSpace Set
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution {Omega I E : Type} [MeasurableSpace Omega] [MeasurableSpace E]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (M : Nat → Omega → NNReal) (X : I → Omega → E)
    (hM : ∀ i, Measurable (M i)) (hX : ∀ t, Measurable (X t))
    (hPrefix : ∀ (k : Nat) (A : Fin k → Set NNReal),
      (∀ i, MeasurableSet (A i)) →
      P {w | ∀ i : Fin k, M i w ∈ A i} =
        ∏ i : Fin k, P {w | M i w ∈ A i})
    (hRect : ∀ (k m : Nat) (A : Fin k → Set NNReal)
      (B : Fin m → Set E) (times : Fin m → I),
      (∀ i, MeasurableSet (A i)) → (∀ j, MeasurableSet (B j)) →
      P {w | (∀ i : Fin k, M i w ∈ A i) ∧ (∀ j : Fin m, X (times j) w ∈ B j)} =
        P {w | ∀ i : Fin k, M i w ∈ A i} * P {w | ∀ j : Fin m, X (times j) w ∈ B j}) :
    iIndepFun M P ∧ IndepFun (fun w i => M i w) (fun w t => X t w) P := by
  classical
  have hFill (J : Finset Nat) (A : Nat → Set NNReal) :
      ∀ w : Omega, (∀ j ∈ J, M j w ∈ A j) ↔
        ∀ j : Fin (J.sup id + 1), M j w ∈ (if j.val ∈ J then A j else univ) := by
    intro w
    constructor
    · intro h j
      split_ifs with hj
      · exact h j hj
      · exact mem_univ _
    · intro h j hj
      have hlt : j < J.sup id + 1 := Nat.lt_succ_of_le (Finset.le_sup (f := id) hj)
      simpa [hj] using h ⟨j,hlt⟩
  constructor
  · apply iIndepFun_iff_measure_inter_preimage_eq_mul.mpr
    intro J A hA
    let n := J.sup id + 1
    let B : Fin n → Set NNReal := fun j => if j.val ∈ J then A j else univ
    have hB (j : Fin n) : MeasurableSet (B j) := by
      dsimp [B]
      split_ifs with hj
      · exact hA j hj
      · exact MeasurableSet.univ
    have he : (⋂ j ∈ J, M j ⁻¹' A j) = {w | ∀ j : Fin n, M j w ∈ B j} := by
      ext w
      simpa only [mem_iInter,mem_preimage,mem_ofPred_eq] using hFill J A w
    rw [he,hPrefix n B hB]
    have hprod : (∏ j : Fin n, P {w | M j w ∈ B j}) =
        ∏ j ∈ Finset.range n, P (M j ⁻¹' (if j ∈ J then A j else univ)) := by
      rw [← Fin.prod_univ_eq_prod_range]
      apply Finset.prod_congr rfl
      intro j _
      rfl
    rw [hprod]
    have hJ : J ⊆ Finset.range n := fun j hj =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hj))
    calc
      (∏ j ∈ Finset.range n, P (M j ⁻¹' (if j ∈ J then A j else univ))) = ∏ j ∈ J, P (M j ⁻¹' (if j ∈ J then A j else univ)) := by
        symm
        apply Finset.prod_subset hJ
        intro j _ hj
        simp [hj]
      _ = _ := by
        apply Finset.prod_congr rfl
        intro j hj
        simp [hj]
  · apply IndepFun.process_indepFun_process hM hX
    intro J K
    let U : Omega → (J → NNReal) := fun w j => M j.val w
    let V : Omega → (K → E) := fun w j => X j.val w
    have hU : Measurable U := measurable_pi_lambda _ (fun j => hM j.val)
    have hV : Measurable V := measurable_pi_lambda _ (fun j => hX j.val)
    let C : Set (Set Omega) := Set.preimage U ''
      (Set.pi univ '' Set.pi univ (fun _ : J => {s : Set NNReal | MeasurableSet s}))
    let D : Set (Set Omega) := Set.preimage V ''
      (Set.pi univ '' Set.pi univ (fun _ : K => {s : Set E | MeasurableSet s}))
    have hC : IsPiSystem C := by
      rintro _ ⟨s,hs,rfl⟩ _ ⟨t,ht,rfl⟩ hst
      refine ⟨s ∩ t,isPiSystem_pi s hs t ht ?_,rfl⟩
      obtain ⟨w,hw⟩ := hst
      exact ⟨U w,hw⟩
    have hD : IsPiSystem D := by
      rintro _ ⟨s,hs,rfl⟩ _ ⟨t,ht,rfl⟩ hst
      refine ⟨s ∩ t,isPiSystem_pi s hs t ht ?_,rfl⟩
      obtain ⟨w,hw⟩ := hst
      exact ⟨V w,hw⟩
    have hgenC : (inferInstance : MeasurableSpace (J → NNReal)).comap U =
        generateFrom C := by
      rw [← comap_generateFrom]
      congr 1
      exact generateFrom_pi.symm
    have hgenD : (inferInstance : MeasurableSpace (K → E)).comap V =
        generateFrom D := by
      rw [← comap_generateFrom]
      congr 1
      exact generateFrom_pi.symm
    have h : IndepSets C D P := by
      simp only [IndepSets,Kernel.IndepSets,ae_dirac_eq,Filter.eventually_pure,Kernel.const_apply]
      rintro _ _ ⟨_,⟨A,hA,rfl⟩,rfl⟩ ⟨_,⟨B,hB,rfl⟩,rfl⟩
      let n := J.sup id+1
      let A' : Nat → Set NNReal := fun j => if hj : j ∈ J then A ⟨j,hj⟩ else univ
      let A'' : Fin n → Set NNReal := fun j => if j.val ∈ J then A' j else univ
      let e : Fin (Fintype.card K) ≃ K := (Fintype.equivFin K).symm
      have hA'' (j : Fin n) : MeasurableSet (A'' j) := by
        dsimp [A'',A']
        split_ifs with hj
        · exact hA ⟨j,hj⟩ (mem_univ _)
        · exact MeasurableSet.univ
      have ha (w : Omega) : (∀ j : J, M j.val w ∈ A j) ↔
          ∀ j : Fin n, M j w ∈ A'' j := by
        rw [← hFill J A' w]
        constructor
        · intro h j hj
          simpa [A',hj] using h ⟨j,hj⟩
        · intro h j
          simpa [A',j.property] using h j j.property
      have hb (w : Omega) : (∀ j : K, X j.val w ∈ B j) ↔
          ∀ j, X (e j).val w ∈ B (e j) := (e.surjective.forall (p := fun j : K => X j.val w ∈ B j))
      simpa only [Set.preimage,Set.mem_ofPred_eq,Set.mem_inter_iff,
        Set.mem_univ_pi,U,V,Set.ofPred_and,ha,hb] using
        hRect n _ A'' (fun j => B (e j)) (fun j => (e j).val)
          hA'' (fun j => hB (e j) (mem_univ _))
    exact h.indep hU.comap_le hV.comap_le hC hD hgenC hgenD
