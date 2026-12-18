-- Prove2me | solution 1 for CalibMechDesign.prefixStatisticExpectation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T22:15:22.484625+00:00
-- url     : https://prove2.me/submissions/7052e780-9073-42da-8912-4cc6f0734ff8

import Theorems.hex_9d.hex_ec.Thm_CalibMechDesign_playLawPrefix

open CalibMechDesign MeasureTheory ProbabilityTheory Finset

private theorem takeLaw {S Θ M A : Type*} [Fintype S] [Fintype Θ] [Fintype M] [Fintype A]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ]
    [MeasurableSpace M] [DiscreteMeasurableSpace M] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (ρ : Measure S) [IsProbabilityMeasure ρ] (f : Θ → ℝ) (hf : f ∈ stdSimplex ℝ Θ)
    (a0 : A) (φ : DynMech S M A) (hφ : φ.IsMarkov) (st : AgentStrategy Θ M A) (hs : st.IsValid)
    (n t : ℕ) (ht : n ≤ t) :
    (playLaw ρ f a0 φ st t).map (fun x => (x.1,fun i : Fin n => x.2 (i.castLE ht))) = playLaw ρ f a0 φ st n := by
  classical
  have : DiscreteMeasurableSpace (M ⊕ Unit) := ⟨fun _ => measurableSet_sum_iff.mpr ⟨.of_discrete,.of_discrete⟩⟩
  induction t,ht using Nat.le_induction with
  | base => simpa using Measure.map_id (μ := playLaw ρ f a0 φ st n)
  | succ t h ih =>
    rw [← ih,← playLawPrefix ρ f hf a0 φ hφ st hs t,Measure.map_map Measurable.of_discrete Measurable.of_discrete]
    rfl

open scoped ENNReal
private theorem playMass {S Θ M A : Type*} [Fintype S] [Fintype Θ] [Fintype M] [Fintype A]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ]
    [MeasurableSpace M] [DiscreteMeasurableSpace M] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (ρ : Measure S) (f : Θ → ℝ) (a0 : A) (φ : DynMech S M A) (st : AgentStrategy Θ M A)
    (t : ℕ) (s : S) (h : Fin t → Rec Θ M A) (r : Rec Θ M A) :
    playLaw ρ f a0 φ st (t+1) {(s, Fin.snoc (α := fun _ : Fin (t+1) => Rec Θ M A) h r)} =
      playLaw ρ f a0 φ st t {(s,h)} * stepLaw f a0 φ st t (s,h) {r} := by
  classical
  have : DiscreteMeasurableSpace (M ⊕ Unit) := ⟨fun _ => measurableSet_sum_iff.mpr ⟨.of_discrete,.of_discrete⟩⟩
  rw [playLaw,Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable,lintegral_fintype]
  rw [sum_eq_single (s,h)]
  · rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
    have he : (fun r' : Rec Θ M A => (s,Fin.snoc (α := fun _ : Fin (t+1) => Rec Θ M A) h r')) ⁻¹' {(s,Fin.snoc (α := fun _ : Fin (t+1) => Rec Θ M A) h r)} = {r} := by
      ext r'; simp only [Set.mem_preimage,Set.mem_singleton_iff,Prod.mk.injEq,true_and]
      constructor
      · intro eq; simpa using congrFun eq (Fin.last t)
      · rintro rfl; rfl
    rw [he,mul_comm]
  · rintro ⟨s',h'⟩ _ hn
    rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
    have he : (fun r' : Rec Θ M A => (s',Fin.snoc (α := fun _ : Fin (t+1) => Rec Θ M A) h' r')) ⁻¹' {(s,Fin.snoc (α := fun _ : Fin (t+1) => Rec Θ M A) h r)} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro r' hr
      change (s', Fin.snoc (α := fun _ : Fin (t+1) => Rec Θ M A) h' r') = (s, Fin.snoc (α := fun _ : Fin (t+1) => Rec Θ M A) h r) at hr
      have he := congrArg (fun x : S × (Fin (t+1) → Rec Θ M A) => (x.1,Fin.init x.2)) hr
      exact hn (by simpa using he)
    simp [he]
  · simp

private theorem playProb {S Θ M A : Type*} [Fintype S] [Fintype Θ] [Fintype M] [Fintype A]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ]
    [MeasurableSpace M] [DiscreteMeasurableSpace M] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (ρ : Measure S) [IsProbabilityMeasure ρ] (f : Θ → ℝ) (hf : f ∈ stdSimplex ℝ Θ)
    (a0 : A) (φ : DynMech S M A) (hφ : φ.IsMarkov) (st : AgentStrategy Θ M A) (hs : st.IsValid)
    (T : ℕ) : IsProbabilityMeasure (playLaw ρ f a0 φ st T) := by
  classical
  have : DiscreteMeasurableSpace (M ⊕ Unit) := ⟨fun _ => measurableSet_sum_iff.mpr ⟨.of_discrete,.of_discrete⟩⟩
  have step (t) (x : S × (Fin t → Rec Θ M A)) : IsProbabilityMeasure (stepLaw f a0 φ st t x) := by
    have : IsMarkovKernel (φ.κ t) := hφ t
    have : IsMarkovKernel (st.σ t) := (hs t).2.2
    constructor
    unfold stepLaw
    simp only [Measure.finsetSum_apply, Measure.smul_apply, Measure.add_apply,smul_eq_mul,
      Measure.bind_apply MeasurableSet.univ (Measurable.of_discrete.aemeasurable),
      Measure.map_apply Measurable.of_discrete MeasurableSet.univ,Set.preimage_univ,
      measure_univ,lintegral_one,mul_one]
    convert hf.2 ▸ (ENNReal.ofReal_sum_of_nonneg (s := univ) (fun i _ => hf.1 i)).symm using 1
    all_goals try simp
    apply sum_congr rfl; intro θ _
    rw [← ENNReal.ofReal_add ((hs t).2.1 _).1 (sub_nonneg.mpr ((hs t).2.1 _).2)]
    simp
  induction T with
  | zero => exact Measure.isProbabilityMeasure_map Measurable.of_discrete.aemeasurable
  | succ t ih =>
    constructor
    rw [playLaw,Measure.bind_apply MeasurableSet.univ Measurable.of_discrete.aemeasurable]
    simp [Measure.map_apply Measurable.of_discrete MeasurableSet.univ, measure_univ]


theorem solution {S Θ M A : Type*} [Fintype S] [Fintype Θ] [Fintype M] [Fintype A]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ]
    [MeasurableSpace M] [DiscreteMeasurableSpace M] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (ρ : Measure S) [IsProbabilityMeasure ρ] (f : Θ → ℝ) (hf : f ∈ stdSimplex ℝ Θ)
    (a0 : A) (φ : DynMech S M A) (hφ : φ.IsMarkov) (st : AgentStrategy Θ M A) (hs : st.IsValid)
    (T : ℕ) (i : Fin T) (g : S → (Fin i.val → Rec Θ M A) → Rec Θ M A → ℝ) :
    (∫ x, g x.1 (fun l => x.2 (l.castLE i.isLt.le)) (x.2 i) ∂playLaw ρ f a0 φ st T) =
      ∫ x, ∑ r, (stepLaw f a0 φ st i.val x {r}).toReal * g x.1 x.2 r ∂playLaw ρ f a0 φ st i.val := by
  classical
  have : DiscreteMeasurableSpace (M ⊕ Unit) := ⟨fun _ => measurableSet_sum_iff.mpr ⟨.of_discrete,.of_discrete⟩⟩
  let P := playLaw ρ f a0 φ st
  have hP (t : ℕ) : IsProbabilityMeasure (P t) := playProb _ _ hf _ _ hφ _ hs t
  let first (x : S × (Fin T → Rec Θ M A)) := (x.1,fun l : Fin (i.val+1) => x.2 (l.castLE i.isLt))
  let F (x : S × (Fin (i.val+1) → Rec Θ M A)) := g x.1 (Fin.init x.2) (x.2 (Fin.last i.val))
  change (∫ x, F (first x) ∂P T) = ∫ x, _ ∂P i.val
  rw [← integral_map (Measurable.of_discrete (f := first)).aemeasurable (Measurable.of_discrete (f := F)).aestronglyMeasurable]
  rw [show (P T).map first = P (i.val+1) from takeLaw _ _ hf _ _ hφ _ hs _ _ i.isLt]
  rw [integral_fintype Integrable.of_finite,integral_fintype Integrable.of_finite]
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type]
  apply sum_congr rfl; intro s _
  rw [← (Fin.snocEquiv (fun _ : Fin (i.val+1) => Rec Θ M A)).sum_comp,Fintype.sum_prod_type]
  rw [sum_comm]
  change (∑ h, ∑ r, (P (i.val+1) {(s,Fin.snoc (α := fun _ : Fin (i.val+1) => Rec Θ M A) h r)}).toReal •
    F (s,Fin.snoc h r)) = _
  simp only [P,playMass,ENNReal.toReal_mul,F,Fin.init_snoc,Fin.snoc_last,smul_eq_mul,mul_assoc,mul_sum,measureReal_def]
