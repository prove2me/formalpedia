-- Prove2me | solution 1 for CalibMechDesign.explorationContinuationValue
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T21:43:02.187606+00:00
-- url     : https://prove2.me/submissions/112642ee-4ff0-484e-b72e-fd71516a49dc

import Theorems.hex_9d.hex_ec.Thm_CalibMechDesign_playLawPrefix
import Definitions.hex_13.hex_a5.Def_CalibMechDesign_Dynamic

open CalibMechDesign MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

private theorem stepProb {S Θ M A : Type*} [Fintype S] [Fintype Θ] [Fintype M] [Fintype A]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ]
    [MeasurableSpace M] [DiscreteMeasurableSpace M] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (f : Θ → ℝ) (hf : f ∈ stdSimplex ℝ Θ)
    (a0 : A) (φ : DynMech S M A) (hφ : φ.IsMarkov) (st : AgentStrategy Θ M A) (hs : st.IsValid)
    (t : ℕ) (x : S × (Fin t → Rec Θ M A)) : IsProbabilityMeasure (stepLaw f a0 φ st t x) := by
  classical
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

private theorem playPrefix {S Θ M A : Type*} [Fintype S] [Fintype Θ] [Fintype M] [Fintype A]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ]
    [MeasurableSpace M] [DiscreteMeasurableSpace M] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (ρ : Measure S) [IsProbabilityMeasure ρ] (f : Θ → ℝ) (hf : f ∈ stdSimplex ℝ Θ)
    (a0 : A) (φ : DynMech S M A) (hφ : φ.IsMarkov) (st : AgentStrategy Θ M A) (hs : st.IsValid)
    (t : ℕ) :
    (playLaw ρ f a0 φ st (t+1)).map (fun x => (x.1, Fin.init x.2)) = playLaw ρ f a0 φ st t := by
  classical
  have : DiscreteMeasurableSpace (M ⊕ Unit) := ⟨fun _ => measurableSet_sum_iff.mpr ⟨.of_discrete,.of_discrete⟩⟩
  have hstep := stepProb f hf a0 φ hφ st hs t
  ext B hB
  rw [Measure.map_apply Measurable.of_discrete hB,playLaw,Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable]
  calc
    _ = ∫⁻ x, B.indicator 1 x ∂playLaw ρ f a0 φ st t := by
      apply lintegral_congr
      intro x
      rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
      by_cases hx : x ∈ B
      · have e : (fun r : Rec Θ M A => (x.1, Fin.snoc x.2 r)) ⁻¹' ((fun y : S × (Fin (t+1) → Rec Θ M A) => (y.1, Fin.init y.2)) ⁻¹' B) = Set.univ := by
          ext r; simp [hx]
        rw [e,measure_univ,Set.indicator_of_mem hx]; rfl
      · have e : (fun r : Rec Θ M A => (x.1, Fin.snoc x.2 r)) ⁻¹' ((fun y : S × (Fin (t+1) → Rec Θ M A) => (y.1, Fin.init y.2)) ⁻¹' B) = ∅ := by
          ext r; simp [hx]
        rw [e,measure_empty,Set.indicator_of_notMem hx]
    _ = _ := by simp [lintegral_indicator hB]

private theorem recordMass {S Θ M A : Type*} [Fintype S] [Fintype Θ] [Fintype M] [Fintype A]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ]
    [MeasurableSpace M] [DiscreteMeasurableSpace M] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (ρ : Measure S) [IsProbabilityMeasure ρ] (f : Θ → ℝ) (hf : f ∈ stdSimplex ℝ Θ)
    (a0 : A) (φ : DynMech S M A) (hφ : φ.IsMarkov) (st : AgentStrategy Θ M A) (hs : st.IsValid)
    (T : ℕ) (i : Fin T) (s : S) (r : Rec Θ M A) :
    playLaw ρ f a0 φ st T {x | x.1 = s ∧ x.2 i = r} =
      ∑ h : (Fin i.val → Rec Θ M A), playLaw ρ f a0 φ st i.val {(s,h)} * stepLaw f a0 φ st i.val (s,h) {r} := by
  classical
  have : DiscreteMeasurableSpace (M ⊕ Unit) := ⟨fun _ => measurableSet_sum_iff.mpr ⟨.of_discrete,.of_discrete⟩⟩
  induction T with
  | zero => exact Fin.elim0 i
  | succ t ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [playLaw,Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable,lintegral_fintype,Fintype.sum_prod_type]
      rw [sum_eq_single s]
      · apply sum_congr rfl; intro h _
        rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,mul_comm]
        congr 2
        ext x; simp
      · intro b _ hb
        apply sum_eq_zero; intro h _
        rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
        have he : (fun x : Rec Θ M A => (b, Fin.snoc (α := fun _ : Fin (t+1) => Rec Θ M A) h x)) ⁻¹' {y | y.1 = s ∧ y.2 (Fin.last t) = r} = ∅ := by ext; simp [hb]
        simp [he]
      · simp
    · have hp := congrArg (fun (m : Measure (S × (Fin t → Rec Θ M A))) => m {x | x.1 = s ∧ x.2 j = r})
          (playPrefix ρ f hf a0 φ hφ st hs t)
      rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete] at hp
      exact hp.trans (ih j)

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

private theorem stagePayoff {S Θ M A : Type*} [Fintype S] [Fintype Θ] [Fintype M] [Fintype A]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ]
    [MeasurableSpace M] [DiscreteMeasurableSpace M] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (ρ : Measure S) [IsProbabilityMeasure ρ] (f : Θ → ℝ) (hf : f ∈ stdSimplex ℝ Θ)
    (a0 : A) (u : A → Θ → S → ℝ) (φ : DynMech S M A) (hφ : φ.IsMarkov)
    (st : AgentStrategy Θ M A) (hs : st.IsValid) (T : ℕ) :
    avgPayoff ρ f a0 u φ st T = (1 / (T:ℝ)) * ∑ i : Fin T,
      ∫ x, ∑ r : Rec Θ M A, (stepLaw f a0 φ st i x {r}).toReal * u r.2.2 r.1 x.1 ∂playLaw ρ f a0 φ st i := by
  classical
  have : DiscreteMeasurableSpace (M ⊕ Unit) := ⟨fun _ => measurableSet_sum_iff.mpr ⟨.of_discrete,.of_discrete⟩⟩
  let P := playLaw ρ f a0 φ st
  have hP (n) : IsProbabilityMeasure (P n) := playProb ρ f hf a0 φ hφ st hs n
  have hstep (n x) : IsProbabilityMeasure (stepLaw f a0 φ st n x) := stepProb f hf a0 φ hφ st hs n x
  unfold avgPayoff
  rw [integral_const_mul,integral_finsetSum _ (fun i _ => Integrable.of_finite (μ := P T))]
  congr 1; apply sum_congr rfl; intro i _
  let pick (x : S × (Fin T → Rec Θ M A)) := (x.1,x.2 i)
  let V (y : S × Rec Θ M A) := u y.2.2.2 y.2.1 y.1
  change (∫ x, V (pick x) ∂P T) = ∫ x, _ ∂P i.val
  rw [← integral_map (Measurable.of_discrete (f := pick)).aemeasurable (Measurable.of_discrete (f := V)).aestronglyMeasurable]
  rw [integral_fintype (Integrable.of_finite (f := V)),integral_fintype (Integrable.of_finite (μ := P i.val))]
  conv_lhs => rw [Fintype.sum_prod_type]
  conv_rhs => rw [Fintype.sum_prod_type]
  simp only [measureReal_def,smul_eq_mul,Measure.map_apply Measurable.of_discrete (measurableSet_singleton _)]
  apply sum_congr rfl; intro s _
  have hz (r : Rec Θ M A) : pick ⁻¹' {(s,r)} = {x | x.1 = s ∧ x.2 i = r} := by ext; simp [pick]
  have hreal (r : Rec Θ M A) : (P T {x | x.1 = s ∧ x.2 i = r}).toReal =
      ∑ h : Fin i.val → Rec Θ M A, (P i.val {(s,h)}).toReal * (stepLaw f a0 φ st i (s,h) {r}).toReal := by
    rw [show P T {x | x.1 = s ∧ x.2 i = r} = _ from recordMass ρ f hf a0 φ hφ st hs T i s r,
      ENNReal.toReal_sum (fun h _ => ENNReal.mul_ne_top (measure_ne_top (P i.val) _) (measure_ne_top (stepLaw f a0 φ st i (s,h)) _))]
    simp only [ENNReal.toReal_mul,P]
  simp_rw [hz,hreal]
  simp only [ENNReal.toReal_mul,sum_mul,mul_sum]; rw [sum_comm]
  apply sum_congr rfl; intro h _
  apply sum_congr rfl; intro r _; simp [V,P,mul_assoc]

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

private theorem playTake {S Θ M A : Type*} [Fintype S] [Fintype Θ] [Fintype M] [Fintype A]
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

private theorem repStep {Ω E Θ M A : Type*} [Fintype Ω] [Fintype E] [Fintype Θ] [Fintype M] [Fintype A]
    [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] [MeasurableSpace E] [DiscreteMeasurableSpace E]
    [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ] [MeasurableSpace M] [DiscreteMeasurableSpace M]
    [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (f : Θ → ℝ) (a0 : A) (φ : M → Ω × E → A → ℝ) (st : AgentStrategy Θ M A) (hst : IsRepStrategy st)
    (t : ℕ) (s : Ω × E) (h : Fin t → Rec Θ M A) (θ : Θ) (m : M) (a : A) :
    stepLaw f a0 (repeatedAsDyn φ) st t (s,h) {(θ,Sum.inl m,a)} =
      ENNReal.ofReal (f θ) * ((st.σ t (h,θ)) {m} * ENNReal.ofReal (φ m s a)) := by
  classical
  have : DiscreteMeasurableSpace (M ⊕ Unit) := ⟨fun _ => measurableSet_sum_iff.mpr ⟨.of_discrete,.of_discrete⟩⟩
  unfold stepLaw
  simp only [hst.2, sub_self,ENNReal.ofReal_zero,ENNReal.ofReal_one,one_smul,zero_smul,add_zero,
    Measure.finsetSum_apply,Measure.smul_apply,smul_eq_mul,
    Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable,lintegral_fintype,
    Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete,repeatedAsDyn,
    Kernel.comap_apply,Kernel.ofFunOfCountable,Measure.finsetSum_apply,
    Measure.dirac_apply' _ MeasurableSet.of_discrete, Set.indicator_apply,Set.mem_preimage,
    Set.mem_singleton_iff, Prod.mk.injEq,Sum.inl.injEq,Pi.one_apply]
  simp [mul_ite,ite_mul,Finset.mul_sum, ← ite_and, and_assoc,Finset.sum_ite_irrel, mul_comm]
  simp only [Set.indicator_apply, Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq,
    Sum.inl.injEq, Pi.one_apply, ite_and, mul_ite, mul_one, mul_zero,
    sum_ite_irrel, sum_const_zero, sum_ite_eq', mem_univ, if_true, ite_mul, zero_mul]

private theorem repMarkov {Ω E M A : Type*} [Fintype Ω] [Fintype E] [Fintype M] [Fintype A]
    [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] [MeasurableSpace E] [DiscreteMeasurableSpace E]
    [MeasurableSpace M] [DiscreteMeasurableSpace M] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (φ : M → Ω × E → A → ℝ) (hφ : ∀ m s, φ m s ∈ stdSimplex ℝ A) : (repeatedAsDyn φ).IsMarkov := by
  intro t; constructor; intro x
  constructor
  change (∑ a, ENNReal.ofReal (φ x.2.2 x.1 a) • Measure.dirac a) Set.univ = 1
  simp [Measure.finsetSum_apply,← ENNReal.ofReal_sum_of_nonneg (fun a _ => (hφ x.2.2 x.1).1 a),(hφ x.2.2 x.1).2]


open Filter Topology

theorem solution {Ω E Θ M A : Type*} [Fintype Ω] [Fintype E] [Fintype Θ] [Fintype M] [Fintype A]
    [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] [MeasurableSpace E] [DiscreteMeasurableSpace E]
    [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ] [MeasurableSpace M] [DiscreteMeasurableSpace M]
    [MeasurableSpace A] [DiscreteMeasurableSpace A] [Nonempty M]
    (ρ : Measure (Ω × E)) [IsProbabilityMeasure ρ] (f : Θ → ℝ) (hf : f ∈ stdSimplex ℝ Θ)
    (a0 : A) (φ : M → Ω × E → A → ℝ) (hφ : ∀ m s, φ m s ∈ stdSimplex ℝ A)
    (u : A → Θ → (Ω × E) → ℝ) :
    ∃ d : (Ω × E) → Rec Θ M A → ℝ, (∀ s, d s ∈ stdSimplex ℝ (Rec Θ M A)) ∧
      (∀ s j, d s = d j ↔ ∀ m, φ m s = φ m j) ∧
      ∀ (n : ℕ) (D : (Fin n → Rec Θ M A) → Θ → M), ∃ st : AgentStrategy Θ M A, IsRepStrategy st ∧
      Tendsto (fun T => avgPayoff ρ f a0 u (repeatedAsDyn φ) st T) atTop
        (𝓝 (∑ s, (ρ {s}).toReal * ∑ h : Fin n → Rec Θ M A, (∏ i, d s (h i)) *
          ∑ t, f t * ∑ a, φ (D h t) s a * u a t s)) := by
  classical
  have : DiscreteMeasurableSpace (M ⊕ Unit) := ⟨fun _ => measurableSet_sum_iff.mpr ⟨.of_discrete,.of_discrete⟩⟩
  let q := ((Fintype.card M : ℝ))⁻¹
  have hq : 0 < q := inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  let d (s : Ω × E) (r : Rec Θ M A) := r.2.1.elim (fun m => f r.1 * q * φ m s r.2.2) (fun _ => 0)
  have hprob : (Fintype.card M : ℝ) * q = 1 := mul_inv_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
  have hd (s) : d s ∈ stdSimplex ℝ (Rec Θ M A) := by
    constructor
    · rintro ⟨t,m,a⟩; cases m with
      | inr _ => rfl
      | inl m => exact mul_nonneg (mul_nonneg (hf.1 t) hq.le) ((hφ m s).1 a)
    · change (∑ r : Θ × (M ⊕ Unit) × A, d s r) = 1
      simp [d,Fintype.sum_prod_type,Fintype.sum_sum_type,← mul_sum,fun m => (hφ m s).2,nsmul_eq_mul,mul_left_comm,mul_assoc,← mul_assoc,hprob,hf.2]
  refine ⟨d,hd,?_,?_⟩
  · intro s j; constructor
    · intro h m; funext a
      obtain ⟨t,ht⟩ : ∃ t, 0 < f t := by
        by_contra! h; have h0 t := le_antisymm (h t) (hf.1 t); simpa [h0] using hf.2
      exact mul_left_cancel₀ (mul_pos ht hq).ne' (congrFun h (t,Sum.inl m,a))
    · intro h; funext r; rcases r with ⟨t,m,a⟩; cases m <;> simp [d,h]
  intro n D
  let Q : Measure M := ∑ m : M, ENNReal.ofReal q • Measure.dirac m
  have : IsProbabilityMeasure Q := by
    constructor
    simp [Q,Measure.finsetSum_apply,nsmul_eq_mul,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _),hprob]
  let Sg (t : ℕ) (x : (Fin t → Rec Θ M A) × Θ) : Measure M :=
    if ht : n ≤ t then Measure.dirac (D (fun i => x.1 (i.castLE ht)) x.2) else Q
  let st : AgentStrategy Θ M A := ⟨fun _ _ => 1,fun t => Kernel.ofFunOfCountable (Sg t)⟩
  have hs : IsRepStrategy st := by
    refine ⟨fun t => ⟨measurable_const,fun _ => by simp [st],?_⟩,fun _ _ => rfl⟩
    constructor; intro x
    change IsProbabilityMeasure (Sg t x)
    dsimp [Sg]; split_ifs <;> infer_instance
  let κ := repeatedAsDyn φ
  have hκ := repMarkov φ hφ
  let P := playLaw ρ f a0 κ st
  have hP (t) : IsProbabilityMeasure (P t) := playProb _ _ hf _ _ hκ _ hs.1 t
  have hz (t s h θ a) : stepLaw f a0 κ st t (s,h) {(θ,Sum.inr (),a)} = 0 := by
    unfold stepLaw
    simp only [hs.2,sub_self,ENNReal.ofReal_zero,ENNReal.ofReal_one,one_smul,zero_smul,add_zero,
      Measure.finsetSum_apply,Measure.smul_apply,smul_eq_mul,
      Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable,
      Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
    apply sum_eq_zero; intro θ' _
    suffices (∀ m : M, (fun b : A => (θ',Sum.inl m,b)) ⁻¹' {(θ,(Sum.inr () : M ⊕ Unit),a)} = ∅) by simp [this]
    intro m; ext x; simp
  have hearly (t) (ht : t < n) (s h r) : (stepLaw f a0 κ st t (s,h) {r}).toReal = d s r := by
    rcases r with ⟨θ,m,a⟩; cases m with
    | inr _ => simp [hz,d]
    | inl m =>
      rw [repStep f a0 φ st hs]
      change (ENNReal.ofReal (f θ) * ((Sg t (h,θ)) {m} * ENNReal.ofReal (φ m s a))).toReal = _
      simp [Sg,ht.not_ge,Q,Measure.finsetSum_apply,Measure.dirac_apply' _ MeasurableSet.of_discrete,
        Set.indicator_apply,mul_ite,ENNReal.toReal_ofReal hq.le,ENNReal.toReal_ofReal (hf.1 _),ENNReal.toReal_ofReal ((hφ _ _).1 _),d,mul_assoc]
  have hhist (t) (ht : t ≤ n) (s h) : (P t {(s,h)}).toReal = (ρ {s}).toReal * ∏ i, d s (h i) := by
    induction t with
    | zero =>
      change ((ρ.map _) {(s,h)}).toReal = _
      rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
      simp [Set.preimage,funext_iff]
    | succ t ih =>
      have eq : h = Fin.snoc (Fin.init h) (h (Fin.last t)) := (Fin.snoc_init_self h).symm
      conv_lhs => rw [eq]
      rw [show P (t+1) _ = _ from playMass ρ f a0 κ st t s (Fin.init h) (h (Fin.last t)),ENNReal.toReal_mul,
        ih (by omega),hearly t (by omega),Fin.prod_univ_castSucc]
      simp [Fin.init,mul_assoc]
  let V (s : Ω × E) (h : Fin n → Rec Θ M A) := ∑ θ, f θ * ∑ a, φ (D h θ) s a * u a θ s
  let J t := ∫ x, ∑ r : Rec Θ M A, (stepLaw f a0 κ st t x {r}).toReal * u r.2.2 r.1 x.1 ∂P t
  have hpost (t) (ht : n ≤ t) (s h) :
      (∑ r : Rec Θ M A, (stepLaw f a0 κ st t (s,h) {r}).toReal * u r.2.2 r.1 s) =
        V s (fun i => h (i.castLE ht)) := by
    let k := fun i : Fin n => h (i.castLE ht)
    have hm (θ m a) : (stepLaw f a0 κ st t (s,h) {(θ,Sum.inl m,a)}).toReal =
        if m = D k θ then f θ * φ m s a else 0 := by
      rw [repStep f a0 φ st hs]
      change (ENNReal.ofReal (f θ) * ((Sg t (h,θ)) {m} * ENNReal.ofReal (φ m s a))).toReal = _
      by_cases h' : m = D k θ <;> simp [k,Sg,ht,h',Ne.symm,Measure.dirac_apply' _ MeasurableSet.of_discrete,Set.indicator_apply,ENNReal.toReal_ofReal (hf.1 _),ENNReal.toReal_ofReal ((hφ _ _).1 _)] at *
    simp [Fintype.sum_prod_type,Fintype.sum_sum_type,hz,hm,ite_mul,V,mul_sum,mul_assoc,k,Finset.sum_ite_irrel]
  have hJ (t) (ht : n ≤ t) : J t = ∫ x, V x.1 x.2 ∂P n := by
    have he := playTake ρ f hf a0 κ hκ st hs.1 n t ht
    change (P t).map _ = P n at he
    rw [← he,integral_map Measurable.of_discrete.aemeasurable Measurable.of_discrete.aestronglyMeasurable]
    apply integral_congr_ae; filter_upwards with x; exact hpost t ht x.1 x.2
  have hN : (∫ x, V x.1 x.2 ∂P n) = ∑ s, (ρ {s}).toReal * ∑ h : Fin n → Rec Θ M A,
      (∏ i, d s (h i)) * V s h := by
    rw [integral_fintype Integrable.of_finite,Fintype.sum_prod_type]; simp [measureReal_def,hhist n le_rfl,mul_sum,mul_assoc]
  refine ⟨st,hs,?_⟩
  have ht : Tendsto J atTop (𝓝 (∫ x, V x.1 x.2 ∂P n)) :=
    tendsto_const_nhds.congr' ((eventually_ge_atTop n).mono fun t h => (hJ t h).symm)
  rw [← hN]
  have he (T : ℕ) : avgPayoff ρ f a0 u κ st T = (T:ℝ)⁻¹ * ∑ i ∈ range T, J i := by
    rw [stagePayoff ρ f hf a0 u κ hκ st hs.1,one_div,← Fin.sum_univ_eq_sum_range J T]
  exact ht.cesaro.congr' (Eventually.of_forall fun t => (he t).symm)
