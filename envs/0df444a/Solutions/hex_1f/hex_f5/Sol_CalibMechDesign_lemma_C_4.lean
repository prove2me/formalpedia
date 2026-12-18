-- Prove2me | solution 1 for CalibMechDesign.lemma_C_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T21:45:56.269091+00:00
-- url     : https://prove2.me/submissions/414510c3-bd5a-45a6-9bfc-d2833bccd14d

import Theorems.hex_54.hex_20.Thm_CalibMechDesign_repeatedOccupationFactor
import Theorems.hex_f1.hex_01.Thm_CalibMechDesign_payoffOccupationIdentity
import Theorems.hex_11.hex_c7.Thm_CalibMechDesign_explorationContinuationValue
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

private theorem msgMarg {S Θ M A : Type*} [Fintype S] [Fintype Θ] [Fintype M] [Fintype A]
    [MeasurableSpace S] [DiscreteMeasurableSpace S] [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ]
    [MeasurableSpace M] [DiscreteMeasurableSpace M] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (ρ : Measure S) [IsProbabilityMeasure ρ] (f : Θ → ℝ) (hf : f ∈ stdSimplex ℝ Θ)
    (a0 : A) (φ : DynMech S M A) (hφ : φ.IsMarkov) (st : AgentStrategy Θ M A) (hs : IsRepStrategy st)
    (T : ℕ) (s : S) (θ : Θ) (a : A) :
    occupation ρ f a0 φ st T a θ s = ∑ m, occupationMsg ρ f a0 φ st T a θ m s := by
  classical
  have : DiscreteMeasurableSpace (M ⊕ Unit) := ⟨fun _ => measurableSet_sum_iff.mpr ⟨.of_discrete,.of_discrete⟩⟩
  let P := playLaw ρ f a0 φ st T
  have : IsProbabilityMeasure P := playProb _ _ hf _ _ hφ _ hs.1 T
  have hnone (t : Fin T) : P {x | x.1 = s ∧ x.2 t = (θ,Sum.inr (),a)} = 0 := by
    rw [show P = _ from rfl,recordMass ρ f hf a0 φ hφ st hs.1 T t s (θ,Sum.inr (),a)]
    apply sum_eq_zero; intro h _
    suffices stepLaw f a0 φ st t (s,h) {(θ,Sum.inr (),a)} = 0 by simp [this]
    unfold stepLaw
    simp only [hs.2,sub_self,ENNReal.ofReal_zero,ENNReal.ofReal_one,one_smul,zero_smul,add_zero,
      Measure.finsetSum_apply,Measure.smul_apply,smul_eq_mul,
      Measure.bind_apply MeasurableSet.of_discrete Measurable.of_discrete.aemeasurable,
      Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete]
    apply sum_eq_zero; intro θ' _
    suffices (∀ m : M, (fun b : A => (θ',Sum.inl m,b)) ⁻¹' {(θ,(Sum.inr () : M ⊕ Unit),a)} = ∅) by simp [this]
    intro m; ext x; simp
  have eq (t : Fin T) : (P {x | x.1 = s ∧ (x.2 t).1 = θ ∧ (x.2 t).2.2 = a}).toReal =
      ∑ m : M, (P {x | x.1 = s ∧ x.2 t = (θ,Sum.inl m,a)}).toReal := by
    let B (m : M ⊕ Unit) := {x : S × (Fin T → Rec Θ M A) | x.1 = s ∧ x.2 t = (θ,m,a)}
    have hu : {x : S × (Fin T → Rec Θ M A) | x.1 = s ∧ (x.2 t).1 = θ ∧ (x.2 t).2.2 = a} = ⋃ m, B m := by
      ext x; simp [B,Prod.ext_iff]
    have hd : Pairwise (fun i j => Disjoint (B i) (B j)) := by
      intro i j hij
      apply Set.disjoint_left.mpr
      rintro x ⟨_,hi⟩ ⟨_,hj⟩
      exact hij (congrArg (fun r : Rec Θ M A => r.2.1) (hi.symm.trans hj))
    rw [hu,measure_iUnion hd (fun _ => MeasurableSet.of_discrete),tsum_fintype,
      ENNReal.toReal_sum (fun i _ => measure_ne_top _ _),Fintype.sum_sum_type]
    simp [B,hnone]
  unfold occupation occupationMsg
  change _ * ∑ t, (P _).toReal = _
  simp_rw [eq,← mul_sum]
  rw [sum_comm]

private theorem repMarkov {Ω E M A : Type*} [Fintype Ω] [Fintype E] [Fintype M] [Fintype A]
    [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] [MeasurableSpace E] [DiscreteMeasurableSpace E]
    [MeasurableSpace M] [DiscreteMeasurableSpace M] [MeasurableSpace A] [DiscreteMeasurableSpace A]
    (φ : M → Ω × E → A → ℝ) (hφ : ∀ m s, φ m s ∈ stdSimplex ℝ A) : (repeatedAsDyn φ).IsMarkov := by
  intro t; constructor; intro x
  constructor
  change (∑ a, ENNReal.ofReal (φ x.2.2 x.1 a) • Measure.dirac a) Set.univ = 1
  simp [Measure.finsetSum_apply,← ENNReal.ofReal_sum_of_nonneg (fun a _ => (hφ x.2.2 x.1).1 a),(hφ x.2.2 x.1).2]


open Filter Topology

private theorem cellAvg {S L : Type*} [Fintype S] [DecidableEq L] (π : S → L)
    (w : S → ℝ) (hw : ∀ s, 0 ≤ w s) (g : S → ℝ) :
    (∑ s, w s * ∑ t ∈ univ.filter (fun t => π t = π s),
      (w t / ∑ j ∈ univ.filter (fun j => π j = π s), w j) * g t) = ∑ s, w s * g s := by
  classical
  let W (l : L) := ∑ j ∈ univ.filter (fun j => π j = l), w j
  change (∑ s, w s * ∑ t ∈ _, w t / W (π s) * g t) = _
  simp only [sum_filter,mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  apply sum_congr rfl; intro t _
  calc
    _ = ∑ s ∈ univ.filter (fun s => π s = π t), w s * (w t / W (π t) * g t) := by
      rw [sum_filter]; apply sum_congr rfl; intro s _
      by_cases h : π s = π t <;> simp [h,Ne.symm,eq_comm]
    _ = W (π t) * (w t / W (π t) * g t) := by rw [← sum_mul]
    _ = _ := by
      have he : w t ≤ W (π t) := single_le_sum (s := univ.filter (fun s => π s = π t))
        (fun i _ => hw i) (by simp)
      by_cases h : W (π t) = 0
      · have h0 : w t = 0 := le_antisymm (he.trans h.le) (hw t)
        simp [h,h0]
      · field_simp

private theorem cellPosterior {Ω E M A : Type*} [Fintype Ω] [Fintype E] [Fintype M] [Fintype A]
    [DecidableEq Ω] [DecidableEq E] [DecidableEq M] [DecidableEq A]
    (p : Ω → ℝ) (hp : p ∈ stdSimplex ℝ Ω) (w : Ω × E → ℝ) (hw : ∀ s, 0 ≤ w s)
    (φ : M → Ω × E → A → ℝ) :
    ∃ μ : Ω × E → Belief Ω,
    (∀ s s', (∀ m, φ m s = φ m s') → μ s = μ s') ∧
    (∀ s, 0 < w s → ∀ g : Ω → ℝ,
      (∑ ω, (μ s).val ω * g ω) =
      ∑ j ∈ cell φ s, (w j / ∑ k ∈ cell φ s, w k) * g j.1) ∧
    (∀ (G : Ω × E → ℝ), (∀ s s', (∀ m, φ m s = φ m s') → G s = G s') →
      ∀ ω, (∑ s, w s * ((μ s).val ω * G s)) = ∑ e, w (ω,e) * G (ω,e)) := by
  classical
  let L (s : Ω × E) := fun m => φ m s
  have hcell (s) : cell φ s = univ.filter (fun j => L j = L s) := by
    ext j; simp only [cell,mem_filter,mem_univ,true_and]; exact ⟨fun h => funext fun m => funext (h m),fun h m a => congrFun (congrFun h m) a⟩
  let W s := ∑ j ∈ cell φ s, w j
  have hW (s) : w s ≤ W s := single_le_sum (fun j _ => hw j) (by simp [cell])
  let q s ω := ∑ j ∈ cell φ s, if j.1 = ω then w j / W s else 0
  have hq (s) (h : 0 < W s) : q s ∈ stdSimplex ℝ Ω := by
    refine ⟨fun ω => sum_nonneg fun j _ => by split_ifs <;> first | exact div_nonneg (hw j) h.le | rfl,?_⟩
    simp only [q]; rw [sum_comm]; simp [← sum_div,show (∑ j ∈ cell φ s, w j) = W s from rfl,h.ne']
  let μ (s) : Belief Ω := if h : 0 < W s then ⟨q s,hq s h⟩ else ⟨p,hp⟩
  have hcond (s) (h : 0 < w s) (g : Ω → ℝ) :
      (∑ ω, (μ s).val ω * g ω) = ∑ j ∈ cell φ s, w j / W s * g j.1 := by
    simp only [μ,dif_pos (h.trans_le (hW s)),q,sum_mul]; rw [sum_comm]; simp [ite_mul]
  refine ⟨μ,?_,hcond,?_⟩
  · intro s j hj
    have he : L s = L j := funext hj
    have hc : cell φ s = cell φ j := by simp only [hcell,he]
    apply Subtype.ext; dsimp [μ]; simp only [W,q,hc]
  · intro G hG ω
    let g (s : Ω × E) := if s.1 = ω then G s else 0
    have eq (s : Ω × E) : w s * ((μ s).val ω * G s) =
        w s * ∑ j ∈ cell φ s, w j / W s * g j := by
      by_cases h : 0 < w s
      · have hc := hcond s h (fun o => if o = ω then G s else 0)
        simp only [mul_ite,mul_zero,sum_ite_eq',mem_univ,if_true] at hc
        rw [hc]; congr 1; apply sum_congr rfl; intro j hj
        have he := (mem_filter.mp (hcell s ▸ hj)).2
        simp [g,hG j s (fun m => congrFun he m),mul_ite]
      · simp [le_antisymm (le_of_not_gt h) (hw s)]
    simp_rw [eq]
    change (∑ s, w s * ∑ j ∈ cell φ s, w j / (∑ k ∈ cell φ s, w k) * g j) = _
    simp_rw [hcell]; rw [cellAvg L w hw g,Fintype.sum_prod_type]; simp [g,mul_ite,← sum_ite_irrel]
    rw [sum_comm]; simp

private theorem cellBenchmark {Ω Θ A E M : Type*} [Fintype Ω] [Fintype Θ] [Fintype A] [Fintype E] [Fintype M]
    [DecidableEq Ω] [DecidableEq E] [DecidableEq M] [DecidableEq A]
    (p : Ω → ℝ) (hp : p ∈ stdSimplex ℝ Ω) (f : Θ → ℝ) (hf : f ∈ stdSimplex ℝ Θ)
    (u : A → Θ → Ω → ℝ) (a0 : A) (η : E → ℝ) (m0 : M) (φ : M → Ω × E → A → ℝ)
    (hφ : IsRepeatedMech a0 η m0 φ) :
    ∃ act : (Ω × E) → Θ → M, (∀ s j, (∀ m, φ m s = φ m j) → act s = act j) ∧
      payoffCalibrated p η f u φ = ∑ s : Ω × E, (p s.1 * η s.2) * ∑ t, f t *
        ∑ a, φ (act s t) s a * u a t s.1 ∧
      ∀ (b : Ω × E → Θ → M → ℝ), (∀ s t, b s t ∈ stdSimplex ℝ M) →
      (∀ s j, (∀ m, φ m s = φ m j) → b s = b j) →
      (∑ s : Ω × E, ∑ t, ∑ a, (∑ m, p s.1 * η s.2 * f t * b s t m * φ m s a) * u a t s.1) ≤
        payoffCalibrated p η f u φ := by
  classical
  have : Nonempty M := ⟨m0⟩
  let w (s : Ω × E) := p s.1 * η s.2
  have hw : w ∈ stdSimplex ℝ (Ω × E) :=
    ⟨fun s => mul_nonneg (hp.1 _) (hφ.1.1 _),by simp [w,Fintype.sum_prod_type,← mul_sum,hφ.1.2,hp.2]⟩
  obtain ⟨μ,he,hcond,hdis⟩ := cellPosterior p hp w hw.1 φ
  let U s t m := ∑ a, φ m s a * payoffAt u (μ s).val a t
  let H s t := ⨆ m, U s t m
  have hlearn : payoffCalibrated p η f u φ = ∑ s, w s * ∑ t, f t * H s t := by
    unfold payoffCalibrated
    apply sum_congr rfl; intro s _
    by_cases h : 0 < w s
    · congr 1; apply sum_congr rfl; intro t _
      congr 1; apply iSup_congr; intro m
      change (∑ j ∈ cell φ s, w j / _ * _) = U s t m
      have huv (a : A) : payoffAt u (μ s).val a t = ∑ j ∈ cell φ s, (w j / ∑ k ∈ cell φ s, w k) * u a t j.1 := hcond s h (u a t)
      simp only [U,huv,mul_sum]
      conv_rhs => rw [sum_comm]
      apply sum_congr rfl; intro j hj
      have heq m : φ m j = φ m s := funext ((mem_filter.mp hj).2 m)
      simp [heq,w,mul_sum,mul_left_comm]
    · have h0 : w s = 0 := le_antisymm (le_of_not_gt h) (hw.1 s)
      change w s * _ = w s * _; simp [h0]
  have hmax (z : M → ℝ) : ∃ m, ∀ j, z j ≤ z m := by
    obtain ⟨m,_,hm⟩ := exists_max_image univ z univ_nonempty
    exact ⟨m,fun j => hm j (mem_univ _)⟩
  choose best hbest using hmax
  let act s t := best (U s t)
  have heq (s j : Ω × E) (h : ∀ m, φ m s = φ m j) : act s = act j := by
    funext t; simp only [act,U,h,he s j h]
  have hH (s t) : H s t = U s t (act s t) :=
    le_antisymm (ciSup_le (hbest (U s t))) (le_ciSup (Set.finite_range _).bddAbove _)
  have pair (b : Ω × E → Θ → M → ℝ)
      (hbe : ∀ s j, (∀ m, φ m s = φ m j) → b s = b j) :
      (∑ s, w s * ∑ t, f t * ∑ m, b s t m * U s t m) =
      ∑ s : Ω × E, ∑ t, ∑ a, (∑ m, p s.1 * η s.2 * f t * b s t m * φ m s a) * u a t s.1 := by
    let V s t := ∑ m, b s t m * U s t m
    let G (ω : Ω) (s : Ω × E) := ∑ t, f t * ∑ m, b s t m * ∑ a, φ m s a * u a t ω
    have hV (s) : (∑ t, f t * V s t) = ∑ ω, (μ s).val ω * G ω s := by
      simp only [G,V,U,payoffAt,mul_sum]
      conv_rhs => rw [sum_comm]
      apply sum_congr rfl; intro t _
      conv_rhs => rw [sum_comm]
      apply sum_congr rfl; intro m _
      conv_rhs => rw [sum_comm]
      apply sum_congr rfl; intro a _
      apply sum_congr rfl; intro ω _; ring
    have hGb (ω) (s j : Ω × E) (h : ∀ m, φ m s = φ m j) : G ω s = G ω j := by simp only [G,hbe s j h,h]
    change (∑ s, w s * ∑ t, f t * V s t) = _
    rw [Fintype.sum_prod_type (f := fun s : Ω × E => ∑ t, ∑ a, (∑ m, p s.1 * η s.2 * f t * b s t m * φ m s a) * u a t s.1)]
    simp_rw [hV,mul_sum]; rw [sum_comm]
    apply sum_congr rfl; intro ω _
    rw [show ∑ s, w s * ((μ s).val ω * G ω s) = _ from hdis _ (hGb ω) ω]
    apply sum_congr rfl; intro e _
    simp only [G,w,mul_sum,sum_mul]
    apply sum_congr rfl; intro t _
    rw [sum_comm]
    apply sum_congr rfl; intro a _
    apply sum_congr rfl; intro m _; ring
  refine ⟨act,heq,?_,?_⟩
  · let b (s : Ω × E) (t : Θ) (m : M) : ℝ := if m = act s t then 1 else 0
    have e := pair b (fun s j h => by funext t m; simp [b,heq s j h])
    rw [hlearn]; simp_rw [hH]
    simp [b,ite_mul,mul_ite,← mul_sum,mul_assoc,w] at e ⊢
    exact e
  · intro b hb hbe; rw [← pair b hbe,hlearn]
    apply sum_le_sum; intro s _; apply mul_le_mul_of_nonneg_left _ (hw.1 s)
    apply sum_le_sum; intro t _; apply mul_le_mul_of_nonneg_left _ (hf.1 t)
    calc
      _ ≤ ∑ m, b s t m * H s t := sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (le_ciSup (Set.finite_range _).bddAbove m) ((hb s t).1 _)
      _ = _ := by rw [← sum_mul,(hb s t).2,one_mul]

private theorem classify {S X : Type*} [Fintype S] [Nonempty S] [Fintype X] (d : S → X → ℝ)
    (hd : ∀ s, d s ∈ stdSimplex ℝ X) [DecidableEq (X → ℝ)] :
    ∃ est : (n : ℕ) → (Fin n → X) → S, ∀ s,
      Tendsto (fun n => ∑ h : Fin n → X,
        if d (est n h) = d s then 0 else ∏ i, d s (h i)) atTop (𝓝 0) := by
  classical
  let P (s : S) (n : ℕ) (h : Fin n → X) := ∏ i, d s (h i)
  have hP s n h : 0 ≤ P s n h := prod_nonneg fun i _ => (hd s).1 _
  have hex n (h : Fin n → X) : ∃ e, ∀ s, P s n h ≤ P e n h := by
    obtain ⟨e,_,he⟩ := exists_max_image univ (fun s => P s n h) univ_nonempty
    exact ⟨e,fun s => he s (mem_univ _)⟩
  choose est hest using hex
  refine ⟨est,fun s => ?_⟩
  let F (j : S) := ∑ x, Real.sqrt (d s x) * Real.sqrt (d j x)
  have hF j : 0 ≤ F j := sum_nonneg fun x _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hlt j (h : d j ≠ d s) : F j < 1 := by
    obtain ⟨x,hx⟩ := Function.ne_iff.mp h
    have hdiff : Real.sqrt (d s x) ≠ Real.sqrt (d j x) := by
      intro e; exact hx ((Real.sqrt_inj ((hd s).1 x) ((hd j).1 x)).mp e).symm
    have hpos : 0 < ∑ x, (Real.sqrt (d s x) - Real.sqrt (d j x)) ^ 2 :=
      sum_pos' (fun i _ => sq_nonneg _) ⟨x,mem_univ _,sq_pos_of_ne_zero (sub_ne_zero.mpr hdiff)⟩
    have he : (∑ x, (Real.sqrt (d s x) - Real.sqrt (d j x)) ^ 2) = 1 + 1 - 2 * F j := by
      calc
       _ = (∑ x, d s x) + (∑ x, d j x) - 2 * F j := by
        simp only [F,mul_sum,← sum_add_distrib,← sum_sub_distrib]
        apply sum_congr rfl; intro a _; nlinarith [Real.sq_sqrt ((hd s).1 a),Real.sq_sqrt ((hd j).1 a)]
       _ = _ := by rw [(hd s).2,(hd j).2]
    linarith
  have hprod j n : (∑ h : Fin n → X, Real.sqrt (P s n h) * Real.sqrt (P j n h)) = F j ^ n := by
    simp only [P,Real.sqrt_prod _ (fun i _ => (hd _).1 _),← prod_mul_distrib]
    simpa [F] using (prod_univ_sum (fun _ : Fin n => (univ : Finset X)) (fun (_ : Fin n) x => Real.sqrt (d s x) * Real.sqrt (d j x))).symm
  let Bad := univ.filter (fun j => d j ≠ d s)
  have hmajor (n) : (∑ h : Fin n → X, if d (est n h) = d s then 0 else P s n h) ≤
      ∑ j ∈ Bad, F j ^ n := by
    simp_rw [← hprod]; rw [sum_comm (s := Bad)]
    apply sum_le_sum; intro h _
    by_cases he : d (est n h) = d s
    · simp only [if_pos he]; exact sum_nonneg fun j _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    · rw [if_neg he]
      calc
        _ = Real.sqrt (P s n h) * Real.sqrt (P s n h) := (Real.mul_self_sqrt (hP ..)).symm
        _ ≤ Real.sqrt (P s n h) * Real.sqrt (P (est n h) n h) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hest n h s)) (Real.sqrt_nonneg _)
        _ ≤ _ := single_le_sum (f := fun j => Real.sqrt (P s n h) * Real.sqrt (P j n h)) (fun j _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (show est n h ∈ Bad by simpa [Bad] using he)
  apply squeeze_zero (fun n => sum_nonneg fun h _ => by split_ifs <;> first | rfl | exact hP ..) hmajor
  simpa using (tendsto_finsetSum Bad fun j hj => tendsto_pow_atTop_nhds_zero_of_lt_one (hF j) (hlt j (mem_filter.mp hj).2))

private theorem exploreValue {S X : Type*} [Fintype S] [Nonempty S] [Fintype X] (d : S → X → ℝ)
    (hd : ∀ s, d s ∈ stdSimplex ℝ X) (v : S → S → ℝ)
    (hv : ∀ s j, d j = d s → v s j = v s s) :
    ∃ est : (n : ℕ) → (Fin n → X) → S, ∀ s,
      Tendsto (fun n => ∑ h : Fin n → X, (∏ i, d s (h i)) * v s (est n h)) atTop (𝓝 (v s s)) := by
  classical
  obtain ⟨est,he⟩ := classify d hd
  refine ⟨est,fun s => ?_⟩
  let P (n : ℕ) (h : Fin n → X) := ∏ i, d s (h i)
  have hp n h : 0 ≤ P n h := prod_nonneg fun i _ => (hd s).1 _
  have hsum n : ∑ h : Fin n → X, P n h = 1 := by
    simpa [P,(hd s).2] using (prod_univ_sum (fun _ : Fin n => (univ : Finset X)) (fun _ => d s)).symm
  obtain ⟨C,hC⟩ := (Set.finite_range (fun j => |v s j - v s s|)).bddAbove
  have herr (n) : |(∑ h, P n h * v s (est n h)) - v s s| ≤
      (∑ h, if d (est n h) = d s then 0 else P n h) * C := by
    have heq : (∑ h, P n h * v s (est n h)) - v s s = ∑ h, P n h * (v s (est n h) - v s s) := by
      simp only [mul_sub,sum_sub_distrib,← sum_mul,hsum,one_mul]
    rw [heq,sum_mul]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun h _ => ?_)
    by_cases ha : d (est n h) = d s
    · simp [ha,hv s _ ha]
    · rw [if_neg ha,abs_mul,abs_of_nonneg (hp n h)]
      exact mul_le_mul_of_nonneg_left (hC (Set.mem_range_self _)) (hp n h)
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun n => norm_nonneg _) herr
  simpa using (he s).mul_const C

open Filter Topology

theorem solution {Ω Θ A E M : Type*} [Fintype Ω] [Fintype Θ] [Fintype A] [Fintype E] [Fintype M]
    [DecidableEq Ω] [DecidableEq A] [DecidableEq E] [DecidableEq M]
    [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] [MeasurableSpace Θ] [DiscreteMeasurableSpace Θ]
    [MeasurableSpace A] [DiscreteMeasurableSpace A] [MeasurableSpace E] [DiscreteMeasurableSpace E]
    [MeasurableSpace M] [DiscreteMeasurableSpace M]
    (μ0 : Ω → ℝ) (hμ0 : μ0 ∈ stdSimplex ℝ Ω) (f : Θ → ℝ) (hf : f ∈ stdSimplex ℝ Θ)
    (u : A → Θ → Ω → ℝ) (a0 : A) (η : E → ℝ) (mnull : M) (φ : M → Ω × E → A → ℝ)
    (hφ : IsRepeatedMech a0 η mnull φ) (st : AgentStrategy Θ M A)
    (hbr : IsBestResponseAmong (priorTilde μ0 η) f a0 (fun a θ s => u a θ s.1) (repeatedAsDyn φ)
      IsRepStrategy st) :
    liminf (fun T => avgPayoff (priorTilde μ0 η) f a0 (fun a θ s => u a θ s.1) (repeatedAsDyn φ)
      st T) atTop = payoffCalibrated μ0 η f u φ := by
  classical
  have : DiscreteMeasurableSpace (M ⊕ Unit) := ⟨fun _ => measurableSet_sum_iff.mpr ⟨.of_discrete,.of_discrete⟩⟩
  let w (s : Ω × E) := μ0 s.1 * η s.2
  let ρ := priorTilde μ0 η
  have hmass (s : Ω × E) : (ρ {s}).toReal = w s := by
    simp [w,ρ,priorTilde,Measure.finsetSum_apply,Measure.dirac_apply' _ MeasurableSet.of_discrete,Set.indicator_apply,mul_ite,ENNReal.toReal_ofReal (mul_nonneg (hμ0.1 _) (hφ.1.1 _))]
  have : IsProbabilityMeasure ρ := by
    constructor
    simp only [ρ,priorTilde,Measure.finsetSum_apply,Measure.smul_apply,measure_univ,smul_eq_mul,mul_one,Fintype.sum_prod_type]
    simp_rw [ENNReal.ofReal_mul (hμ0.1 _),← mul_sum,← ENNReal.ofReal_sum_of_nonneg (fun j _ => hφ.1.1 j),hφ.1.2,ENNReal.ofReal_one,mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => hμ0.1 j),hμ0.2,ENNReal.ofReal_one]
  have : Nonempty M := ⟨mnull⟩
  have : Nonempty Ω := by by_contra! h; letI : IsEmpty Ω := h; simpa using hμ0.2
  have : Nonempty E := by by_contra! h; letI : IsEmpty E := h; simpa using hφ.1.2
  obtain ⟨act,hact,heq,hub⟩ := cellBenchmark μ0 hμ0 f hf u a0 η mnull φ hφ
  let U (a : A) (t : Θ) (s : Ω × E) := u a t s.1
  let κ := repeatedAsDyn φ
  have hmark := repMarkov φ hφ.2.1
  apply le_antisymm
  · apply liminf_le_of_frequently_le
    · apply Eventually.frequently
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with T hT
      obtain ⟨b,hb,hbe,_,ho⟩ := repeatedOccupationFactor ρ f hf a0 φ hφ.2.1 st hbr.1 T hT
      have he := payoffOccupationIdentity ρ f hf a0 U κ hmark st hbr.1.1 T
      simp_rw [msgMarg ρ f hf a0 κ hmark st hbr.1 T] at he
      simp only [κ,ho,hmass,U,w] at he
      exact he.trans_le (hub b hb hbe)
    · obtain ⟨L,hL⟩ := (Set.finite_range (fun y : A × Θ × Ω => u y.1 y.2.1 y.2.2)).bddBelow
      refine ⟨L,?_⟩
      change ∀ᶠ T : ℕ in atTop, L ≤ avgPayoff ρ f a0 U κ st T
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with T hT
      have hprob := playProb ρ f hf a0 κ hmark st hbr.1.1 T
      unfold avgPayoff
      have lower (x : (Ω × E) × (Fin T → Rec Θ M A)) :
          L ≤ 1 / (T : ℝ) * ∑ t, u (x.2 t).2.2 (x.2 t).1 x.1.1 := by
        calc
          L = 1 / (T : ℝ) * ∑ _t : Fin T, L := by simp [Nat.ne_of_gt hT]
          _ ≤ _ := mul_le_mul_of_nonneg_left (sum_le_sum fun t _ => hL ⟨((x.2 t).2.2,(x.2 t).1,x.1.1),rfl⟩) (by positivity)
      simpa using integral_mono (μ := playLaw ρ f a0 κ st T) (integrable_const L) Integrable.of_finite lower
  · obtain ⟨d,hd,hde,hcommit⟩ := explorationContinuationValue ρ f hf a0 φ hφ.2.1 U
    let V (s j : Ω × E) := ∑ t, f t * ∑ a, φ (act j t) s a * U a t s
    obtain ⟨est,hest⟩ := exploreValue d hd V (fun s j h => by simp only [V,hact j s ((hde j s).mp h)])
    let L (n : ℕ) := ∑ s, w s * ∑ h : Fin n → Rec Θ M A, (∏ i, d s (h i)) * V s (est n h)
    have hL : Tendsto L atTop (𝓝 (∑ s, w s * V s s)) := tendsto_finsetSum _ fun s _ => (hest s).const_mul (w s)
    rw [heq]
    apply le_of_tendsto hL
    apply Eventually.of_forall
    intro n
    obtain ⟨st',hs',hval⟩ := hcommit n (fun h => act (est n h))
    have hb := hbr.2 st' hs'
    rw [show limsup (fun T => avgPayoff ρ f a0 U κ st' T) atTop = L n from by simpa only [hmass] using hval.limsup_eq] at hb
    exact hb
