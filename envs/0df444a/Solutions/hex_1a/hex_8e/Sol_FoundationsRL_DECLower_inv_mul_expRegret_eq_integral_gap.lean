-- Prove2me | solution 1 for FoundationsRL.DECLower.inv_mul_expRegret_eq_integral_gap
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T22:02:20.257268+00:00
-- url     : https://prove2.me/submissions/88676ed5-f1ee-4d0e-9c5a-55361762aa1d

import Mathlib
import Definitions.hex_df.hex_e4.Def_FoundationsRL_DECLower_IsModel
import Definitions.hex_b5.hex_fd.Def_FoundationsRL_DECLower_constrainedDEC
import Definitions.hex_a4.hex_53.Def_FoundationsRL_DECLower_expRegret
import Definitions.hex_9b.hex_cd.Def_FoundationsRL_DECLower_avgActionDist

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace FoundationsRL.DECLower.LB

section Gen
variable {X : Type*} [MeasurableSpace X]

/-- restriction of a history of length `T` to its first `t` rounds -/
def res {T : ℕ} (t : ℕ) (ht : t ≤ T) (h : Fin T → X) : Fin t → X :=
  fun i => h (Fin.castLE ht i)

lemma measurable_res {T : ℕ} (t : ℕ) (ht : t ≤ T) : Measurable (res (X := X) t ht) :=
  measurable_pi_lambda _ (fun _ => measurable_pi_apply _)

/-- sequential law driven by kernels `κ t` from histories of length `t` to the next element -/
noncomputable def seqMeasure (κ : (t : ℕ) → Kernel (Fin t → X) X) : (t : ℕ) → Measure (Fin t → X)
  | 0 => Measure.dirac (isEmptyElim : Fin 0 → X)
  | t + 1 => ((seqMeasure κ t) ⊗ₘ (κ t)).map (fun x => Fin.snoc (α := fun _ => X) x.1 x.2)

end Gen

section Alg
variable {D O : Type*} [MeasurableSpace D] [MeasurableSpace O]

/-- one round of interaction: decision from the algorithm, then outcome from the kernel -/
noncomputable def algKernel (alg : Algorithm D O) (K : Kernel D (ℝ × O)) (t : ℕ) :
    Kernel (Fin t → D × ℝ × O) (D × ℝ × O) :=
  (alg.p t) ⊗ₖ (Kernel.prodMkLeft (Fin t → D × ℝ × O) K)

/-- expected value of `g` under the round-`t` policy at history `H` -/
noncomputable def polGap (alg : Algorithm D O) (g : D → ℝ) (t : ℕ) (H : Fin t → D × ℝ × O) : ℝ :=
  ∫ d, g d ∂(alg.p t H)

/-- cumulative expected `g` over the rounds of `H` -/
noncomputable def cumGap (alg : Algorithm D O) (g : D → ℝ) (t : ℕ) (H : Fin t → D × ℝ × O) : ℝ :=
  ∑ s : Fin t, polGap alg g s (res s s.isLt.le H)

/-- weight of the original policy in the stopped algorithm at round `t` -/
noncomputable def stopWeight (alg : Algorithm D O) (g : D → ℝ) (L : ℝ) (t : ℕ)
    (H : Fin t → D × ℝ × O) : ℝ :=
  if cumGap alg g t H + polGap alg g t H ≤ L then 1
  else max 0 ((L - cumGap alg g t H) / polGap alg g t H)

end Alg


section Stop
variable {D O : Type*} [MeasurableSpace D] [MeasurableSpace O]

lemma measurable_polGap (alg : Algorithm D O) {g : D → ℝ} (hg : Measurable g) (t : ℕ) :
    Measurable (polGap alg g t) :=
  (hg.stronglyMeasurable.integral_kernel (κ := alg.p t)).measurable

lemma measurable_cumGap (alg : Algorithm D O) {g : D → ℝ} (hg : Measurable g) (t : ℕ) :
    Measurable (cumGap alg g t) := by
  unfold cumGap
  exact Finset.measurable_sum _ (fun s _ => (measurable_polGap alg hg s).comp (measurable_res _ _))

lemma measurable_stopWeight (alg : Algorithm D O) {g : D → ℝ} (hg : Measurable g) (L : ℝ)
    (t : ℕ) : Measurable (stopWeight alg g L t) := by
  unfold stopWeight
  refine Measurable.ite ?_ measurable_const ?_
  · exact measurableSet_le ((measurable_cumGap alg hg t).add (measurable_polGap alg hg t))
      measurable_const
  · exact measurable_const.max ((measurable_const.sub (measurable_cumGap alg hg t)).div
      (measurable_polGap alg hg t))

/-- the round-`t` kernel of the stopped algorithm: mixture of the original policy (weight
`stopWeight`) and the point mass at `π0` -/
noncomputable def stopKernel (alg : Algorithm D O) (g : D → ℝ) (hg : Measurable g) (L : ℝ)
    (π0 : D) (t : ℕ) : Kernel (Fin t → D × ℝ × O) D where
  toFun H := ENNReal.ofReal (stopWeight alg g L t H) • alg.p t H +
    ENNReal.ofReal (1 - stopWeight alg g L t H) • Measure.dirac π0
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ (fun s hs => ?_)
    simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul]
    exact ((ENNReal.measurable_ofReal.comp (measurable_stopWeight alg hg L t)).mul
      ((alg.p t).measurable_coe hs)).add
      ((ENNReal.measurable_ofReal.comp (measurable_const.sub
        (measurable_stopWeight alg hg L t))).mul measurable_const)

lemma stopWeight_mem (alg : Algorithm D O) {g : D → ℝ} (hg0 : ∀ d, 0 ≤ g d) (L : ℝ) (t : ℕ)
    (H : Fin t → D × ℝ × O) : 0 ≤ stopWeight alg g L t H ∧ stopWeight alg g L t H ≤ 1 := by
  have hG : 0 ≤ polGap alg g t H := integral_nonneg (fun d => hg0 d)
  unfold stopWeight
  split_ifs with h
  · exact ⟨zero_le_one, le_rfl⟩
  · refine ⟨le_max_left _ _, max_le zero_le_one ?_⟩
    push Not at h
    rcases hG.eq_or_lt with h0 | h0
    · rw [← h0, div_zero]; exact zero_le_one
    · rw [div_le_one h0]; linarith

/-- the stopped algorithm -/
noncomputable def stopAlg (alg : Algorithm D O) (g : D → ℝ) (hg : Measurable g)
    (hg0 : ∀ d, 0 ≤ g d) (L : ℝ) (π0 : D) : Algorithm D O where
  p t := stopKernel alg g hg L π0 t
  markov t := ⟨fun H => by
    constructor
    have h1 := stopWeight_mem alg hg0 L t H
    have := alg.markov t
    have : IsProbabilityMeasure (alg.p t H) := inferInstance
    change (ENNReal.ofReal (stopWeight alg g L t H) • alg.p t H +
      ENNReal.ofReal (1 - stopWeight alg g L t H) • Measure.dirac π0) Set.univ = 1
    simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add h1.1 (by linarith)]
    simp⟩

lemma stopAlg_p_apply (alg : Algorithm D O) (g : D → ℝ) (hg : Measurable g)
    (hg0 : ∀ d, 0 ≤ g d) (L : ℝ) (π0 : D) (t : ℕ) (H : Fin t → D × ℝ × O) :
    (stopAlg alg g hg hg0 L π0).p t H = ENNReal.ofReal (stopWeight alg g L t H) • alg.p t H +
      ENNReal.ofReal (1 - stopWeight alg g L t H) • Measure.dirac π0 := rfl

end Stop

end FoundationsRL.DECLower.LB


open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace FoundationsRL.DECLower.LB

section Gen
variable {X : Type*} [MeasurableSpace X]

lemma Hist.measurable_snoc (t : ℕ) :
    Measurable (fun x : (Fin t → X) × X => Fin.snoc (α := fun _ => X) x.1 x.2) := by
  refine measurable_pi_lambda _ (fun i => ?_)
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Fin.snoc_last]; exact measurable_snd
  · simp only [Fin.snoc_castSucc]; exact (measurable_pi_apply j).comp measurable_fst

lemma isFiniteMeasure_seqMeasure (κ : (t : ℕ) → Kernel (Fin t → X) X)
    [∀ t, IsFiniteKernel (κ t)] (t : ℕ) : IsFiniteMeasure (seqMeasure κ t) := by
  induction t with
  | zero => simp only [seqMeasure]; infer_instance
  | succ t ih => simp only [seqMeasure]; infer_instance

lemma isProbabilityMeasure_seqMeasure (κ : (t : ℕ) → Kernel (Fin t → X) X)
    [∀ t, IsMarkovKernel (κ t)] (t : ℕ) : IsProbabilityMeasure (seqMeasure κ t) := by
  induction t with
  | zero => simp only [seqMeasure]; infer_instance
  | succ t ih =>
    simp only [seqMeasure]
    exact Measure.isProbabilityMeasure_map (Hist.measurable_snoc t).aemeasurable

lemma lintegral_seqMeasure_succ (κ : (t : ℕ) → Kernel (Fin t → X) X)
    [∀ t, IsFiniteKernel (κ t)] (t : ℕ) {f : (Fin (t + 1) → X) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ h, f h ∂(seqMeasure κ (t + 1)) =
      ∫⁻ H, ∫⁻ x, f (Fin.snoc (α := fun _ => X) H x) ∂(κ t H) ∂(seqMeasure κ t) := by
  have := isFiniteMeasure_seqMeasure κ t
  rw [seqMeasure, lintegral_map hf (Hist.measurable_snoc t)]
  exact Measure.lintegral_compProd (f := fun a => f (Fin.snoc (α := fun _ => X) a.1 a.2))
    (hf.comp (Hist.measurable_snoc t))

omit [MeasurableSpace X] in
lemma Hist.res_snoc {t T : ℕ} (ht : t ≤ T) (H : Fin T → X) (x : X) :
    res t (ht.trans (Nat.le_succ T)) (Fin.snoc (α := fun _ => X) H x) = res t ht H := by
  funext i
  simp only [res]
  have : (Fin.castLE (ht.trans (Nat.le_succ T)) i : Fin (T + 1)) = Fin.castSucc (Fin.castLE ht i) :=
    Fin.ext rfl
  rw [this, Fin.snoc_castSucc]

omit [MeasurableSpace X] in
lemma Hist.res_self {T : ℕ} (h : Fin T → X) : res T le_rfl h = h := by
  funext i; simp [res]

lemma seqMeasure_map_res (κ : (t : ℕ) → Kernel (Fin t → X) X)
    [∀ t, IsMarkovKernel (κ t)] {t T : ℕ} (ht : t ≤ T) :
    (seqMeasure κ T).map (res t ht) = seqMeasure κ t := by
  induction T, ht using Nat.le_induction with
  | base =>
    have : res (X := X) t le_rfl = id := funext Hist.res_self
    rw [this, Measure.map_id]
  | succ T hT ih =>
    have := isProbabilityMeasure_seqMeasure κ T
    rw [seqMeasure, Measure.map_map (measurable_res _ _) (Hist.measurable_snoc T)]
    have hc : (res t (hT.trans (Nat.le_succ T))) ∘
        (fun x : (Fin T → X) × X => Fin.snoc (α := fun _ => X) x.1 x.2) =
        (res t hT) ∘ Prod.fst := by
      funext x; exact Hist.res_snoc hT x.1 x.2
    rw [hc, ← Measure.map_map (measurable_res _ _) measurable_fst, ← Measure.fst,
      Measure.fst_compProd, ih]

lemma lintegral_seqMeasure_res (κ : (t : ℕ) → Kernel (Fin t → X) X)
    [∀ t, IsMarkovKernel (κ t)] {t T : ℕ} (ht : t ≤ T) {f : (Fin t → X) → ℝ≥0∞}
    (hf : Measurable f) :
    ∫⁻ h, f (res t ht h) ∂(seqMeasure κ T) = ∫⁻ H, f H ∂(seqMeasure κ t) := by
  rw [← lintegral_map hf (measurable_res t ht), seqMeasure_map_res κ ht]

end Gen

section Alg
variable {D O : Type*} [MeasurableSpace D] [MeasurableSpace O]

lemma histLaw_eq_seqMeasure (alg : Algorithm D O) (K : Kernel D (ℝ × O)) (t : ℕ) :
    histLaw alg K t = seqMeasure (algKernel alg K) t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [histLaw, seqMeasure, ih]; rfl

instance isMarkovKernel_algKernel (alg : Algorithm D O) (K : Kernel D (ℝ × O))
    [IsMarkovKernel K] (t : ℕ) : IsMarkovKernel (algKernel alg K t) := by
  have := alg.markov t
  unfold algKernel; infer_instance

instance isFiniteKernel_algKernel (alg : Algorithm D O) (K : Kernel D (ℝ × O))
    [IsFiniteKernel K] (t : ℕ) : IsFiniteKernel (algKernel alg K t) := by
  have := alg.markov t
  unfold algKernel; infer_instance

instance isProbabilityMeasure_histLaw (alg : Algorithm D O) (K : Kernel D (ℝ × O))
    [IsMarkovKernel K] (t : ℕ) : IsProbabilityMeasure (histLaw alg K t) := by
  rw [histLaw_eq_seqMeasure]; exact isProbabilityMeasure_seqMeasure _ t

/-- lintegral against one round of interaction -/
lemma lintegral_algKernel (alg : Algorithm D O) (K : Kernel D (ℝ × O)) [IsSFiniteKernel K]
    (t : ℕ) (H : Fin t → D × ℝ × O) {f : D × ℝ × O → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂(algKernel alg K t H) = ∫⁻ d, ∫⁻ z, f (d, z) ∂(K d) ∂(alg.p t H) := by
  have := alg.markov t
  unfold algKernel
  rw [Kernel.lintegral_compProd _ _ _ hf]
  simp only [Kernel.prodMkLeft_apply]

lemma Hist.lintegral_histLaw_res (alg : Algorithm D O) (K : Kernel D (ℝ × O)) [IsMarkovKernel K]
    {t T : ℕ} (ht : t ≤ T) {f : (Fin t → D × ℝ × O) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ h, f (res t ht h) ∂(histLaw alg K T) = ∫⁻ H, f H ∂(histLaw alg K t) := by
  rw [histLaw_eq_seqMeasure, histLaw_eq_seqMeasure]
  exact lintegral_seqMeasure_res _ ht hf

/-- the decision marginal of the full history law at round `t` -/
lemma histLaw_bind_policyAt (alg : Algorithm D O) (K : Kernel D (ℝ × O)) [IsMarkovKernel K]
    (T : ℕ) (t : Fin T) :
    (histLaw alg K T).bind (alg.policyAt T t) = (histLaw alg K t).bind (alg.p t) := by
  ext s hs
  rw [Measure.bind_apply hs (alg.policyAt T t).measurable.aemeasurable,
    Measure.bind_apply hs (alg.p t).measurable.aemeasurable]
  exact Hist.lintegral_histLaw_res alg K t.isLt.le ((alg.p t).measurable_coe hs)

lemma Hist.isProbabilityMeasure_bind (alg : Algorithm D O) (K : Kernel D (ℝ × O))
    [IsMarkovKernel K] (t : ℕ) : IsProbabilityMeasure ((histLaw alg K t).bind (alg.p t)) := by
  have := alg.markov t
  constructor
  rw [Measure.bind_apply MeasurableSet.univ (alg.p t).measurable.aemeasurable]
  simp

lemma isProbabilityMeasure_avgActionDist (alg : Algorithm D O) (K : Kernel D (ℝ × O))
    [IsMarkovKernel K] {T : ℕ} (hT : 1 ≤ T) : IsProbabilityMeasure (avgActionDist alg K T) := by
  constructor
  unfold avgActionDist
  rw [Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply]
  simp_rw [histLaw_bind_policyAt]
  have : ∀ t : Fin T, ((histLaw alg K t).bind (alg.p t)) Set.univ = 1 := fun t =>
    (Hist.isProbabilityMeasure_bind alg K t).measure_univ
  simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
    smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast (show T ≠ 0 by omega)) (ENNReal.natCast_ne_top T)

/-- integrals against the average action distribution -/
lemma lintegral_avgActionDist (alg : Algorithm D O) (K : Kernel D (ℝ × O)) [IsMarkovKernel K]
    (T : ℕ) {φ : D → ℝ≥0∞} (hφ : Measurable φ) :
    (T : ℝ≥0∞) * ∫⁻ d, φ d ∂(avgActionDist alg K T) =
      ∑ t : Fin T, ∫⁻ H, ∫⁻ d, φ d ∂(alg.p t H) ∂(histLaw alg K t) := by
  unfold avgActionDist
  rw [lintegral_smul_measure, lintegral_finsetSum_measure]
  simp_rw [histLaw_bind_policyAt]
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp
  rw [smul_eq_mul, ← mul_assoc, ENNReal.mul_inv_cancel (by exact_mod_cast hT.ne')
    (ENNReal.natCast_ne_top T), one_mul]
  refine Finset.sum_congr rfl (fun t _ => ?_)
  exact Measure.lintegral_bind (alg.p t).measurable.aemeasurable hφ.aemeasurable

/-- the average action distribution is dominated by the sum of the round marginals -/
lemma avgActionDist_le (alg : Algorithm D O) (K : Kernel D (ℝ × O)) [IsMarkovKernel K]
    (T : ℕ) : avgActionDist alg K T ≤ ∑ t : Fin T, (histLaw alg K t).bind (alg.p t) := by
  unfold avgActionDist
  simp_rw [histLaw_bind_policyAt]
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp
  intro s
  rw [Measure.smul_apply, smul_eq_mul]
  refine mul_le_of_le_one_left bot_le ?_
  exact ENNReal.inv_le_one.2 (by exact_mod_cast hT)

/-- sums of per-round functionals along a full history -/
lemma lintegral_histLaw_sum_res (alg : Algorithm D O) (K : Kernel D (ℝ × O)) [IsMarkovKernel K]
    (T : ℕ) (φ : (t : ℕ) → (Fin t → D × ℝ × O) → ℝ≥0∞) (hφ : ∀ t, Measurable (φ t)) :
    ∫⁻ h, ∑ t : Fin T, φ t (res t t.isLt.le h) ∂(histLaw alg K T) =
      ∑ t : Fin T, ∫⁻ H, φ t H ∂(histLaw alg K t) := by
  rw [lintegral_finsetSum (μ := histLaw alg K T) Finset.univ
    (f := fun (t : Fin T) h => φ t (res t t.isLt.le h)) (fun t _ => (hφ t).comp (measurable_res _ _))]
  exact Finset.sum_congr rfl (fun t _ => Hist.lintegral_histLaw_res alg K t.isLt.le (hφ t))

lemma measurable_meanReward (K : Kernel D (ℝ × O)) : Measurable (meanReward K) :=
  (measurable_fst.stronglyMeasurable.integral_kernel (κ := K)).measurable

lemma Hist.ae_mem (K : Kernel D (ℝ × O)) (hK : IsModel K) (d : D) :
    ∀ᵐ z ∂(K d), z.1 ∈ Set.Icc (0 : ℝ) 1 := by
  have := hK.1
  have hS : MeasurableSet (Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set O)) :=
    measurableSet_Icc.prod MeasurableSet.univ
  have h0 : (K d) (Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set O))ᶜ = 0 :=
    (prob_compl_eq_zero_iff hS).2 (hK.2 d)
  filter_upwards [mem_ae_iff.2 h0] with z hz
  exact hz.1

lemma Hist.integrable_fst (K : Kernel D (ℝ × O)) (hK : IsModel K) (d : D) :
    Integrable (fun z : ℝ × O => z.1) (K d) := by
  have := hK.1
  refine Integrable.mono' (integrable_const (1 : ℝ)) measurable_fst.aestronglyMeasurable ?_
  filter_upwards [Hist.ae_mem K hK d] with z hz
  rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hz.1, hz.2]

lemma meanReward_mem (K : Kernel D (ℝ × O)) (hK : IsModel K) (d : D) :
    0 ≤ meanReward K d ∧ meanReward K d ≤ 1 := by
  have := hK.1
  unfold meanReward
  constructor
  · exact integral_nonneg_of_ae (by filter_upwards [Hist.ae_mem K hK d] with z hz; exact hz.1)
  · calc ∫ z, z.1 ∂(K d) ≤ ∫ _z, (1 : ℝ) ∂(K d) :=
          integral_mono_ae (Hist.integrable_fst K hK d) (integrable_const 1)
            (by filter_upwards [Hist.ae_mem K hK d] with z hz; exact hz.2)
      _ = 1 := by simp

lemma Hist.bddAbove_meanReward (K : Kernel D (ℝ × O)) (hK : IsModel K) :
    BddAbove (Set.range (meanReward K)) :=
  ⟨1, by rintro _ ⟨d, rfl⟩; exact (meanReward_mem K hK d).2⟩

lemma optValue_mem [Nonempty D] (K : Kernel D (ℝ × O)) (hK : IsModel K) :
    0 ≤ optValue K ∧ optValue K ≤ 1 := by
  unfold optValue
  obtain ⟨d⟩ := ‹Nonempty D›
  exact ⟨le_ciSup_of_le (Hist.bddAbove_meanReward K hK) d (meanReward_mem K hK d).1,
    ciSup_le (fun d => (meanReward_mem K hK d).2)⟩

lemma meanReward_le_optValue (K : Kernel D (ℝ × O)) (hK : IsModel K) (d : D) :
    meanReward K d ≤ optValue K :=
  le_ciSup (Hist.bddAbove_meanReward K hK) d

lemma exists_meanReward_gt [Nonempty D] (K : Kernel D (ℝ × O)) (hK : IsModel K) {η : ℝ}
    (hη : 0 < η) : ∃ d, optValue K - η < meanReward K d :=
  exists_lt_of_lt_ciSup (by unfold optValue; linarith)

lemma isModel_of_mem_kernelHull (Ms : Set (Kernel D (ℝ × O))) (hMs : ∀ M ∈ Ms, IsModel M)
    {K : Kernel D (ℝ × O)} (hK : K ∈ kernelHull Ms) : IsModel K := by
  obtain ⟨n, w, Mi, hw0, hw1, hMi, hKd⟩ := hK
  have key : ∀ d (s : Set (ℝ × O)), (∀ i, Mi i d s = 1) → K d s = 1 := by
    intro d s hs
    rw [hKd d, Measure.coe_finsetSum, Finset.sum_apply]
    simp only [Measure.smul_apply, smul_eq_mul, hs, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hw0 i), hw1, ENNReal.ofReal_one]
  refine ⟨⟨fun d => ⟨key d _ (fun i => ?_)⟩⟩, fun d => key d _ (fun i => (hMs _ (hMi i)).2 d)⟩
  have := (hMs _ (hMi i)).1
  exact measure_univ

lemma Hist.gap_mem (K : Kernel D (ℝ × O)) (hK : IsModel K) (d : D) :
    0 ≤ gap K d ∧ gap K d ≤ 1 := by
  have : Nonempty D := ⟨d⟩
  unfold gap
  constructor
  · linarith [meanReward_le_optValue K hK d]
  · linarith [(optValue_mem K hK).2, (meanReward_mem K hK d).1]

lemma Hist.measurable_gap (K : Kernel D (ℝ × O)) : Measurable (gap K) :=
  measurable_const.sub (measurable_meanReward K)

/-- (6.37) in lintegral form -/
lemma expRegret_eq (alg : Algorithm D O) (K : Kernel D (ℝ × O)) (hK : IsModel K) (T : ℕ) :
    expRegret alg K T = (∑ t : Fin T, ∫⁻ H, ∫⁻ d, ENNReal.ofReal (gap K d) ∂(alg.p t H)
      ∂(histLaw alg K t)).toReal := by
  have := hK.1
  have hg := Hist.measurable_gap K
  have hint : ∀ (μ : Measure D) [IsProbabilityMeasure μ], ENNReal.ofReal (∫ d, gap K d ∂μ) =
      ∫⁻ d, ENNReal.ofReal (gap K d) ∂μ := by
    intro μ _
    refine ofReal_integral_eq_lintegral_ofReal ?_ (Filter.Eventually.of_forall
      (fun d => (Hist.gap_mem K hK d).1))
    refine Integrable.mono' (integrable_const (1 : ℝ)) hg.aestronglyMeasurable
      (Filter.Eventually.of_forall (fun d => ?_))
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [Hist.gap_mem K hK d]
  unfold expRegret
  have hmeas : ∀ t : Fin T, Measurable (fun h => ∫ d, gap K d ∂(alg.policyAt T t h)) :=
    fun t => (hg.stronglyMeasurable.integral_kernel (κ := alg.policyAt T t)).measurable
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall (fun h =>
      Finset.sum_nonneg (fun t _ => integral_nonneg (fun d => (Hist.gap_mem K hK d).1))))
    (Finset.measurable_sum _ (fun t _ => hmeas t)).aestronglyMeasurable]
  congr 1
  have hpol : ∀ t : Fin T, IsMarkovKernel (alg.policyAt T t) := fun t => by
    have := alg.markov t; unfold Algorithm.policyAt; infer_instance
  simp_rw [ENNReal.ofReal_sum_of_nonneg (fun t _ =>
    integral_nonneg (fun d => (Hist.gap_mem K hK d).1))]
  have : ∀ h, ∀ t : Fin T, ENNReal.ofReal (∫ d, gap K d ∂(alg.policyAt T t h)) =
      ∫⁻ d, ENNReal.ofReal (gap K d) ∂(alg.p t (res t t.isLt.le h)) := by
    intro h t
    have := hpol t
    rw [hint]; rfl
  simp_rw [this]
  exact lintegral_histLaw_sum_res alg K T
    (fun t H => ∫⁻ d, ENNReal.ofReal (gap K d) ∂(alg.p t H))
    (fun t => (ENNReal.measurable_ofReal.comp hg).lintegral_kernel)

end Alg

end FoundationsRL.DECLower.LB


open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace FoundationsRL.DECLower.LB

theorem inv_mul_expRegret_eq_integral_gap' {D O : Type*} [MeasurableSpace D] [MeasurableSpace O]
    (alg : Algorithm D O) (M : Kernel D (ℝ × O)) (hM : IsModel M) (T : ℕ) :
    (T : ℝ)⁻¹ * expRegret alg M T = ∫ d, gap M d ∂(avgActionDist alg M T) := by
  have : IsMarkovKernel M := hM.1
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · simp [expRegret, avgActionDist]
  have hP := isProbabilityMeasure_avgActionDist alg M hT
  have hmg : Measurable (gap M) := measurable_const.sub (measurable_meanReward M)
  have hgm : ∀ d, 0 ≤ gap M d ∧ gap M d ≤ 1 := fun d => by
    have : Nonempty D := ⟨d⟩
    have h1 := meanReward_mem M hM d
    have h2 := optValue_mem M hM
    have h3 := meanReward_le_optValue M hM d
    unfold gap; constructor <;> linarith
  have hi : Integrable (gap M) (avgActionDist alg M T) :=
    Integrable.of_bound hmg.aestronglyMeasurable 1 (Filter.Eventually.of_forall (fun d => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hgm d).1]; exact (hgm d).2))
  rw [expRegret_eq alg M hM T, ← lintegral_avgActionDist alg M T hmg.ennreal_ofReal,
    ← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall (fun d => (hgm d).1)),
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
    ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) (integral_nonneg (fun d => (hgm d).1)))]
  have : (T : ℝ) ≠ 0 := by positivity
  field_simp

end FoundationsRL.DECLower.LB

theorem solution {D O : Type*} [MeasurableSpace D] [MeasurableSpace O]
    (alg : FoundationsRL.DECLower.Algorithm D O) (M : ProbabilityTheory.Kernel D (ℝ × O))
    (hM : FoundationsRL.DECLower.IsModel M) (T : ℕ) :
    (T : ℝ)⁻¹ * FoundationsRL.DECLower.expRegret alg M T =
      ∫ d, FoundationsRL.DECLower.gap M d ∂(FoundationsRL.DECLower.avgActionDist alg M T) :=
  FoundationsRL.DECLower.LB.inv_mul_expRegret_eq_integral_gap' alg M hM T
