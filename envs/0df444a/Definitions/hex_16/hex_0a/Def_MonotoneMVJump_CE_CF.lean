-- Prove2me | Definitions.hex_16.hex_0a.Def_MonotoneMVJump_CE_CF
-- name    : MonotoneMVJump_CE_CF
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-01T04:52:03.547799+00:00
-- url     : https://prove2.me/theorems/160a63ab-814b-5bfa-92cb-94d069cf98a2
-- title:
--   Compensation formula for an enumerated Poisson random measure
-- statement:
--   Let $N$ be an $(\mathcal F_t)$-Poisson random measure on $[0,\infty)\times\mathbb R$ with intensity $du\otimes\nu$ whose atoms are enumerated measurably as $(A_i,\text{act}_i)_{i\in\mathbb N}$. For every predictable $f\ge0$ and every Borel set of marks $B$,
--   $$E\Big[\sum_{\text{atoms }(u,p),\ p\in B} f(u,\omega)\Big]=\nu(B)\;E\Big[\int_0^\infty f(u,\omega)\,du\Big].$$
--   The proof identifies both sides as measures on the predictable σ-algebra, checks them on the π-system of predictable rectangles $(a,b]\times F$, $F\in\mathcal F_a$, and $\{0\}\times F$, and concludes by uniqueness of measures.
--
--   **Formalization Note** This file is one module of a machine-checked counterexample to Theorem 9 of the source paper; the modules are chained by imports and the final module `Def_MonotoneMVJump_CE_Final` proves `MonotoneMVJump.Compare.CE.theorem_9_false`.
-- source:
--   Counterexample to Theorem 9 (p. 28) of Li, Liang, Pang, *Comparison Between Mean-Variance and Monotone Mean-Variance Preferences Under Jump Diffusion and Stochastic Factor Model*, https://arxiv.org/abs/2211.14473v2 (Definition 2 p. 7, Definition 3 p. 19, Assumption 1 p. 27, Theorem 9 p. 28)

import Mathlib
import Definitions.hex_b1.hex_de.Def_JacodTodorov10_LLN_Noise
import Definitions.hex_ab.hex_65.Def_MonotoneMVJump_CE_Leb

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace MonotoneMVJump.Compare.CE

open JacodTodorov10.LLN

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- A measurable enumeration of the atoms of `N`. -/
structure Enum (N : Ω → Set (ℝ≥0 × ℝ)) where
  A : ℕ → Ω → ℝ≥0 × ℝ
  act : ℕ → Set Ω
  measA : ∀ i, Measurable (A i)
  measAct : ∀ i, MeasurableSet (act i)
  eq : ∀ ω, N ω = {q | ∃ i, ω ∈ act i ∧ A i ω = q}
  inj : ∀ ω i j, ω ∈ act i → ω ∈ act j → A i ω = A j ω → i = j

variable {N : Ω → Set (ℝ≥0 × ℝ)} (E : Enum N)

lemma Enum.cnt_eq (ω : Ω) (B : Set (ℝ≥0 × ℝ)) :
    cnt N ω B = ∑' i, (E.act i ∩ (fun ω => E.A i ω) ⁻¹' B).indicator 1 ω := by
  set I : Set ℕ := {i | ω ∈ E.act i ∧ E.A i ω ∈ B} with hI
  have himg : N ω ∩ B = (fun i => E.A i ω) '' I := by
    rw [E.eq ω]; ext q
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_image, hI]
    constructor
    · rintro ⟨⟨i, hi, rfl⟩, hq⟩; exact ⟨i, ⟨hi, hq⟩, rfl⟩
    · rintro ⟨i, ⟨hi, hq⟩, rfl⟩; exact ⟨⟨i, hi, rfl⟩, hq⟩
  have hinj : Set.InjOn (fun i => E.A i ω) I := fun i hi j hj h => E.inj ω i j hi.1 hj.1 h
  unfold cnt
  rw [himg, hinj.encard_image, ← ENNReal.tsum_set_one, tsum_subtype I (fun _ => (1 : ℝ≥0∞))]
  congr 1

/-- The generating π-system of the predictable σ-algebra used here. -/
def Cgen (𝓕 : Filtration ℝ≥0 mΩ) : Set (Set (ℝ≥0 × Ω)) :=
  {S | ∃ a b F, MeasurableSet[𝓕 a] F ∧ S = Set.Ioc a b ×ˢ F} ∪
    {S | ∃ F, MeasurableSet[𝓕 0] F ∧ S = {0} ×ˢ F}

variable (𝓕 : Filtration ℝ≥0 mΩ)

lemma Cgen_pi : IsPiSystem (Cgen 𝓕) := by
  rintro S (⟨a, b, F, hF, rfl⟩ | ⟨F, hF, rfl⟩) T (⟨c, d, G, hG, rfl⟩ | ⟨G, hG, rfl⟩) hne
  · left
    refine ⟨max a c, min b d, F ∩ G, ?_, ?_⟩
    · exact (𝓕.mono (le_max_left a c) _ hF).inter (𝓕.mono (le_max_right a c) _ hG)
    · rw [Set.prod_inter_prod, Set.Ioc_inter_Ioc]
  · exfalso
    obtain ⟨⟨u, ω⟩, h1, h2⟩ := hne
    simp only [Set.mem_prod, Set.mem_Ioc, Set.mem_singleton_iff] at h1 h2
    rw [h2.1] at h1
    exact absurd h1.1.1 (not_lt.mpr zero_le)
  · exfalso
    obtain ⟨⟨u, ω⟩, h1, h2⟩ := hne
    simp only [Set.mem_prod, Set.mem_Ioc, Set.mem_singleton_iff] at h1 h2
    rw [h1.1] at h2
    exact absurd h2.1.1 (not_lt.mpr zero_le)
  · right
    exact ⟨F ∩ G, hF.inter hG, by rw [Set.prod_inter_prod, Set.inter_self]⟩

lemma Cgen_meas {S : Set (ℝ≥0 × Ω)} (hS : S ∈ Cgen 𝓕) : MeasurableSet[𝓕.predictable] S := by
  rcases hS with ⟨a, b, F, hF, rfl⟩ | ⟨F, hF, rfl⟩
  · exact measurableSet_predictable_Ioc_prod a b hF
  · exact measurableSet_predictable_singleton_bot_prod (𝓕 := 𝓕) hF

lemma Cgen_gen : 𝓕.predictable = MeasurableSpace.generateFrom (Cgen 𝓕) := by
  apply le_antisymm
  · apply measurableSpace_le_predictable_of_measurableSet
    · intro A hA
      apply MeasurableSpace.measurableSet_generateFrom
      exact Or.inr ⟨A, hA, rfl⟩
    · intro i A hA
      have : Set.Ioi i ×ˢ A = ⋃ n : ℕ, Set.Ioc i (i + n) ×ˢ A := by
        ext ⟨u, ω⟩
        simp only [Set.mem_prod, Set.mem_Ioi, Set.mem_iUnion, Set.mem_Ioc]
        constructor
        · rintro ⟨hu, hω⟩
          obtain ⟨n, hn⟩ := exists_nat_ge (u : ℝ≥0)
          exact ⟨n, ⟨hu, le_trans hn (le_add_of_nonneg_left zero_le)⟩, hω⟩
        · rintro ⟨n, ⟨hu, _⟩, hω⟩; exact ⟨hu, hω⟩
      rw [this]
      exact MeasurableSet.iUnion fun n =>
        MeasurableSpace.measurableSet_generateFrom (Or.inl ⟨i, i + n, A, hA, rfl⟩)
  · exact MeasurableSpace.generateFrom_le fun S hS => Cgen_meas 𝓕 hS

lemma pred_le_prod : 𝓕.predictable ≤ (inferInstance : MeasurableSpace (ℝ≥0 × Ω)) := by
  apply measurableSpace_le_predictable_of_measurableSet
  · intro A hA; exact (measurableSet_singleton _).prod (𝓕.le _ _ hA)
  · intro i A hA; exact measurableSet_Ioi.prod (𝓕.le _ _ hA)

variable (P : Measure Ω)

/-- the atom measure restricted to marks in `Bm`, on `ℝ≥0 × Ω` -/
noncomputable def Lm (Bm : Set ℝ) : Measure (ℝ≥0 × Ω) :=
  Measure.sum fun i => (P.restrict (E.act i ∩ (fun ω => (E.A i ω).2) ⁻¹' Bm)).map
    (fun ω => ((E.A i ω).1, ω))

lemma measurable_atomMap (i : ℕ) : Measurable (fun ω => ((E.A i ω).1, ω)) :=
  ((E.measA i).fst).prodMk measurable_id

lemma measurableSet_actB (i : ℕ) {Bm : Set ℝ} (hBm : MeasurableSet Bm) :
    MeasurableSet (E.act i ∩ (fun ω => (E.A i ω).2) ⁻¹' Bm) :=
  (E.measAct i).inter ((E.measA i).snd hBm)

lemma lintegral_Lm {Bm : Set ℝ} (hBm : MeasurableSet Bm) (f : ℝ≥0 × Ω → ℝ≥0∞)
    (hf : Measurable f) :
    ∫⁻ p, f p ∂(Lm E P Bm) = ∫⁻ ω, ∑' i, (E.act i ∩ (fun ω => (E.A i ω).2) ⁻¹' Bm).indicator
      (fun ω => f ((E.A i ω).1, ω)) ω ∂P := by
  unfold Lm
  rw [lintegral_sum_measure]
  have hmeas : ∀ i, AEMeasurable ((E.act i ∩ (fun ω => (E.A i ω).2) ⁻¹' Bm).indicator
      (fun ω => f ((E.A i ω).1, ω))) P := fun i =>
    (Measurable.indicator (hf.comp (measurable_atomMap E i)) (measurableSet_actB E i hBm)).aemeasurable
  rw [lintegral_tsum hmeas]
  congr 1; funext i
  rw [lintegral_map hf (measurable_atomMap E i), lintegral_indicator (measurableSet_actB E i hBm)]

lemma lintegral_indicator_mul_indep [IsProbabilityMeasure P] {F : Set Ω} {a : ℝ≥0} (hF : MeasurableSet[𝓕 a] F)
    {X : Ω → ℝ≥0∞} (hX : Measurable X)
    (hind : Indep (MeasurableSpace.comap X inferInstance) (𝓕 a) P) :
    ∫⁻ ω, F.indicator 1 ω * X ω ∂P = P F * ∫⁻ ω, X ω ∂P := by
  have hFm : Measurable[𝓕 a] (F.indicator (fun _ => (1 : ℝ≥0∞))) := measurable_const.indicator hF
  have hI : IndepFun (F.indicator (fun _ => (1 : ℝ≥0∞))) X P := by
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le_left hind.symm hFm.comap_le
  show ∫⁻ ω, (F.indicator (fun _ => (1 : ℝ≥0∞)) * X) ω ∂P = _
  rw [lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun (hFm.mono (𝓕.le a) le_rfl) hX hI]
  rw [lintegral_indicator_const (𝓕.le a _ hF), one_mul]

variable {ν : Measure ℝ} [IsFiniteMeasure ν] [IsProbabilityMeasure P]

lemma Lm_apply {Bm : Set ℝ} (hBm : MeasurableSet Bm) {S : Set (ℝ≥0 × Ω)} (hS : MeasurableSet S) :
    Lm E P Bm S = ∫⁻ ω, ∑' i, (E.act i ∩ (fun ω => (E.A i ω).2) ⁻¹' Bm).indicator
      (fun ω => S.indicator 1 ((E.A i ω).1, ω)) ω ∂P := by
  rw [← lintegral_indicator_one hS, lintegral_Lm E P hBm _ (measurable_one.indicator hS)]

lemma Lm_rect (hN : IsFPoisson 𝓕 P ν N) {Bm : Set ℝ} (hBm : MeasurableSet Bm) (a b : ℝ≥0)
    {F : Set Ω} (hF : MeasurableSet[𝓕 a] F) :
    Lm E P Bm (Set.Ioc a b ×ˢ F) = ν Bm * (lebPos (Set.Ioc a b) * P F) := by
  have hFm : MeasurableSet F := 𝓕.le a _ hF
  have hB : MeasurableSet (Set.Ioc a b ×ˢ Bm) := measurableSet_Ioc.prod hBm
  rw [Lm_apply E P hBm (measurableSet_Ioc.prod hFm)]
  have hpt : ∀ ω, (∑' i, (E.act i ∩ (fun ω => (E.A i ω).2) ⁻¹' Bm).indicator
      (fun ω => (Set.Ioc a b ×ˢ F).indicator 1 ((E.A i ω).1, ω)) ω)
        = F.indicator 1 ω * cnt N ω (Set.Ioc a b ×ˢ Bm) := by
    intro ω
    rw [E.cnt_eq, ← ENNReal.tsum_mul_left]
    congr 1; funext i
    by_cases hω : ω ∈ F <;>
    by_cases h1 : ω ∈ E.act i <;>
    by_cases h2 : (E.A i ω).2 ∈ Bm <;>
    by_cases h3 : (E.A i ω).1 ∈ Set.Ioc a b <;>
    simp [Set.indicator, hω, h1, h2, h3]
  simp_rw [hpt]
  have hind := hN.2.2.2.2 a _ hB (fun q hq => ⟨hq.1.1, trivial⟩) (by
    rw [Measure.prod_prod, lebPos_Ioc]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _))
  rw [lintegral_indicator_mul_indep 𝓕 P hF (hN.2.1 _ hB) hind, hN.2.2.2.1 _ hB, Measure.prod_prod]
  ring

lemma Lm_zero (hN : IsFPoisson 𝓕 P ν N) {Bm : Set ℝ} (hBm : MeasurableSet Bm)
    (F : Set Ω) : Lm E P Bm ({0} ×ˢ F) = 0 := by
  refine le_antisymm ?_ zero_le
  calc Lm E P Bm ({0} ×ˢ F) ≤ Lm E P Bm ({0} ×ˢ Set.univ) :=
        measure_mono (Set.prod_mono le_rfl (Set.subset_univ _))
    _ = ∫⁻ ω, cnt N ω ({0} ×ˢ Bm) ∂P := by
        rw [Lm_apply E P hBm ((measurableSet_singleton _).prod MeasurableSet.univ)]
        congr 1; funext ω
        rw [E.cnt_eq]
        congr 1; funext i
        by_cases h1 : ω ∈ E.act i <;>
        by_cases h2 : (E.A i ω).2 ∈ Bm <;>
        by_cases h3 : (E.A i ω).1 = 0 <;>
        simp [Set.indicator, h1, h2, h3]
    _ = 0 := by
        rw [hN.2.2.2.1 _ ((measurableSet_singleton _).prod hBm), Measure.prod_prod,
          lebPos_singleton, zero_mul]

/-- the `B`-sequence covering `ℝ≥0 × Ω` -/
def Bseq : ℕ → Set (ℝ≥0 × Ω)
  | 0 => {0} ×ˢ Set.univ
  | n + 1 => Set.Ioc 0 ((n : ℝ≥0) + 1) ×ˢ Set.univ

lemma Bseq_mem (n : ℕ) : Bseq (Ω := Ω) n ∈ Cgen 𝓕 := by
  cases n with
  | zero => exact Or.inr ⟨Set.univ, MeasurableSet.univ, rfl⟩
  | succ n => exact Or.inl ⟨0, (n : ℝ≥0) + 1, Set.univ, MeasurableSet.univ, rfl⟩

lemma Bseq_union : ⋃ n, Bseq (Ω := Ω) n = Set.univ := by
  apply Set.eq_univ_of_forall
  rintro ⟨u, ω⟩
  rcases eq_or_lt_of_le (zero_le : 0 ≤ u) with h | h
  · exact Set.mem_iUnion.mpr ⟨0, by simp [Bseq, ← h]⟩
  · obtain ⟨n, hn⟩ := exists_nat_ge u
    exact Set.mem_iUnion.mpr ⟨n + 1, by
      simp only [Bseq, Set.mem_prod, Set.mem_Ioc, Set.mem_univ, and_true]
      exact ⟨h, hn.trans (le_add_of_nonneg_right zero_le)⟩⟩

/-- The compensation formula as an identity of measures on the predictable σ-algebra. -/
theorem cf_measure (hN : IsFPoisson 𝓕 P ν N) {Bm : Set ℝ} (hBm : MeasurableSet Bm) :
    (Lm E P Bm).trim (pred_le_prod 𝓕) = (ν Bm • lebPos.prod P).trim (pred_le_prod 𝓕) := by
  symm
  refine @Measure.ext_of_generateFrom_of_iUnion _ 𝓕.predictable _ _ (Cgen 𝓕) Bseq
    (Cgen_gen 𝓕) (Cgen_pi 𝓕) Bseq_union (Bseq_mem 𝓕) ?_ ?_
  · intro n
    rw [trim_measurableSet_eq _ (Cgen_meas 𝓕 (Bseq_mem 𝓕 n))]
    cases n with
    | zero => simp [Bseq, Measure.prod_prod, lebPos_singleton]
    | succ n =>
      simp only [Bseq, Measure.smul_apply, Measure.prod_prod, lebPos_Ioc, smul_eq_mul]
      exact ENNReal.mul_ne_top (measure_ne_top _ _)
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))
  · intro S hS
    rw [trim_measurableSet_eq _ (Cgen_meas 𝓕 hS), trim_measurableSet_eq _ (Cgen_meas 𝓕 hS)]
    rcases hS with ⟨a, b, F, hF, rfl⟩ | ⟨F, hF, rfl⟩
    · rw [Lm_rect E 𝓕 P hN hBm a b hF, Measure.smul_apply, Measure.prod_prod, smul_eq_mul]
    · rw [Lm_zero E 𝓕 P hN hBm F, Measure.smul_apply, Measure.prod_prod, lebPos_singleton]
      simp

/-- **Compensation formula** for a measurably enumerated `𝓕`-Poisson random measure: for a
predictable `f ≥ 0` and a measurable set of marks `Bm`,
`E Σ_{atoms (u,p), p ∈ Bm} f(u) = ν(Bm) E ∫ f(u) du`. -/
theorem cf (hN : IsFPoisson 𝓕 P ν N) {Bm : Set ℝ} (hBm : MeasurableSet Bm)
    (f : ℝ≥0 × Ω → ℝ≥0∞) (hf : Measurable[𝓕.predictable] f) :
    ∫⁻ ω, ∑' i, (E.act i ∩ (fun ω => (E.A i ω).2) ⁻¹' Bm).indicator
      (fun ω => f ((E.A i ω).1, ω)) ω ∂P = ν Bm * ∫⁻ p, f p ∂(lebPos.prod P) := by
  have hf' : Measurable f := hf.mono (pred_le_prod 𝓕) le_rfl
  rw [← lintegral_Lm E P hBm f hf', ← lintegral_trim (pred_le_prod 𝓕) hf,
    cf_measure E 𝓕 P hN hBm, lintegral_trim (pred_le_prod 𝓕) hf, lintegral_smul_measure,
    smul_eq_mul]

end MonotoneMVJump.Compare.CE


