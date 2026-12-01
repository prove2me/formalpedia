-- Prove2me | Definitions.hex_9e.hex_a6.Def_MonotoneMVJump_CE_Pois
-- name    : MonotoneMVJump_CE_Pois
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-01T04:53:01.79707+00:00
-- url     : https://prove2.me/theorems/9ea64245-08a4-586f-a942-33db28448c25
-- title:
--   Poisson atoms with distinct times and marks in a fixed sequence
-- statement:
--   From a Poisson point family with intensity $du\otimes\nu$ on $[0,\infty)\times\mathbb R$ we build the random set of atoms $N(\omega)$, restricted to a full-measure good event on which: no two atoms share a time, all marks lie in $\{d_j\}$, and every bounded time window contains finitely many atoms. We prove the good event has probability one, that the counting measure of $N$ is an abstract Poisson random measure with intensity $du\otimes\nu$ (independent counts on disjoint sets), and give a measurable enumeration of the atoms.
--
--   **Formalization Note** This file is one module of a machine-checked counterexample to Theorem 9 of the source paper; the modules are chained by imports and the final module `Def_MonotoneMVJump_CE_Final` proves `MonotoneMVJump.Compare.CE.theorem_9_false`.
-- source:
--   Counterexample to Theorem 9 (p. 28) of Li, Liang, Pang, *Comparison Between Mean-Variance and Monotone Mean-Variance Preferences Under Jump Diffusion and Stochastic Factor Model*, https://arxiv.org/abs/2211.14473v2 (Definition 2 p. 7, Definition 3 p. 19, Assumption 1 p. 27, Theorem 9 p. 28)

import Mathlib
import Theorems.hex_22.hex_1c.Thm_Kyprianou_Ch02_pointFamilyInfiniteCountTopV3
import Theorems.hex_87.hex_a8.Thm_Kyprianou_Ch02_abstractPRMDisjointSigmaIndepV8
import Theorems.hex_48.hex_e2.Thm_Kyprianou_Ch06_Bridges_abstractPoissonRandomMeasureAEModificationV2
import Theorems.hex_46.hex_ed.Thm_ProbabilityTheory_lintegral_poissonRandomMeasure
import Theorems.hex_9a.hex_94.Thm_ProbabilityTheory_lintegral_lintegral_poissonRandomMeasure
import Theorems.hex_11.hex_59.Thm_Kyprianou_Ch02_pointFamilyCountableCountsIndependentV3
import Theorems.hex_c2.hex_ed.Thm_Kyprianou_Ch02_pointFamilyFinitePRMCoreCh02V1
import Theorems.hex_5b.hex_fd.Thm_Kyprianou_Ch02_pointFamilyFiniteCountNatV3
import Theorems.hex_16.hex_4c.Thm_Kyprianou_Ch06_independentAtomlessRealFirstArrivalTieNull
import Definitions.hex_ef.hex_64.Def_MonotoneMVJump_CE_Base
import Definitions.hex_16.hex_0a.Def_MonotoneMVJump_CE_CF

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace MonotoneMVJump.Compare.CE

open JacodTodorov10.LLN

/-- the intensity `ds ⊗ ν` -/
noncomputable def mI : Measure (ℝ≥0 × ℝ) := lebPos.prod nu

instance : SigmaFinite mI := by unfold mI; infer_instance

lemma tsum_indicator_eq_encard (S : Set ℕ) :
    ∑' i, S.indicator (fun _ => (1 : ℝ≥0∞)) i = S.encard := by
  rw [← tsum_subtype S (fun _ => (1 : ℝ≥0∞)), ENNReal.tsum_set_one]

lemma finite_iff_tsum_lt_top (S : Set ℕ) :
    S.Finite ↔ ∑' i, S.indicator (fun _ => (1 : ℝ≥0∞)) i < ⊤ := by
  rw [tsum_indicator_eq_encard, ENat.toENNReal_lt_top]
  exact Set.encard_lt_top_iff.symm

variable {Ωp : Type} [MeasurableSpace Ωp] (K : ℕ → Ωp → ℕ) (X : ℕ → ℕ → Ωp → ℝ≥0 × ℝ)

/-- the `i`-th point (via `Nat.unpair`) -/
def Aat (i : ℕ) (ω : Ωp) : ℝ≥0 × ℝ := X (Nat.unpair i).1 (Nat.unpair i).2 ω

/-- the `i`-th point is present -/
def actR (i : ℕ) : Set Ωp := {ω | (Nat.unpair i).2 < K (Nat.unpair i).1 ω}

/-- the good event: no two present points at the same time, marks in `{d j}`, finitely many
points in bounded time windows -/
def good : Set Ωp :=
  {ω | (∀ i j, i ≠ j → ω ∈ actR K i → ω ∈ actR K j → (Aat X i ω).1 ≠ (Aat X j ω).1) ∧
    (∀ i, ω ∈ actR K i → (Aat X i ω).2 ∈ Set.range d) ∧
    (∀ n : ℕ, {i | ω ∈ actR K i ∧ (Aat X i ω).1 ≤ n}.Finite)}

/-- the atoms -/
def N0 (ω : Ωp) : Set (ℝ≥0 × ℝ) := {q | ∃ i, ω ∈ actR K i ∩ good K X ∧ Aat X i ω = q}

variable (hK : ∀ k, Measurable (K k)) (hX : ∀ k n, Measurable (X k n))
include hK hX

lemma measurable_Aat (i : ℕ) : Measurable (Aat X i) := hX _ _

lemma measurableSet_actR (i : ℕ) : MeasurableSet (actR K i) :=
  measurableSet_lt measurable_const (hK _)

lemma measurableSet_good : MeasurableSet (good K X) := by
  have h1 : MeasurableSet {ω | ∀ i j, i ≠ j → ω ∈ actR K i → ω ∈ actR K j →
      (Aat X i ω).1 ≠ (Aat X j ω).1} := by
    have : {ω | ∀ i j, i ≠ j → ω ∈ actR K i → ω ∈ actR K j → (Aat X i ω).1 ≠ (Aat X j ω).1}
        = ⋂ i, ⋂ j, ⋂ (_ : i ≠ j),
          ((actR K i)ᶜ ∪ (actR K j)ᶜ ∪ {ω | (Aat X i ω).1 = (Aat X j ω).1}ᶜ) := by
      ext ω; simp only [Set.mem_iInter, Set.mem_union, Set.mem_compl_iff]
      constructor
      · intro h i j hij; by_contra hc; push Not at hc
        exact h i j hij hc.1.1 hc.1.2 hc.2
      · intro h i j hij hi hj he; rcases h i j hij with (hc | hc) | hc
        · exact hc hi
        · exact hc hj
        · exact hc he
    rw [this]
    refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => MeasurableSet.iInter fun _ => ?_
    exact (((measurableSet_actR K X hK hX i).compl).union
        (measurableSet_actR K X hK hX j).compl).union
      (measurableSet_eq_fun (measurable_Aat K X hK hX i).fst (measurable_Aat K X hK hX j).fst).compl
  have h2 : MeasurableSet {ω | ∀ i, ω ∈ actR K i → (Aat X i ω).2 ∈ Set.range d} := by
    have : {ω | ∀ i, ω ∈ actR K i → (Aat X i ω).2 ∈ Set.range d}
        = ⋂ i, ((actR K i)ᶜ ∪ (fun ω => (Aat X i ω).2) ⁻¹' Set.range d) := by
      ext ω; simp only [Set.mem_iInter, Set.mem_union, Set.mem_compl_iff, Set.mem_preimage]
      constructor
      · intro h i; by_cases hi : ω ∈ actR K i
        · exact Or.inr (h i hi)
        · exact Or.inl hi
      · intro h i hi; rcases h i with hc | hc
        · exact absurd hi hc
        · exact hc
    rw [this]
    exact MeasurableSet.iInter fun i => (measurableSet_actR K X hK hX i).compl.union
      ((measurable_Aat K X hK hX i).snd (Set.countable_range d).measurableSet)
  have h3 : MeasurableSet {ω | ∀ n : ℕ, {i | ω ∈ actR K i ∧ (Aat X i ω).1 ≤ n}.Finite} := by
    have : {ω | ∀ n : ℕ, {i | ω ∈ actR K i ∧ (Aat X i ω).1 ≤ n}.Finite}
        = ⋂ n : ℕ, {ω | ∑' i, (actR K i ∩ {ω | (Aat X i ω).1 ≤ n}).indicator
            (fun _ => (1 : ℝ≥0∞)) ω < ⊤} := by
      ext ω; simp only [Set.mem_iInter]
      refine forall_congr' fun n => ?_
      show _ ↔ _ < (⊤ : ℝ≥0∞)
      rw [finite_iff_tsum_lt_top]
      have : ∀ i, {i | ω ∈ actR K i ∧ (Aat X i ω).1 ≤ n}.indicator (fun _ => (1 : ℝ≥0∞)) i
          = (actR K i ∩ {ω | (Aat X i ω).1 ≤ n}).indicator (fun _ => (1 : ℝ≥0∞)) ω := by
        intro i; simp only [Set.indicator]; rfl
      simp_rw [this]
    rw [this]
    refine MeasurableSet.iInter fun n => measurableSet_lt ?_ measurable_const
    refine Measurable.ennreal_tsum fun i => ?_
    exact measurable_const.indicator ((measurableSet_actR K X hK hX i).inter
        (measurableSet_le (measurable_Aat K X hK hX i).fst measurable_const))
  have : good K X = {ω | ∀ i j, i ≠ j → ω ∈ actR K i → ω ∈ actR K j →
      (Aat X i ω).1 ≠ (Aat X j ω).1} ∩
      ({ω | ∀ i, ω ∈ actR K i → (Aat X i ω).2 ∈ Set.range d} ∩
      {ω | ∀ n : ℕ, {i | ω ∈ actR K i ∧ (Aat X i ω).1 ≤ n}.Finite}) := rfl
  rw [this]; exact h1.inter (h2.inter h3)

/-- the measurable enumeration of `N0` -/
def enum0 : Enum (N0 K X) where
  A := Aat X
  act := fun i => actR K i ∩ good K X
  measA := measurable_Aat K X hK hX
  measAct := fun i => (measurableSet_actR K X hK hX i).inter (measurableSet_good K X hK hX)
  eq := fun _ => rfl
  inj := by
    intro ω i j hi hj hij
    by_contra hne
    exact hi.2.1 i j hne hi.1 hj.1 (by rw [hij])


omit hK hX in
/-- the Poisson random measure as a count over the enumerated atoms -/
lemma prm_eq_tsum (ω : Ωp) {B : Set (ℝ≥0 × ℝ)} (hB : MeasurableSet B) :
    poissonRandomMeasure K X ω B =
      ∑' i, (actR K i ∩ Aat X i ⁻¹' B).indicator (fun _ => (1 : ℝ≥0∞)) ω := by
  unfold poissonRandomMeasure
  rw [Measure.sum_apply _ hB]
  simp_rw [Measure.sum_apply _ hB]
  rw [← ENNReal.tsum_prod, ← (Nat.pairEquiv.symm).tsum_eq]
  refine tsum_congr fun i => ?_
  simp only [Nat.pairEquiv_symm_apply]
  by_cases h1 : (Nat.unpair i).2 < K (Nat.unpair i).1 ω
  · rw [if_pos h1, Measure.dirac_apply' _ hB]
    by_cases h2 : X (Nat.unpair i).1 (Nat.unpair i).2 ω ∈ B
    · rw [Set.indicator_of_mem h2,
        Set.indicator_of_mem (show ω ∈ actR K i ∩ Aat X i ⁻¹' B from ⟨h1, h2⟩)]; rfl
    · rw [Set.indicator_of_notMem h2,
        Set.indicator_of_notMem (fun h : ω ∈ actR K i ∩ Aat X i ⁻¹' B => h2 h.2)]
  · rw [if_neg h1]
    exact (Set.indicator_of_notMem (fun h : ω ∈ actR K i ∩ Aat X i ⁻¹' B => h1 h.1) _).symm

omit hK hX in
lemma prm_eq_encard (ω : Ωp) {B : Set (ℝ≥0 × ℝ)} (hB : MeasurableSet B) :
    poissonRandomMeasure K X ω B = ({i | ω ∈ actR K i ∧ Aat X i ω ∈ B}.encard : ℝ≥0∞) := by
  rw [prm_eq_tsum K X ω hB, ← tsum_indicator_eq_encard]
  refine tsum_congr fun i => ?_
  classical
  simp only [Set.indicator]
  exact if_congr Iff.rfl rfl rfl

omit hK hX in
lemma prm_nat_or_top (ω : Ωp) {B : Set (ℝ≥0 × ℝ)} (hB : MeasurableSet B) :
    (∃ n : ℕ, poissonRandomMeasure K X ω B = (n : ℝ≥0∞)) ∨ poissonRandomMeasure K X ω B = ⊤ := by
  rw [prm_eq_encard K X ω hB]
  generalize ({i | ω ∈ actR K i ∧ Aat X i ω ∈ B}.encard) = e
  induction e using ENat.recTopCoe with
  | top => right; simp
  | coe n => left; exact ⟨n, by simp⟩

lemma cnt_N0 (ω : Ωp) {B : Set (ℝ≥0 × ℝ)} (hB : MeasurableSet B) :
    cnt (N0 K X) ω B = (good K X).indicator (fun ω => poissonRandomMeasure K X ω B) ω := by
  rw [(enum0 K X hK hX).cnt_eq]
  by_cases hg : ω ∈ good K X
  · rw [Set.indicator_of_mem hg, prm_eq_tsum K X ω hB]
    refine tsum_congr fun i => ?_
    by_cases h : ω ∈ actR K i ∩ Aat X i ⁻¹' B
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem
        (show ω ∈ (enum0 K X hK hX).act i ∩ (fun ω => (enum0 K X hK hX).A i ω) ⁻¹' B from
          ⟨⟨h.1, hg⟩, h.2⟩)]; rfl
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem
        (fun h' : ω ∈ (enum0 K X hK hX).act i ∩ (fun ω => (enum0 K X hK hX).A i ω) ⁻¹' B =>
          h ⟨h'.1.1, h'.2⟩)]
  · rw [Set.indicator_of_notMem hg]
    refine ENNReal.tsum_eq_zero.mpr fun i => ?_
    simp only [enum0, Set.indicator, Set.mem_inter_iff, hg, and_false, false_and, if_false]


section AS

variable {μp : Measure Ωp} [IsProbabilityMeasure μp]

omit hK hX in
lemma mI_time_null (x : ℝ) : mI {q : ℝ≥0 × ℝ | (q.1 : ℝ) = x} = 0 := by
  have hsub : {q : ℝ≥0 × ℝ | (q.1 : ℝ) = x} ⊆ {x.toNNReal} ×ˢ Set.univ := by
    intro q hq
    simp only [Set.mem_prod, Set.mem_singleton_iff, Set.mem_univ, and_true]
    rw [← (show ((q.1 : ℝ)).toNNReal = q.1 from Real.toNNReal_coe), show (q.1 : ℝ) = x from hq]
  refine le_antisymm ((measure_mono hsub).trans ?_) (zero_le)
  unfold mI
  rw [Measure.prod_prod, lebPos_singleton, zero_mul]

omit hK hX in
lemma lintegral_prm (hd : IsPoissonPointFamily K X mI μp) {B : Set (ℝ≥0 × ℝ)}
    (hB : MeasurableSet B) : ∫⁻ ω, poissonRandomMeasure K X ω B ∂μp = mI B := by
  have h := lintegral_lintegral_poissonRandomMeasure hd (measurable_const.indicator hB
    (f := fun _ : ℝ≥0 × ℝ => (1 : ℝ≥0∞)))
  simp only [lintegral_indicator_one hB, lintegral_indicator hB, setLIntegral_const, one_mul] at h
  simpa only [lintegral_indicator_const hB, one_mul] using h

omit hK hX in
lemma ae_marks (hd : IsPoissonPointFamily K X mI μp) :
    ∀ᵐ ω ∂μp, ∀ i, ω ∈ actR K i → (Aat X i ω).2 ∈ Set.range d := by
  have hB : MeasurableSet (Set.univ ×ˢ (Set.range d)ᶜ : Set (ℝ≥0 × ℝ)) :=
    MeasurableSet.univ.prod (Set.countable_range d).measurableSet.compl
  have h0 : mI (Set.univ ×ˢ (Set.range d)ᶜ) = 0 := by
    unfold mI
    rw [Measure.prod_prod]
    have : nu (Set.range d)ᶜ = 0 := by
      rw [nu_apply _ (Set.countable_range d).measurableSet.compl]
      refine ENNReal.tsum_eq_zero.mpr fun j => ?_
      rw [Set.indicator_of_notMem (by simp), mul_zero]
    rw [this, mul_zero]
  have hint := lintegral_prm K X hd hB
  rw [h0, lintegral_eq_zero_iff
    ((Kyprianou.Ch02.pointFamilyFinitePRMCoreCh02V1 μp mI K X hd).1 _ hB)] at hint
  filter_upwards [hint] with ω hω
  intro i hi
  have h1 : poissonRandomMeasure K X ω (Set.univ ×ˢ (Set.range d)ᶜ) = 0 := hω
  rw [prm_eq_encard K X ω hB] at h1
  have h2 : {i | ω ∈ actR K i ∧ Aat X i ω ∈ (Set.univ ×ˢ (Set.range d)ᶜ : Set (ℝ≥0 × ℝ))} = ∅ := by
    rw [← Set.encard_eq_zero]; exact_mod_cast h1
  by_contra hc
  have : i ∈ {i | ω ∈ actR K i ∧ Aat X i ω ∈ (Set.univ ×ˢ (Set.range d)ᶜ : Set (ℝ≥0 × ℝ))} :=
    ⟨hi, Set.mem_univ _, hc⟩
  rw [h2] at this; exact this

omit hK hX in
lemma ae_finite (hd : IsPoissonPointFamily K X mI μp) :
    ∀ᵐ ω ∂μp, ∀ n : ℕ, {i | ω ∈ actR K i ∧ (Aat X i ω).1 ≤ n}.Finite := by
  rw [ae_all_iff]
  intro n
  have hB : MeasurableSet (Set.Iic (n : ℝ≥0) ×ˢ (Set.univ : Set ℝ)) :=
    measurableSet_Iic.prod MeasurableSet.univ
  have hfin : mI (Set.Iic (n : ℝ≥0) ×ˢ (Set.univ : Set ℝ)) < ⊤ := by
    unfold mI; rw [Measure.prod_prod, lebPos_Iic]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top nu_univ_lt_top
  filter_upwards [(Kyprianou.Ch02.pointFamilyFinitePRMCoreCh02V1 μp mI K X hd).2.2 _ hB hfin]
    with ω hω
  rw [prm_eq_encard K X ω hB] at hω
  have : {i | ω ∈ actR K i ∧ Aat X i ω ∈ (Set.Iic (n : ℝ≥0) ×ˢ (Set.univ : Set ℝ))}.encard < ⊤ := by
    exact_mod_cast hω
  rw [Set.encard_lt_top_iff] at this
  refine this.subset fun i hi => ⟨hi.1, ?_, Set.mem_univ _⟩
  exact hi.2

omit hK hX in
lemma ae_count_zero (hd : IsPoissonPointFamily K X mI μp) {k : ℕ}
    (h0 : mI (prmPiece mI k) = 0) : ∀ᵐ ω ∂μp, K k ω = 0 := by
  have hlaw := (hd.law_count k).map_eq
  rw [h0, ENNReal.toNNReal_zero] at hlaw
  have hone : poissonMeasure 0 {0} = 1 := by
    rw [poissonMeasure_singleton]; simp
  have hc : poissonMeasure 0 ({0} : Set ℕ)ᶜ = 0 :=
    (prob_compl_eq_zero_iff (measurableSet_singleton 0)).mpr hone
  rw [← hlaw, Measure.map_apply (hd.measurable_count k) (measurableSet_singleton 0).compl] at hc
  rw [ae_iff]
  exact hc

omit hK hX in
lemma ae_noTie (hd : IsPoissonPointFamily K X mI μp) :
    ∀ᵐ ω ∂μp, ∀ i j, i ≠ j → ω ∈ actR K i → ω ∈ actR K j →
      (Aat X i ω).1 ≠ (Aat X j ω).1 := by
  rw [ae_all_iff]; intro i; rw [ae_all_iff]; intro j
  by_cases hij : i = j
  · exact Eventually.of_forall fun ω h => absurd hij h
  by_cases h0 : mI (prmPiece mI (Nat.unpair j).1) = 0
  · filter_upwards [ae_count_zero K X hd h0] with ω hω
    intro _ _ hj
    exact absurd hj (by simp [actR, hω])
  have hne : Nat.unpair i ≠ Nat.unpair j := fun h => hij (by
    rw [← Nat.pair_unpair i, ← Nat.pair_unpair j, h])
  have hsplit := hd.indepFun_pointFamily_split (S := Unit) (T := Unit)
    (fun _ => Sum.inr (Nat.unpair i)) (fun _ => Sum.inr (Nat.unpair j))
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ h => hne (Sum.inr_injective h))
  have hind : IndepFun (fun ω => ((Aat X i ω).1 : ℝ)) (fun ω => ((Aat X j ω).1 : ℝ)) μp :=
    hsplit.comp (φ := fun (g : Unit → ℝ≥0 × ℝ) => ((g ()).1 : ℝ))
      (ψ := fun (g : Unit → ℝ≥0 × ℝ) => ((g ()).1 : ℝ))
      (measurable_subtype_coe.comp (measurable_pi_apply ()).fst)
      (measurable_subtype_coe.comp (measurable_pi_apply ()).fst)
  have hmi : Measurable (fun ω => ((Aat X i ω).1 : ℝ)) :=
    measurable_subtype_coe.comp (hd.measurable_point _ _).fst
  have hmj : Measurable (fun ω => ((Aat X j ω).1 : ℝ)) :=
    measurable_subtype_coe.comp (hd.measurable_point _ _).fst
  have hatom : ∀ x : ℝ, (μp.map (fun ω => ((Aat X j ω).1 : ℝ))) {x} = 0 := by
    intro x
    have hS : MeasurableSet {q : ℝ≥0 × ℝ | (q.1 : ℝ) = x} :=
      (measurable_subtype_coe.comp measurable_fst) (measurableSet_singleton x)
    rw [Measure.map_apply hmj (measurableSet_singleton x)]
    have : (fun ω => ((Aat X j ω).1 : ℝ)) ⁻¹' {x}
        = X (Nat.unpair j).1 (Nat.unpair j).2 ⁻¹' {q : ℝ≥0 × ℝ | (q.1 : ℝ) = x} := rfl
    rw [this, ← Measure.map_apply (hd.measurable_point _ _) hS,
      (hd.law_point _ _).map_eq]
    unfold prmPieceLaw
    rw [if_neg h0, Measure.smul_apply, Measure.restrict_apply hS, smul_eq_mul]
    refine le_antisymm ?_ zero_le
    calc _ ≤ (mI (prmPiece mI (Nat.unpair j).1))⁻¹ * mI {q : ℝ≥0 × ℝ | (q.1 : ℝ) = x} :=
          mul_le_mul_right (measure_mono Set.inter_subset_left) _
      _ = 0 := by rw [mI_time_null, mul_zero]
  have htie := Kyprianou.Ch06.independentAtomlessRealFirstArrivalTieNull μp _ _ hmi hmj hind hatom
  rw [ae_iff]
  refine measure_mono_null ?_ htie
  intro ω hω
  simp only [ne_eq, Classical.not_imp, not_not] at hω
  simp only [Set.mem_setOf_eq]
  exact congrArg (fun t : ℝ≥0 => (t : ℝ)) hω.2.2.2

omit hK hX in
lemma ae_good (hd : IsPoissonPointFamily K X mI μp) : ∀ᵐ ω ∂μp, ω ∈ good K X := by
  filter_upwards [ae_noTie K X hd, ae_marks K X hd, ae_finite K X hd] with ω h1 h2 h3
  exact ⟨h1, h2, h3⟩

end AS


open Classical in
/-- the modification of the Poisson random measure vanishing off the good event -/
noncomputable def Mmod (ω : Ωp) : Measure (ℝ≥0 × ℝ) :=
  if ω ∈ good K X then poissonRandomMeasure K X ω else 0

omit hK hX in
lemma Mmod_apply (ω : Ωp) (B : Set (ℝ≥0 × ℝ)) :
    Mmod K X ω B = (good K X).indicator (fun ω => poissonRandomMeasure K X ω B) ω := by
  by_cases h : ω ∈ good K X
  · simp [Mmod, h]
  · simp [Mmod, h]

lemma cnt_N0_eq_Mmod (ω : Ωp) {B : Set (ℝ≥0 × ℝ)} (hB : MeasurableSet B) :
    cnt (N0 K X) ω B = Mmod K X ω B := by
  rw [cnt_N0 K X hK hX ω hB, Mmod_apply]

section V8

variable {μp : Measure Ωp} [IsProbabilityMeasure μp]

omit hK hX in
lemma prm_V8 (hd : IsPoissonPointFamily K X mI μp) :
    Kyprianou.Ch02.IsAbstractPoissonRandomMeasureCh02V8 μp mI (poissonRandomMeasure K X) := by
  have core := Kyprianou.Ch02.pointFamilyFinitePRMCoreCh02V1 μp mI K X hd
  refine ⟨⟨core.1, Kyprianou.Ch02.pointFamilyFiniteCountNatV3 μp mI K X hd, core.2.1,
    Kyprianou.Ch02.pointFamilyInfiniteCountTopV3 μp mI K X hd,
    fun A hA hdisj => Kyprianou.Ch02.pointFamilyCountableCountsIndependentV3 μp mI K X hd A hA hdisj⟩,
    Eventually.of_forall fun ω A hA => prm_nat_or_top K X ω hA⟩

lemma Mmod_V8 (hd : IsPoissonPointFamily K X mI μp) :
    Kyprianou.Ch02.IsAbstractPoissonRandomMeasureCh02V8 μp mI (Mmod K X) := by
  have core := Kyprianou.Ch02.pointFamilyFinitePRMCoreCh02V1 μp mI K X hd
  have hprm : Measurable (poissonRandomMeasure K X) :=
    Measure.measurable_of_measurable_coe _ fun A hA => core.1 A hA
  have hM : Measurable (Mmod K X) := by
    classical
    exact Measurable.ite (measurableSet_good K X hK hX) hprm measurable_const
  refine Kyprianou.Ch06.Bridges.abstractPoissonRandomMeasureAEModificationV2 μp mI _ _
    (prm_V8 K X hd) hM ?_
  filter_upwards [ae_good K X hd] with ω hω
  simp [Mmod, hω]

end V8

end MonotoneMVJump.Compare.CE


