-- Prove2me | solution 1 for EthierKurtz.discrete_martingale_modulus
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:09:41.849327+00:00
-- url     : https://prove2.me/submissions/99e0d6b0-7f10-477d-8b2c-f013a266ccc8

import Mathlib

set_option autoImplicit true
set_option linter.unusedSectionVars false

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped ENNReal NNReal Topology BigOperators

namespace EthierKurtz.DMC

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {G : Filtration ℕ mΩ}

/-- martingale increments are orthogonal to `G j`-measurable weights -/
lemma integral_mul_incr {f : ℕ → Ω → ℝ} (hf : Martingale f G P) (j : ℕ) {H : Ω → ℝ}
    (hH : StronglyMeasurable[G j] H)
    (hint : Integrable (fun ω => H ω * (f (j + 1) ω - f j ω)) P) :
    ∫ ω, H ω * (f (j + 1) ω - f j ω) ∂P = 0 := by
  have hΔ : Integrable (fun ω => f (j + 1) ω - f j ω) P :=
    (hf.integrable (j + 1)).sub (hf.integrable j)
  have h0 : P[fun ω => f (j + 1) ω - f j ω | G j] =ᵐ[P] 0 := by
    have h1 := hf.condExp_ae_eq (Nat.le_succ j)
    have h2 : P[f j | G j] = f j := condExp_of_stronglyMeasurable (G.le j) (hf.1 j)
      (hf.integrable j)
    have h3 := condExp_sub (hf.integrable (j + 1)) (hf.integrable j) (m := G j) (μ := P)
    filter_upwards [h1, h3] with ω h1ω h3ω
    have : (fun ω => f (j + 1) ω - f j ω) = f (j + 1) - f j := rfl
    rw [this, h3ω, Pi.sub_apply, h1ω, h2]
    simp
  have hmul := condExp_mul_of_stronglyMeasurable_left (m := G j) (μ := P) hH hint hΔ
  have e : (fun ω => H ω * (f (j + 1) ω - f j ω)) = H * (fun ω => f (j + 1) ω - f j ω) := rfl
  rw [← integral_condExp (G.le j), e]
  rw [integral_congr_ae hmul]
  rw [integral_congr_ae (h0.mono fun ω hω => by
    show H ω * (P[fun ω => f (j + 1) ω - f j ω | G j]) ω = 0
    rw [hω]; simp)]
  simp

/-- `ℕ`-valued stopping times, given by `{σ ≤ j} ∈ G j` -/
def IsST (G : Filtration ℕ mΩ) (σ : Ω → ℕ) : Prop := ∀ j, MeasurableSet[G j] {ω | σ ω ≤ j}

lemma IsST.measurableSet_eq {σ : Ω → ℕ} (hσ : IsST G σ) (i : ℕ) :
    MeasurableSet[G i] {ω | σ ω = i} := by
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · have : {ω | σ ω = 0} = {ω | σ ω ≤ 0} := by ext ω; simp
    rw [this]; exact hσ 0
  · have : {ω | σ ω = i} = {ω | σ ω ≤ i} \ {ω | σ ω ≤ i - 1} := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_sdiff]; omega
    rw [this]
    exact (hσ i).diff (G.mono (Nat.sub_le i 1) _ (hσ (i - 1)))

lemma IsST.measurableSet_lt {σ : Ω → ℕ} (hσ : IsST G σ) (j : ℕ) :
    MeasurableSet[G j] {ω | j < σ ω} := by
  have : {ω | j < σ ω} = {ω | σ ω ≤ j}ᶜ := by ext ω; simp
  rw [this]; exact (hσ j).compl

/-- value of a process at an `ℕ`-valued time, as a finite sum -/
lemma stopped_eq_sum (f : ℕ → Ω → ℝ) (σ : Ω → ℕ) (M : ℕ) (ω : Ω) (hσ : σ ω ≤ M) :
    f (σ ω) ω = ∑ i ∈ Finset.range (M + 1), ({ω | σ ω = i}.indicator (f i)) ω := by
  rw [Finset.sum_eq_single (σ ω)]
  · simp [Set.indicator]
  · intro b _ hb
    simp only [Set.indicator, Set.mem_ofPred_eq]
    rw [if_neg (Ne.symm hb)]
  · intro h
    exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le hσ)) h

lemma memLp_stopped {f : ℕ → Ω → ℝ} (hf2 : ∀ k, MemLp (f k) 2 P) {σ : Ω → ℕ}
    (hσ : IsST G σ) {M : ℕ} (hσM : ∀ ω, σ ω ≤ M) :
    MemLp (fun ω => f (σ ω) ω) 2 P := by
  have : (fun ω => f (σ ω) ω) = fun ω =>
      ∑ i ∈ Finset.range (M + 1), ({ω | σ ω = i}.indicator (f i)) ω :=
    funext fun ω => stopped_eq_sum f σ M ω (hσM ω)
  rw [this]
  refine memLp_finsetSum _ fun i _ => ?_
  exact (hf2 i).indicator (G.le i _ (hσ.measurableSet_eq i))

lemma integrable_stopped {f : ℕ → Ω → ℝ} (hf : ∀ k, Integrable (f k) P) {σ : Ω → ℕ}
    (hσ : IsST G σ) {M : ℕ} (hσM : ∀ ω, σ ω ≤ M) :
    Integrable (fun ω => f (σ ω) ω) P := by
  have : (fun ω => f (σ ω) ω) = fun ω =>
      ∑ i ∈ Finset.range (M + 1), ({ω | σ ω = i}.indicator (f i)) ω :=
    funext fun ω => stopped_eq_sum f σ M ω (hσM ω)
  rw [this]
  refine integrable_finsetSum _ fun i _ => ?_
  exact (hf i).indicator (G.le i _ (hσ.measurableSet_eq i))

/-- `f σ ⋅ 1{σ ≤ j}` is `G j`-measurable -/
lemma stronglyMeasurable_stopped_le {f : ℕ → Ω → ℝ} (hf : ∀ k, StronglyMeasurable[G k] (f k))
    {σ : Ω → ℕ} (hσ : IsST G σ) (j : ℕ) :
    StronglyMeasurable[G j] ({ω | σ ω ≤ j}.indicator (fun ω => f (σ ω) ω)) := by
  have : {ω | σ ω ≤ j}.indicator (fun ω => f (σ ω) ω) = fun ω =>
      ∑ i ∈ Finset.range (j + 1), ({ω | σ ω = i}.indicator (f i)) ω := by
    funext ω
    by_cases h : σ ω ≤ j
    · rw [Set.indicator_of_mem (by exact h)]
      exact stopped_eq_sum f σ j ω h
    · rw [Set.indicator_of_notMem (by exact h)]
      symm
      refine Finset.sum_eq_zero fun i hi => ?_
      have hi' : i ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      simp only [Set.indicator, Set.mem_ofPred_eq]
      rw [if_neg]
      intro he; exact h (he ▸ hi')
  rw [this]
  refine Finset.stronglyMeasurable_fun_sum _ fun i hi => ?_
  have hi' : i ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  exact ((hf i).mono (G.mono hi')).indicator (G.mono hi' _ (hσ.measurableSet_eq i))


lemma telescope (f : ℕ → Ω → ℝ) (σ ρ : Ω → ℕ) (M : ℕ) (ω : Ω) (h : σ ω ≤ ρ ω)
    (hρ : ρ ω ≤ M) :
    f (ρ ω) ω - f (σ ω) ω = ∑ j ∈ Finset.range M,
      (if σ ω ≤ j ∧ j < ρ ω then f (j + 1) ω - f j ω else 0) := by
  rw [← Finset.sum_filter]
  have : (Finset.range M).filter (fun j => σ ω ≤ j ∧ j < ρ ω) = Finset.Ico (σ ω) (ρ ω) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [this, Finset.sum_Ico_sub (fun j => f j ω) h]

lemma integral_sum_incr {f : ℕ → Ω → ℝ} (hf : Martingale f G P) (H : ℕ → Ω → ℝ)
    (hH : ∀ j, StronglyMeasurable[G j] (H j))
    (hint : ∀ j, Integrable (fun ω => H j ω * (f (j + 1) ω - f j ω)) P) (M : ℕ) :
    ∫ ω, ∑ j ∈ Finset.range M, H j ω * (f (j + 1) ω - f j ω) ∂P = 0 := by
  rw [integral_finsetSum _ fun j _ => hint j]
  exact Finset.sum_eq_zero fun j _ => integral_mul_incr hf j (hH j) (hint j)

lemma measurableSet_between {σ ρ : Ω → ℕ} (hσ : IsST G σ) (hρ : IsST G ρ) (j : ℕ) :
    MeasurableSet[G j] {ω | σ ω ≤ j ∧ j < ρ ω} :=
  (hσ j).inter (hρ.measurableSet_lt j)

/-- optional stopping for bounded `ℕ`-valued stopping times -/
lemma integral_stopped_sub {g : ℕ → Ω → ℝ} (hg : Martingale g G P) {σ ρ : Ω → ℕ}
    (hσ : IsST G σ) (hρ : IsST G ρ) (hσρ : ∀ ω, σ ω ≤ ρ ω) {M : ℕ} (hρM : ∀ ω, ρ ω ≤ M) :
    ∫ ω, (g (ρ ω) ω - g (σ ω) ω) ∂P = 0 := by
  have e : (fun ω => g (ρ ω) ω - g (σ ω) ω) = fun ω => ∑ j ∈ Finset.range M,
      ({ω | σ ω ≤ j ∧ j < ρ ω}.indicator (fun _ => (1:ℝ)) ω) * (g (j + 1) ω - g j ω) := by
    funext ω; rw [telescope g σ ρ M ω (hσρ ω) (hρM ω)]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : σ ω ≤ j ∧ j < ρ ω
    · rw [if_pos h, Set.indicator_of_mem (by exact h)]; ring
    · rw [if_neg h, Set.indicator_of_notMem (by exact h)]; ring
  rw [e]
  refine integral_sum_incr hg _ (fun j => ?_) (fun j => ?_) M
  · exact stronglyMeasurable_const.indicator (measurableSet_between hσ hρ j)
  · have : (fun ω => ({ω | σ ω ≤ j ∧ j < ρ ω}.indicator (fun _ => (1:ℝ)) ω) *
        (g (j + 1) ω - g j ω)) = {ω | σ ω ≤ j ∧ j < ρ ω}.indicator
        (fun ω => g (j + 1) ω - g j ω) := by
      funext ω; by_cases h : σ ω ≤ j ∧ j < ρ ω
      · rw [Set.indicator_of_mem (by exact h), Set.indicator_of_mem (by exact h)]; ring
      · rw [Set.indicator_of_notMem (by exact h), Set.indicator_of_notMem (by exact h)]; ring
    rw [this]
    exact ((hg.integrable (j + 1)).sub (hg.integrable j)).indicator
      (G.le j _ (measurableSet_between hσ hρ j))

lemma integral_cross {f : ℕ → Ω → ℝ} (hf : Martingale f G P) (hf2 : ∀ k, MemLp (f k) 2 P)
    {σ ρ : Ω → ℕ} (hσ : IsST G σ) (hρ : IsST G ρ) (hσρ : ∀ ω, σ ω ≤ ρ ω) {M : ℕ}
    (hρM : ∀ ω, ρ ω ≤ M) :
    ∫ ω, f (σ ω) ω * (f (ρ ω) ω - f (σ ω) ω) ∂P = 0 := by
  set H : ℕ → Ω → ℝ := fun j => {ω | j < ρ ω}.indicator
    ({ω | σ ω ≤ j}.indicator (fun ω => f (σ ω) ω)) with hHdef
  have e : (fun ω => f (σ ω) ω * (f (ρ ω) ω - f (σ ω) ω)) = fun ω => ∑ j ∈ Finset.range M,
      H j ω * (f (j + 1) ω - f j ω) := by
    funext ω; rw [telescope f σ ρ M ω (hσρ ω) (hρM ω), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hHdef, Set.indicator, Set.mem_ofPred_eq]
    by_cases h1 : σ ω ≤ j <;> by_cases h2 : j < ρ ω <;> simp [h1, h2]
  rw [e]
  refine integral_sum_incr hf H (fun j => ?_) (fun j => ?_) M
  · exact (stronglyMeasurable_stopped_le (fun k => (hf.1 k)) hσ j).indicator
      (hρ.measurableSet_lt j)
  · have hσM : ∀ ω, σ ω ≤ M := fun ω => (hσρ ω).trans (hρM ω)
    have h1 : MemLp (H j) 2 P :=
      ((memLp_stopped hf2 hσ hσM).indicator (G.le j _ (hσ j))).indicator
        (G.le j _ (hρ.measurableSet_lt j))
    exact h1.integrable_mul ((hf2 (j + 1)).sub (hf2 j))

/-- `E[(f_ρ - f_σ)^2] = E[a_ρ - a_σ]` when `f^2 - a` is a martingale -/
lemma integral_sq_incr {f a : ℕ → Ω → ℝ} (hf : Martingale f G P) (hf2 : ∀ k, MemLp (f k) 2 P)
    (hg : Martingale (fun k ω => f k ω ^ 2 - a k ω) G P)
    {σ ρ : Ω → ℕ} (hσ : IsST G σ) (hρ : IsST G ρ) (hσρ : ∀ ω, σ ω ≤ ρ ω) {M : ℕ}
    (hρM : ∀ ω, ρ ω ≤ M) :
    ∫ ω, (f (ρ ω) ω - f (σ ω) ω) ^ 2 ∂P = ∫ ω, (a (ρ ω) ω - a (σ ω) ω) ∂P := by
  have hσM : ∀ ω, σ ω ≤ M := fun ω => (hσρ ω).trans (hρM ω)
  have hc := integral_cross hf hf2 hσ hρ hσρ hρM
  have hs := integral_stopped_sub hg hσ hρ hσρ hρM
  have hfσ := memLp_stopped hf2 hσ hσM
  have hfρ := memLp_stopped hf2 hρ hρM
  have ha : ∀ k, Integrable (a k) P := fun k => by
    have := ((hf2 k).integrable_sq).sub (hg.integrable k)
    refine this.congr (Filter.Eventually.of_forall fun ω => ?_)
    simp
  have haσ := integrable_stopped ha hσ hσM
  have haρ := integrable_stopped ha hρ hρM
  have i1 : Integrable (fun ω => f (σ ω) ω * (f (ρ ω) ω - f (σ ω) ω)) P :=
    hfσ.integrable_mul (hfρ.sub hfσ)
  have i2 : Integrable (fun ω => f (ρ ω) ω ^ 2 - a (ρ ω) ω - (f (σ ω) ω ^ 2 - a (σ ω) ω)) P :=
    ((hfρ.integrable_sq.sub haρ).sub (hfσ.integrable_sq.sub haσ))
  have e : (fun ω => (f (ρ ω) ω - f (σ ω) ω) ^ 2) = fun ω =>
      (f (ρ ω) ω ^ 2 - a (ρ ω) ω - (f (σ ω) ω ^ 2 - a (σ ω) ω)) +
      (a (ρ ω) ω - a (σ ω) ω) - 2 * (f (σ ω) ω * (f (ρ ω) ω - f (σ ω) ω)) := by
    funext ω; ring
  rw [e, integral_sub ?_ ?_, integral_add ?_ ?_, integral_const_mul, hc, hs]
  · ring
  · exact i2
  · exact haρ.sub haσ
  · exact i2.add (haρ.sub haσ)
  · exact i1.const_mul 2


section crossing
variable (f : ℕ → Ω → ℝ) (ε : ℝ) (M : ℕ)

open Classical in
/-- first time after `s` (and at most `M`) at which `f` has moved by `ε` from `f s`;
`M + 1` if there is none -/
noncomputable def nxt (s : ℕ) (ω : Ω) : ℕ :=
  if h : ∃ j, s < j ∧ j ≤ M ∧ ε ≤ |f j ω - f s ω| then Nat.find h else M + 1

/-- successive `ε`-crossing times -/
noncomputable def zeta : ℕ → Ω → ℕ
  | 0 => fun _ => 0
  | k + 1 => fun ω => nxt f ε M (zeta k ω) ω

variable {f ε M}

lemma nxt_le (s : ℕ) (ω : Ω) : nxt f ε M s ω ≤ M + 1 := by
  classical
  unfold nxt; split_ifs with h
  · exact (Nat.find_spec h).2.1.trans (Nat.le_succ M)
  · exact le_rfl

lemma lt_nxt {s : ℕ} (ω : Ω) (hs : s ≤ M) : s < nxt f ε M s ω := by
  classical
  unfold nxt; split_ifs with h
  · exact (Nat.find_spec h).1
  · omega

lemma le_nxt {s : ℕ} (ω : Ω) (hs : s ≤ M + 1) : s ≤ nxt f ε M s ω := by
  rcases Nat.lt_or_ge M s with h | h
  · have : s = M + 1 := by omega
    subst this
    classical
    unfold nxt; split_ifs with h'
    · obtain ⟨j, hj1, hj2, -⟩ := h'; omega
    · exact le_rfl
  · exact (lt_nxt ω h).le

lemma nxt_spec {s : ℕ} (ω : Ω) (h : nxt f ε M s ω ≤ M) :
    s < nxt f ε M s ω ∧ ε ≤ |f (nxt f ε M s ω) ω - f s ω| := by
  classical
  unfold nxt at h ⊢; split_ifs at h ⊢ with h'
  · exact ⟨(Nat.find_spec h').1, (Nat.find_spec h').2.2⟩
  · omega

lemma nxt_min {s t : ℕ} (ω : Ω) (hε : 0 < ε) (hst : s ≤ t) (ht : t < nxt f ε M s ω)
    (htM : t ≤ M) : |f t ω - f s ω| < ε := by
  classical
  rcases hst.eq_or_lt with rfl | hst
  · simpa using hε
  unfold nxt at ht; split_ifs at ht with h
  · have := Nat.find_min h ht
    push Not at this
    exact this hst htM
  · push Not at h
    exact h t hst htM

lemma nxt_le_iff {s j : ℕ} (ω : Ω) (hj : j ≤ M) :
    nxt f ε M s ω ≤ j ↔ ∃ i, s < i ∧ i ≤ j ∧ ε ≤ |f i ω - f s ω| := by
  classical
  constructor
  · intro h
    obtain ⟨h1, h2⟩ := nxt_spec ω (h.trans hj)
    exact ⟨_, h1, h, h2⟩
  · rintro ⟨i, h1, h2, h3⟩
    have hex : ∃ j, s < j ∧ j ≤ M ∧ ε ≤ |f j ω - f s ω| := ⟨i, h1, h2.trans hj, h3⟩
    unfold nxt; rw [dif_pos hex]
    exact (Nat.find_le ⟨h1, h2.trans hj, h3⟩).trans h2

lemma zeta_succ (k : ℕ) (ω : Ω) : zeta f ε M (k + 1) ω = nxt f ε M (zeta f ε M k ω) ω := rfl

lemma zeta_le (k : ℕ) (ω : Ω) : zeta f ε M k ω ≤ M + 1 := by
  cases k with
  | zero => simp [zeta]
  | succ k => exact nxt_le _ _

lemma zeta_le_succ (k : ℕ) (ω : Ω) : zeta f ε M k ω ≤ zeta f ε M (k + 1) ω :=
  le_nxt ω (zeta_le k ω)

lemma zeta_mono (ω : Ω) : Monotone (fun k => zeta f ε M k ω) :=
  monotone_nat_of_le_succ fun k => zeta_le_succ k ω

lemma zeta_lt_succ {k : ℕ} {ω : Ω} (h : zeta f ε M k ω ≤ M) :
    zeta f ε M k ω < zeta f ε M (k + 1) ω := lt_nxt ω h

lemma min_le_zeta (k : ℕ) (ω : Ω) : min k (M + 1) ≤ zeta f ε M k ω := by
  induction k with
  | zero => simp
  | succ k ih =>
    rcases Nat.lt_or_ge M (zeta f ε M k ω) with h | h
    · have := zeta_le_succ k ω (f := f) (ε := ε) (M := M); omega
    · have := zeta_lt_succ h; omega

lemma isST_zeta (hf : ∀ k, Measurable[G k] (f k)) (k : ℕ) : IsST G (zeta f ε M k) := by
  induction k with
  | zero => intro j; simp [zeta]
  | succ k ih =>
    intro j
    rcases Nat.lt_or_ge M j with hj | hj
    · have : {ω | zeta f ε M (k + 1) ω ≤ j} = Set.univ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
        exact (zeta_le _ ω).trans hj
      rw [this]; exact MeasurableSet.univ
    have e : {ω | zeta f ε M (k + 1) ω ≤ j} = ⋃ s : ℕ, ⋃ i : ℕ,
        ({ω | zeta f ε M k ω = s} ∩ {ω | s < i ∧ i ≤ j ∧ ε ≤ |f i ω - f s ω|}) := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, zeta_succ,
        nxt_le_iff ω hj]
      constructor
      · rintro ⟨i, h⟩; exact ⟨_, i, rfl, h⟩
      · rintro ⟨s, i, rfl, h⟩; exact ⟨i, h⟩
    rw [e]
    refine MeasurableSet.iUnion fun s => MeasurableSet.iUnion fun i => ?_
    by_cases h : s < i ∧ i ≤ j
    · have hsj : s ≤ j := by omega
      refine (G.mono hsj _ (ih.measurableSet_eq s)).inter ?_
      have hfi : Measurable[G j] (f i) := (hf i).mono (G.mono h.2) le_rfl
      have hfs : Measurable[G j] (f s) := (hf s).mono (G.mono hsj) le_rfl
      have : {ω | s < i ∧ i ≤ j ∧ ε ≤ |f i ω - f s ω|} = {ω | ε ≤ |f i ω - f s ω|} := by
        ext ω; simp [h]
      rw [this]
      exact measurableSet_le measurable_const (continuous_abs.measurable.comp (hfi.sub hfs))
    · have : {ω | s < i ∧ i ≤ j ∧ ε ≤ |f i ω - f s ω|} = ∅ := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro h'; exact h ⟨h'.1, h'.2.1⟩
      rw [this, Set.inter_empty]; exact @MeasurableSet.empty _ (G j)

/-- deterministic core: a `4ε`-oscillation within `L` steps forces two consecutive
crossings within `L` steps, unless some increment is at least `ε` -/
lemma bad_imp (hε : 0 < ε) {L : ℕ} {ω : Ω} {i j : ℕ} (hij : i ≤ j) (hjM : j ≤ M)
    (hjL : j ≤ i + L) (h4 : 4 * ε ≤ |f j ω - f i ω|)
    (hjump : ∀ k < M, |f (k + 1) ω - f k ω| < ε) :
    ∃ k, zeta f ε M (k + 1) ω ≤ M ∧ zeta f ε M (k + 1) ω ≤ zeta f ε M k ω + L := by
  classical
  -- block index of a time `t ≤ M`
  have hex : ∀ t, t ≤ M → ∃ p, t < zeta f ε M (p + 1) ω := fun t ht =>
    ⟨M + 1, by have := min_le_zeta (M + 1 + 1) ω (f := f) (ε := ε) (M := M); omega⟩
  have hblock : ∀ t (ht : t ≤ M), zeta f ε M (Nat.find (hex t ht)) ω ≤ t ∧
      t < zeta f ε M (Nat.find (hex t ht) + 1) ω := by
    intro t ht
    refine ⟨?_, Nat.find_spec (hex t ht)⟩
    rcases Nat.eq_zero_or_pos (Nat.find (hex t ht)) with h0 | hpos
    · rw [h0]; simp [zeta]
    · have := Nat.find_min (hex t ht) (Nat.sub_lt hpos Nat.one_pos)
      rw [Nat.sub_add_cancel hpos] at this
      omega
  have hclose : ∀ t (ht : t ≤ M), |f t ω - f (zeta f ε M (Nat.find (hex t ht)) ω) ω| < ε := by
    intro t ht
    obtain ⟨h1, h2⟩ := hblock t ht
    exact nxt_min ω hε h1 h2 ht
  set p := Nat.find (hex i (hij.trans hjM)) with hp
  set q := Nat.find (hex j hjM) with hq
  obtain ⟨hp1, hp2⟩ := hblock i (hij.trans hjM)
  obtain ⟨hq1, hq2⟩ := hblock j hjM
  have hci := hclose i (hij.trans hjM)
  have hcj := hclose j hjM
  rw [← hp] at hp1 hp2 hci
  rw [← hq] at hq1 hq2 hcj
  have hpq : p ≤ q := by
    by_contra h
    push Not at h
    have := zeta_mono (f := f) (ε := ε) (M := M) ω (show q + 1 ≤ p from h)
    simp only at this
    omega
  rcases hpq.eq_or_lt with hpq | hpq
  · rw [← hpq] at hcj
    have : |f j ω - f i ω| < 2 * ε := by
      calc |f j ω - f i ω| = |(f j ω - f (zeta f ε M p ω) ω) -
            (f i ω - f (zeta f ε M p ω) ω)| := by ring_nf
        _ ≤ |f j ω - f (zeta f ε M p ω) ω| + |f i ω - f (zeta f ε M p ω) ω| := abs_sub _ _
        _ < 2 * ε := by linarith
    linarith
  rcases (Nat.succ_le_of_lt hpq).eq_or_lt with hpq' | hpq'
  · -- `q = p + 1`
    rw [← hpq'] at hcj hq1
    set z1 := zeta f ε M (p + 1) ω
    set z0 := zeta f ε M p ω
    have hz : z0 < z1 := by omega
    have hz1M : z1 ≤ M := hq1.trans hjM
    have ht1 : |f (z1 - 1) ω - f z0 ω| < ε :=
      nxt_min ω hε (by omega) (by rw [← zeta_succ]; omega) (by omega)
    have ht2 : |f (z1 - 1 + 1) ω - f (z1 - 1) ω| < ε := hjump (z1 - 1) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ z1)] at ht2
    have : |f j ω - f i ω| < 4 * ε := by
      calc |f j ω - f i ω| = |(f j ω - f z1 ω) + (f z1 ω - f (z1 - 1) ω) +
            (f (z1 - 1) ω - f z0 ω) - (f i ω - f z0 ω)| := by ring_nf
        _ ≤ |f j ω - f z1 ω| + |f z1 ω - f (z1 - 1) ω| + |f (z1 - 1) ω - f z0 ω| +
            |f i ω - f z0 ω| := by
          refine (abs_sub _ _).trans ?_
          gcongr
          exact (abs_add_le _ _).trans (by gcongr; exact abs_add_le _ _)
        _ < 4 * ε := by linarith
    linarith
  · -- `q ≥ p + 2`
    refine ⟨p + 1, ?_, ?_⟩
    · have := zeta_mono (f := f) (ε := ε) (M := M) ω (show p + 1 + 1 ≤ q by omega)
      simp only at this; omega
    · have := zeta_mono (f := f) (ε := ε) (M := M) ω (show p + 1 + 1 ≤ q by omega)
      simp only at this; omega

end crossing


lemma IsST.minST {σ ρ : Ω → ℕ} (hσ : IsST G σ) (hρ : IsST G ρ) :
    IsST G (fun ω => min (σ ω) (ρ ω)) := by
  intro j
  have : {ω | min (σ ω) (ρ ω) ≤ j} = {ω | σ ω ≤ j} ∪ {ω | ρ ω ≤ j} := by
    ext ω; simp
  rw [this]; exact (hσ j).union (hρ j)

lemma IsST.add_const {σ : Ω → ℕ} (hσ : IsST G σ) (L : ℕ) : IsST G (fun ω => σ ω + L) := by
  intro j
  by_cases h : L ≤ j
  · have : {ω | σ ω + L ≤ j} = {ω | σ ω ≤ j - L} := by ext ω; simp only [Set.mem_ofPred_eq]; omega
    rw [this]; exact G.mono (Nat.sub_le j L) _ (hσ (j - L))
  · have : {ω | σ ω + L ≤ j} = ∅ := by ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]; omega
    rw [this]; exact @MeasurableSet.empty _ (G j)

lemma isST_const (n : ℕ) : IsST G (fun _ : Ω => n) := by
  intro j
  by_cases h : n ≤ j
  · simp [h]
  · simp [h]

/-- expectation bound for the increments of `a` -/
lemma integral_incr_le {a : ℕ → Ω → ℝ} (ha : ∀ k, Integrable (a k) P) {c : ℝ} (hc : 0 ≤ c)
    {κ : Ω → ℝ≥0∞} (hκ : ∫⁻ ω, κ ω ∂P ≠ ∞)
    (hbound : ∀ ω (i j : ℕ), i ≤ j →
      ENNReal.ofReal (a j ω - a i ω) ≤ ENNReal.ofReal (c * ((j : ℝ) - i)) + κ ω)
    {σ ρ : Ω → ℕ} (hσ : IsST G σ) (hρ : IsST G ρ) (hσρ : ∀ ω, σ ω ≤ ρ ω) {B : ℕ}
    (hρB : ∀ ω, ρ ω ≤ B) {D : ℕ} (hD : ∀ ω, ρ ω ≤ σ ω + D) :
    ∫ ω, (a (ρ ω) ω - a (σ ω) ω) ∂P ≤ c * D + (∫⁻ ω, κ ω ∂P).toReal := by
  have hσB : ∀ ω, σ ω ≤ B := fun ω => (hσρ ω).trans (hρB ω)
  have hint : Integrable (fun ω => a (ρ ω) ω - a (σ ω) ω) P :=
    (integrable_stopped ha hρ hρB).sub (integrable_stopped ha hσ hσB)
  rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hint]
  have h1 : ∫⁻ ω, ENNReal.ofReal (a (ρ ω) ω - a (σ ω) ω) ∂P ≤
      ENNReal.ofReal (c * D) + ∫⁻ ω, κ ω ∂P := by
    calc ∫⁻ ω, ENNReal.ofReal (a (ρ ω) ω - a (σ ω) ω) ∂P
        ≤ ∫⁻ ω, (ENNReal.ofReal (c * D) + κ ω) ∂P := by
          refine lintegral_mono fun ω => (hbound ω _ _ (hσρ ω)).trans ?_
          gcongr
          have : (ρ ω : ℝ) ≤ σ ω + D := by exact_mod_cast hD ω
          linarith
      _ = ENNReal.ofReal (c * D) + ∫⁻ ω, κ ω ∂P := by
          rw [lintegral_add_left measurable_const]; simp
  have h2 : (∫⁻ ω, ENNReal.ofReal (a (ρ ω) ω - a (σ ω) ω) ∂P).toReal ≤
      c * D + (∫⁻ ω, κ ω ∂P).toReal := by
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.ofReal_ne_top, hκ⟩) h1
    rwa [ENNReal.toReal_add ENNReal.ofReal_ne_top hκ,
      ENNReal.toReal_ofReal (mul_nonneg hc (Nat.cast_nonneg D))] at this
  linarith [ENNReal.toReal_nonneg (a := ∫⁻ ω, ENNReal.ofReal (-(a (ρ ω) ω - a (σ ω) ω)) ∂P)]

theorem discrete_martingale_modulus (f a : ℕ → Ω → ℝ) (hf : Martingale f G P)
    (hf2 : ∀ k, MemLp (f k) 2 P) (hg : Martingale (fun k ω => f k ω ^ 2 - a k ω) G P)
    (c : ℝ) (hc : 0 ≤ c) (κ : Ω → ℝ≥0∞) (hκ : ∫⁻ ω, κ ω ∂P ≠ ∞)
    (hbound : ∀ ω (i j : ℕ), i ≤ j →
      ENNReal.ofReal (a j ω - a i ω) ≤ ENNReal.ofReal (c * ((j : ℝ) - i)) + κ ω)
    (M L K : ℕ) (hK : 0 < K) (ε : ℝ) (hε : 0 < ε) :
    P.real {ω | ∃ i j : ℕ, i ≤ j ∧ j ≤ M ∧ j ≤ i + L ∧ 4 * ε ≤ |f j ω - f i ω|} ≤
      P.real {ω | ∃ k < M, ε ≤ |f (k + 1) ω - f k ω|} +
      (c * (M + 1) + (∫⁻ ω, κ ω ∂P).toReal) / (K * ε ^ 2) +
      K * (c * L + (∫⁻ ω, κ ω ∂P).toReal) / ε ^ 2 := by
  classical
  set κ0 := (∫⁻ ω, κ ω ∂P).toReal with hκ0
  have hfm : ∀ k, Measurable[G k] (f k) := fun k => (hf.1 k).measurable
  have ha : ∀ k, Integrable (a k) P := fun k => by
    have := ((hf2 k).integrable_sq).sub (hg.integrable k)
    refine this.congr (Filter.Eventually.of_forall fun ω => ?_)
    simp
  set ζ := zeta f ε M with hζ
  have hζST : ∀ k, IsST G (ζ k) := fun k => isST_zeta hfm k
  have hζle : ∀ k ω, ζ k ω ≤ M + 1 := fun k ω => zeta_le k ω
  have hε2 : 0 < ε ^ 2 := by positivity
  -- many crossings are unlikely
  set S : Ω → ℝ := fun ω => ∑ k ∈ Finset.range K, (f (ζ (k + 1) ω) ω - f (ζ k ω) ω) ^ 2
  have hint2 : ∀ k, Integrable (fun ω => (f (ζ (k + 1) ω) ω - f (ζ k ω) ω) ^ 2) P := fun k =>
    ((memLp_stopped hf2 (hζST (k + 1)) (hζle (k + 1))).sub
      (memLp_stopped hf2 (hζST k) (hζle k))).integrable_sq
  have hinta : ∀ k, Integrable (fun ω => a (ζ (k + 1) ω) ω - a (ζ k ω) ω) P := fun k =>
    (integrable_stopped ha (hζST (k + 1)) (hζle (k + 1))).sub
      (integrable_stopped ha (hζST k) (hζle k))
  have hSint : Integrable S P := integrable_finsetSum _ fun k _ => hint2 k
  have hS : ∫ ω, S ω ∂P ≤ c * (M + 1) + κ0 := by
    have e1 : ∫ ω, S ω ∂P = ∫ ω, (a (ζ K ω) ω - a (ζ 0 ω) ω) ∂P := by
      simp only [S]
      rw [integral_finsetSum _ fun k _ => hint2 k]
      rw [Finset.sum_congr rfl fun k _ => integral_sq_incr hf hf2 hg (hζST k) (hζST (k + 1))
        (fun ω => zeta_le_succ k ω) (hζle (k + 1))]
      rw [← integral_finsetSum _ fun k _ => hinta k]
      congr 1; funext ω
      exact Finset.sum_range_sub (fun k => a (ζ k ω) ω) K
    rw [e1]
    have := integral_incr_le ha hc hκ hbound (hζST 0) (hζST K)
      (fun ω => zeta_mono ω (Nat.zero_le K)) (hζle K) (D := M + 1)
      (fun ω => by have := hζle K ω; show ζ K ω ≤ 0 + (M + 1); omega)
    simpa using this
  have hcount : P.real {ω | ζ K ω ≤ M} ≤ (c * (M + 1) + κ0) / (K * ε ^ 2) := by
    have hsub : {ω | ζ K ω ≤ M} ⊆ {ω | K * ε ^ 2 ≤ S ω} := by
      intro ω hω
      simp only [Set.mem_ofPred_eq] at hω ⊢
      have : ∀ k ∈ Finset.range K, ε ^ 2 ≤ (f (ζ (k + 1) ω) ω - f (ζ k ω) ω) ^ 2 := by
        intro k hk
        have hk' : ζ (k + 1) ω ≤ M :=
          (zeta_mono ω (Nat.succ_le_of_lt (Finset.mem_range.1 hk))).trans hω
        have := (nxt_spec (f := f) (ε := ε) (M := M) ω hk').2
        rw [← sq_abs (f (ζ (k + 1) ω) ω - f (ζ k ω) ω)]
        exact pow_le_pow_left₀ hε.le this 2
      have := Finset.card_nsmul_le_sum _ _ _ this
      simpa [nsmul_eq_mul] using this
    have hS0 : 0 ≤ᵐ[P] S := Filter.Eventually.of_forall fun ω =>
      Finset.sum_nonneg fun k _ => sq_nonneg _
    have hm := mul_meas_ge_le_integral_of_nonneg hS0 hSint (K * ε ^ 2)
    have hKε : 0 < (K : ℝ) * ε ^ 2 := by positivity
    rw [le_div_iff₀ hKε]
    calc P.real {ω | ζ K ω ≤ M} * (K * ε ^ 2) ≤ P.real {ω | K * ε ^ 2 ≤ S ω} * (K * ε ^ 2) :=
          mul_le_mul_of_nonneg_right (measureReal_mono hsub) hKε.le
      _ ≤ c * (M + 1) + κ0 := by linarith
  -- a fixed short crossing is unlikely
  have hshort : ∀ k, P.real {ω | ζ (k + 1) ω ≤ M ∧ ζ (k + 1) ω ≤ ζ k ω + L} ≤
      (c * L + κ0) / ε ^ 2 := by
    intro k
    set ρ : Ω → ℕ := fun ω => min (ζ (k + 1) ω) (ζ k ω + L)
    have hρST : IsST G ρ := (hζST (k + 1)).minST ((hζST k).add_const L)
    have hρle : ∀ ω, ρ ω ≤ M + 1 := fun ω => (min_le_left _ _).trans (hζle (k + 1) ω)
    have hζρ : ∀ ω, ζ k ω ≤ ρ ω := fun ω => le_min (zeta_le_succ k ω) (Nat.le_add_right _ _)
    have hsub : {ω | ζ (k + 1) ω ≤ M ∧ ζ (k + 1) ω ≤ ζ k ω + L} ⊆
        {ω | ε ^ 2 ≤ (f (ρ ω) ω - f (ζ k ω) ω) ^ 2} := by
      intro ω ⟨h1, h2⟩
      simp only [Set.mem_ofPred_eq]
      have hρω : ρ ω = ζ (k + 1) ω := min_eq_left h2
      rw [hρω, ← sq_abs (f (ζ (k + 1) ω) ω - f (ζ k ω) ω)]
      exact pow_le_pow_left₀ hε.le (nxt_spec (f := f) (ε := ε) (M := M) ω h1).2 2
    have hint : Integrable (fun ω => (f (ρ ω) ω - f (ζ k ω) ω) ^ 2) P :=
      ((memLp_stopped hf2 hρST hρle).sub (memLp_stopped hf2 (hζST k) (hζle k))).integrable_sq
    have hm := mul_meas_ge_le_integral_of_nonneg
      (Filter.Eventually.of_forall fun ω => sq_nonneg _) hint (ε ^ 2)
    rw [integral_sq_incr hf hf2 hg (hζST k) hρST hζρ hρle] at hm
    have hb := integral_incr_le ha hc hκ hbound (hζST k) hρST hζρ hρle (D := L)
      (fun ω => min_le_right _ _)
    rw [le_div_iff₀ hε2]
    calc _ ≤ P.real {ω | ε ^ 2 ≤ (f (ρ ω) ω - f (ζ k ω) ω) ^ 2} * ε ^ 2 :=
          mul_le_mul_of_nonneg_right (measureReal_mono hsub) hε2.le
      _ ≤ c * L + κ0 := by linarith
  -- union bound
  have hsub : {ω | ∃ i j : ℕ, i ≤ j ∧ j ≤ M ∧ j ≤ i + L ∧ 4 * ε ≤ |f j ω - f i ω|} ⊆
      ({ω | ∃ k < M, ε ≤ |f (k + 1) ω - f k ω|} ∪ {ω | ζ K ω ≤ M}) ∪
        ⋃ k ∈ Finset.range K, {ω | ζ (k + 1) ω ≤ M ∧ ζ (k + 1) ω ≤ ζ k ω + L} := by
    rintro ω ⟨i, j, hij, hjM, hjL, h4⟩
    by_cases hj : ∃ k < M, ε ≤ |f (k + 1) ω - f k ω|
    · exact Or.inl (Or.inl hj)
    push Not at hj
    obtain ⟨k, hk1, hk2⟩ := bad_imp hε hij hjM hjL h4 hj
    by_cases hkK : k < K
    · refine Or.inr ?_
      simp only [Set.mem_iUnion, Finset.mem_range]
      exact ⟨k, hkK, hk1, hk2⟩
    · refine Or.inl (Or.inr ?_)
      simp only [Set.mem_ofPred_eq]
      exact (zeta_mono ω (by omega : K ≤ k + 1)).trans hk1
  calc _ ≤ _ := measureReal_mono (μ := P) hsub
    _ ≤ (P.real {ω | ∃ k < M, ε ≤ |f (k + 1) ω - f k ω|} + P.real {ω | ζ K ω ≤ M}) +
          ∑ k ∈ Finset.range K, P.real {ω | ζ (k + 1) ω ≤ M ∧ ζ (k + 1) ω ≤ ζ k ω + L} :=
        (measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _)
          (measureReal_biUnion_finset_le _ _))
    _ ≤ (P.real {ω | ∃ k < M, ε ≤ |f (k + 1) ω - f k ω|} + (c * (M + 1) + κ0) / (K * ε ^ 2)) +
          ∑ k ∈ Finset.range K, (c * L + κ0) / ε ^ 2 := by
        gcongr with k
        exact hshort k
    _ = _ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

end EthierKurtz.DMC

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (G : Filtration ℕ mΩ)
    (f a : ℕ → Ω → ℝ) (hf : Martingale f G P)
    (hf2 : ∀ k, MemLp (f k) 2 P) (hg : Martingale (fun k ω => f k ω ^ 2 - a k ω) G P)
    (c : ℝ) (hc : 0 ≤ c) (κ : Ω → ℝ≥0∞) (hκ : ∫⁻ ω, κ ω ∂P ≠ ∞)
    (hbound : ∀ ω (i j : ℕ), i ≤ j →
      ENNReal.ofReal (a j ω - a i ω) ≤ ENNReal.ofReal (c * ((j : ℝ) - i)) + κ ω)
    (M L K : ℕ) (hK : 0 < K) (ε : ℝ) (hε : 0 < ε) :
    P.real {ω | ∃ i j : ℕ, i ≤ j ∧ j ≤ M ∧ j ≤ i + L ∧ 4 * ε ≤ |f j ω - f i ω|} ≤
      P.real {ω | ∃ k < M, ε ≤ |f (k + 1) ω - f k ω|} +
      (c * (M + 1) + (∫⁻ ω, κ ω ∂P).toReal) / (K * ε ^ 2) +
      K * (c * L + (∫⁻ ω, κ ω ∂P).toReal) / ε ^ 2 := by
  exact EthierKurtz.DMC.discrete_martingale_modulus f a hf hf2 hg c hc κ hκ hbound M L K hK ε hε
