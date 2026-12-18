-- Prove2me | solution 1 for FourierRankQLB.lemma_4_8
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T07:43:36.548105+00:00
-- url     : https://prove2.me/submissions/ba2b3669-9f25-4c6f-af91-d4d31c37a7f0
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_92.hex_a8.Def_FourierRankQLB_predictorSuccess
import Definitions.hex_29.hex_a6.Def_FourierRankQLB_Zstat
import Definitions.hex_78.hex_f5.Def_FourierRankQLB_signObj
import Theorems.hex_33.hex_7a.Thm_FourierRankQLB_lemma_4_7

open MeasureTheory ProbabilityTheory Filter Finset Matrix
open scoped Topology

open FourierRankQLB

namespace L48Aux

/-! ### The median as a counting condition -/

lemma card_le62 : (univ.filter fun j : Fin 125 => j.val ≤ 62).card = 63 := by decide

lemma card_ge62 : (univ.filter fun j : Fin 125 => 62 ≤ j.val).card = 63 := by decide

lemma median_le_iff (z : Fin 125 → ℝ) (c : ℝ) :
    median125 z ≤ c ↔ 63 ≤ (univ.filter fun i => z i ≤ c).card := by
  set σ := Tuple.sort z with hσ
  have hmono : Monotone (z ∘ σ) := Tuple.monotone_sort z
  unfold median125
  rw [← hσ]
  constructor
  · intro hc
    have hsub : (univ.filter fun j : Fin 125 => j.val ≤ 62).map σ.toEmbedding ⊆
        univ.filter fun i => z i ≤ c := by
      intro i hi
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      obtain ⟨j, hj, rfl⟩ := hi
      have : (z ∘ σ) j ≤ (z ∘ σ) ⟨62, by norm_num⟩ := hmono (by simpa [Fin.le_def] using hj)
      simp only [Function.comp_apply, Equiv.toEmbedding_apply] at this ⊢
      linarith
    have := Finset.card_le_card hsub
    rwa [Finset.card_map, card_le62] at this
  · intro hcard
    by_contra hc
    push Not at hc
    have hsub : (univ.filter fun j : Fin 125 => 62 ≤ j.val).map σ.toEmbedding ⊆
        univ.filter fun i => ¬ z i ≤ c := by
      intro i hi
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      obtain ⟨j, hj, rfl⟩ := hi
      have : (z ∘ σ) ⟨62, by norm_num⟩ ≤ (z ∘ σ) j := hmono (by simpa [Fin.le_def] using hj)
      simp only [Function.comp_apply, Equiv.toEmbedding_apply] at this ⊢
      linarith
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_map, card_ge62] at h1
    have h2 := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin 125)))
      (fun i => z i ≤ c)
    rw [Finset.card_univ, Fintype.card_fin] at h2
    omega

/-- the event "at least 63 coordinates are at most `c`" -/
def Ev (c : ℝ) : Set (Fin 125 → ℝ) := {z | 63 ≤ (univ.filter fun i => z i ≤ c).card}

lemma predictorOutput_eq_one_iff (z : Fin 125 → ℝ) : predictorOutput z = 1 ↔ z ∈ Ev (9 / 16) := by
  unfold predictorOutput Ev
  rw [Set.mem_setOf_eq, ← median_le_iff]
  split_ifs with h
  · constructor
    · intro h'; norm_num at h'
    · intro h'; linarith
  · constructor
    · intro _; linarith
    · intro _; rfl

lemma predictorOutput_eq_neg_one_iff (z : Fin 125 → ℝ) :
    predictorOutput z = -1 ↔ z ∉ Ev (9 / 16) := by
  unfold predictorOutput Ev
  rw [Set.mem_setOf_eq, ← median_le_iff]
  split_ifs with h
  · constructor
    · intro _; linarith
    · intro _; rfl
  · constructor
    · intro h'; norm_num at h'
    · intro h'; exfalso; exact h' (le_of_not_gt h)

/-! ### The binomial tail polynomial -/

/-- `S a = P[Bin(125, a) ≥ 63]`, written as a sum over subsets -/
noncomputable def S (a : ℝ) : ℝ :=
  ∑ T ∈ (univ : Finset (Finset (Fin 125))).filter (fun T => 63 ≤ T.card),
    a ^ T.card * (1 - a) ^ (125 - T.card)

attribute [irreducible] S

lemma S_le (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) : S a ≤ (1 + a) ^ 125 / 2 ^ 63 := by
  unfold S
  have hterm : ∀ T : Finset (Fin 125), 63 ≤ T.card →
      a ^ T.card * (1 - a) ^ (125 - T.card) ≤
        (2 * a) ^ T.card * (1 - a) ^ (125 - T.card) / 2 ^ 63 := by
    intro T hT
    rw [mul_pow, le_div_iff₀ (by positivity)]
    have h2 : (2 : ℝ) ^ 63 ≤ 2 ^ T.card := pow_le_pow_right₀ (by norm_num) hT
    have h3 : 0 ≤ a ^ T.card * (1 - a) ^ (125 - T.card) := by
      have : 0 ≤ 1 - a := by linarith
      positivity
    nlinarith
  calc _ ≤ ∑ T ∈ (univ : Finset (Finset (Fin 125))).filter (fun T => 63 ≤ T.card),
        (2 * a) ^ T.card * (1 - a) ^ (125 - T.card) / 2 ^ 63 :=
        Finset.sum_le_sum fun T hT => hterm T (Finset.mem_filter.1 hT).2
    _ ≤ ∑ T : Finset (Fin 125), (2 * a) ^ T.card * (1 - a) ^ (125 - T.card) / 2 ^ 63 := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro T _ _
        have : 0 ≤ 1 - a := by linarith
        positivity
    _ = (1 + a) ^ 125 / 2 ^ 63 := by
        have hsum : ∑ T : Finset (Fin 125), (2 * a) ^ T.card * (1 - a) ^ (125 - T.card) =
            (1 + a) ^ 125 := by
          have h := Finset.sum_pow_mul_eq_add_pow (2 * a) (1 - a) (univ : Finset (Fin 125))
          rw [Finset.powerset_univ, Finset.card_univ, Fintype.card_fin] at h
          rw [h, show 2 * a + (1 - a) = 1 + a by ring]
        rw [← Finset.sum_div, hsum]

lemma S_add_S (a : ℝ) : S a + S (1 - a) = 1 := by
  unfold S
  -- complement bijection on the second sum
  have hcompl : ∑ T ∈ (univ : Finset (Finset (Fin 125))).filter (fun T => 63 ≤ T.card),
      (1 - a) ^ T.card * (1 - (1 - a)) ^ (125 - T.card) =
      ∑ T ∈ (univ : Finset (Finset (Fin 125))).filter (fun T => ¬ 63 ≤ T.card),
        a ^ T.card * (1 - a) ^ (125 - T.card) := by
    refine Finset.sum_nbij' (fun T => Tᶜ) (fun T => Tᶜ) ?_ ?_ ?_ ?_ ?_
    · intro T hT
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT ⊢
      rw [Finset.card_compl, Fintype.card_fin]; omega
    · intro T hT
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT ⊢
      rw [Finset.card_compl, Fintype.card_fin]; omega
    · intro T _; simp
    · intro T _; simp
    · intro T hT
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
      rw [Finset.card_compl, Fintype.card_fin, sub_sub_cancel]
      have hle : T.card ≤ 125 := by
        have := Finset.card_le_univ T; rwa [Fintype.card_fin] at this
      rw [show 125 - (125 - T.card) = T.card by omega, mul_comm]
  rw [hcompl, Finset.sum_filter_add_sum_filter_not]
  have h := Finset.sum_pow_mul_eq_add_pow a (1 - a) (univ : Finset (Fin 125))
  rw [Finset.powerset_univ, Finset.card_univ, Fintype.card_fin] at h
  rw [h, add_sub_cancel, one_pow]

lemma eps_small : ((1 : ℝ) + 1 / 3) ^ 125 / 2 ^ 63 < 1 / 1000 := by norm_num

lemma S_small (a : ℝ) (ha0 : 0 ≤ a) (ha : a ≤ 1 / 3) : S a < 1 / 1000 := by
  have h1 := S_le a ha0 (by linarith)
  have h2 : (1 + a) ^ 125 / 2 ^ 63 ≤ (1 + 1 / 3) ^ 125 / 2 ^ 63 := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact pow_le_pow_left₀ (by linarith) (by linarith) _
  linarith [eps_small]

lemma S_large (a : ℝ) (ha : 2 / 3 ≤ a) (ha1 : a ≤ 1) : 1 - 1 / 1000 < S a := by
  have h := S_add_S a
  have h2 := S_small (1 - a) (by linarith) (by linarith)
  linarith

/-! ### The product measure of the event -/

def box (c : ℝ) (T : Finset (Fin 125)) : Set (Fin 125 → ℝ) :=
  Set.pi Set.univ (fun i => if i ∈ T then Set.Iic c else Set.Ioi c)

lemma Ev_eq (c : ℝ) : Ev c = ⋃ T ∈ (univ : Finset (Finset (Fin 125))).filter
    (fun T => 63 ≤ T.card), box c T := by
  ext z
  simp only [Ev, Set.mem_setOf_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and,
    exists_prop, box, Set.mem_pi, Set.mem_univ, forall_const]
  constructor
  · intro h
    refine ⟨univ.filter fun i => z i ≤ c, h, fun i => ?_⟩
    by_cases hi : z i ≤ c
    · rw [if_pos (by simp [hi])]; exact hi
    · rw [if_neg (by simp [hi])]; exact lt_of_not_ge hi
  · rintro ⟨T, hT, hz⟩
    have : (univ.filter fun i => z i ≤ c) = T := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have h1 := hz i
      by_cases hi : i ∈ T
      · rw [if_pos hi] at h1; exact ⟨fun _ => hi, fun _ => h1⟩
      · rw [if_neg hi] at h1
        exact ⟨fun h => absurd h (not_le.2 h1), fun h => absurd h hi⟩
    rw [this]; exact hT

lemma box_disj (c : ℝ) : Set.PairwiseDisjoint
    (↑((univ : Finset (Finset (Fin 125))).filter (fun T => 63 ≤ T.card))) (box c) := by
  intro T _ T' _ hTT'
  rw [Function.onFun, Set.disjoint_left]
  intro z hz hz'
  apply hTT'
  ext i
  have h1 := hz i (Set.mem_univ i)
  have h2 := hz' i (Set.mem_univ i)
  dsimp only at h1 h2
  by_cases hi : i ∈ T <;> by_cases hi' : i ∈ T'
  · exact ⟨fun _ => hi', fun _ => hi⟩
  · rw [if_pos hi] at h1; rw [if_neg hi'] at h2
    rw [Set.mem_Iic] at h1; rw [Set.mem_Ioi] at h2
    exact absurd (lt_of_lt_of_le h2 h1) (lt_irrefl _)
  · rw [if_neg hi] at h1; rw [if_pos hi'] at h2
    rw [Set.mem_Ioi] at h1; rw [Set.mem_Iic] at h2
    exact absurd (lt_of_lt_of_le h1 h2) (lt_irrefl _)
  · exact ⟨fun h => absurd h hi, fun h => absurd h hi'⟩

lemma measurableSet_box (c : ℝ) (T : Finset (Fin 125)) : MeasurableSet (box c T) :=
  MeasurableSet.univ_pi fun i => by
    split_ifs
    · exact measurableSet_Iic
    · exact measurableSet_Ioi

lemma measurableSet_Ev (c : ℝ) : MeasurableSet (Ev c) := by
  rw [Ev_eq]
  exact Finset.measurableSet_biUnion _ fun T _ => measurableSet_box c T

lemma pi_Ev (μ : Measure ℝ) [IsProbabilityMeasure μ] (c : ℝ) :
    (Measure.pi fun _ : Fin 125 => μ).real (Ev c) = S (μ.real (Set.Iic c)) := by
  rw [Ev_eq, measureReal_biUnion_finset (box_disj c) (fun T _ => measurableSet_box c T)]
  unfold S
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [box, measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  have hi : ∀ i, (μ (if i ∈ T then Set.Iic c else Set.Ioi c)).toReal =
      if i ∈ T then μ.real (Set.Iic c) else 1 - μ.real (Set.Iic c) := by
    intro i
    split_ifs
    · rfl
    · rw [← measureReal_def, ← Set.compl_Iic, measureReal_compl measurableSet_Iic,
        probReal_univ]
  simp only [hi]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, Finset.filter_mem_eq_inter,
    Finset.univ_inter]
  congr 2
  rw [Finset.filter_not, Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.compl_eq_univ_sdiff,
    Finset.card_compl, Fintype.card_fin]

/-! ### Haar measure of the two components -/

lemma det_cases {d : ℕ} (Q : Od d) :
    (Q : Matrix (Fin d) (Fin d) ℝ).det = 1 ∨ (Q : Matrix (Fin d) (Fin d) ℝ).det = -1 := by
  have hQ : (Q : Matrix (Fin d) (Fin d) ℝ) * Matrix.transpose (Q : Matrix (Fin d) (Fin d) ℝ) = 1 :=
    (Matrix.mem_orthogonalGroup_iff (n := Fin d) (R := ℝ)).mp Q.2
  have := congrArg Matrix.det hQ
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at this
  exact mul_self_eq_one_iff.mp this

/-- the diagonal reflection `diag(-1, 1, …, 1)` -/
noncomputable def reflM (d : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.diagonal fun i => if i.val = 0 then -1 else 1

lemma reflM_mem (d : ℕ) : reflM d ∈ Matrix.orthogonalGroup (Fin d) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  unfold reflM
  rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext i
  split_ifs <;> norm_num

lemma reflM_det {d : ℕ} (hd : 1 ≤ d) : (reflM d).det = -1 := by
  unfold reflM
  rw [Matrix.det_diagonal]
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin d))]
  rw [Finset.prod_eq_one]
  · simp
  · intro i hi
    have : i.val ≠ 0 := by
      intro h; apply (Finset.mem_erase.1 hi).1; exact Fin.ext h
    simp [this]

lemma haar_half {d : ℕ} (hd : 1 ≤ d) :
    haarO d {Q : Od d | (Q : Matrix (Fin d) (Fin d) ℝ).det = 1} = 1 / 2 ∧
    haarO d {Q : Od d | (Q : Matrix (Fin d) (Fin d) ℝ).det = -1} = 1 / 2 := by
  set R : Od d := ⟨reflM d, reflM_mem d⟩
  have hdetc : Continuous fun Q : Od d => (Q : Matrix (Fin d) (Fin d) ℝ).det :=
    continuous_subtype_val.matrix_det
  have hm1 : MeasurableSet {Q : Od d | (Q : Matrix (Fin d) (Fin d) ℝ).det = 1} :=
    measurableSet_eq_fun hdetc.measurable measurable_const
  have hm2 : MeasurableSet {Q : Od d | (Q : Matrix (Fin d) (Fin d) ℝ).det = -1} :=
    measurableSet_eq_fun hdetc.measurable measurable_const
  have hmul : Measurable fun Q : Od d => R * Q := (continuous_const_mul R).measurable
  have hpre : (fun Q : Od d => R * Q) ⁻¹' {Q : Od d | (Q : Matrix (Fin d) (Fin d) ℝ).det = 1} =
      {Q : Od d | (Q : Matrix (Fin d) (Fin d) ℝ).det = -1} := by
    ext Q
    simp only [Set.mem_preimage, Set.mem_setOf_eq]
    have : ((R * Q : Od d) : Matrix (Fin d) (Fin d) ℝ) = reflM d * (Q : Matrix (Fin d) (Fin d) ℝ) :=
      rfl
    rw [this, Matrix.det_mul, reflM_det hd]
    constructor <;> intro h <;> linarith
  have heq : haarO d {Q : Od d | (Q : Matrix (Fin d) (Fin d) ℝ).det = -1} =
      haarO d {Q : Od d | (Q : Matrix (Fin d) (Fin d) ℝ).det = 1} := by
    rw [← hpre, ← Measure.map_apply hmul hm1, map_mul_left_eq_self]
  have hunion : {Q : Od d | (Q : Matrix (Fin d) (Fin d) ℝ).det = 1} ∪
      {Q : Od d | (Q : Matrix (Fin d) (Fin d) ℝ).det = -1} = Set.univ := by
    ext Q; simp only [Set.mem_union, Set.mem_setOf_eq, Set.mem_univ, iff_true]; exact det_cases Q
  have hdisj : Disjoint {Q : Od d | (Q : Matrix (Fin d) (Fin d) ℝ).det = 1}
      {Q : Od d | (Q : Matrix (Fin d) (Fin d) ℝ).det = -1} := by
    rw [Set.disjoint_left]; intro Q h1 h2
    simp only [Set.mem_setOf_eq] at h1 h2; rw [h1] at h2; norm_num at h2
  have htot := measure_union hdisj hm2 (μ := haarO d)
  rw [hunion, measure_univ, heq] at htot
  have h2 : haarO d {Q : Od d | (Q : Matrix (Fin d) (Fin d) ℝ).det = 1} = 1 / 2 := by
    have hne : haarO d {Q : Od d | (Q : Matrix (Fin d) (Fin d) ℝ).det = 1} ≠ ⊤ := measure_ne_top _ _
    rw [← ENNReal.toReal_eq_toReal_iff' hne (by simp)]
    have := congrArg ENNReal.toReal htot
    rw [ENNReal.toReal_add hne hne, ENNReal.toReal_one] at this
    rw [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
    linarith
  exact ⟨h2, heq.trans h2⟩

lemma integral_split {d : ℕ} (hd : 1 ≤ d) (f : Od d → ℝ) (hf : Integrable f (haarO d)) :
    ∫ Q, f Q ∂haarO d = (1 / 2) * ∫ Q, f Q ∂muPlus d + (1 / 2) * ∫ Q, f Q ∂muMinus d := by
  obtain ⟨h1, h2⟩ := haar_half hd
  have hdetc : Continuous fun Q : Od d => (Q : Matrix (Fin d) (Fin d) ℝ).det :=
    continuous_subtype_val.matrix_det
  have hm1 : MeasurableSet {Q : Od d | (Q : Matrix (Fin d) (Fin d) ℝ).det = 1} :=
    measurableSet_eq_fun hdetc.measurable measurable_const
  have hcompl : {Q : Od d | (Q : Matrix (Fin d) (Fin d) ℝ).det = 1}ᶜ =
      {Q : Od d | (Q : Matrix (Fin d) (Fin d) ℝ).det = -1} := by
    ext Q
    simp only [Set.mem_compl_iff, Set.mem_setOf_eq]
    rcases det_cases Q with h | h <;> rw [h] <;> norm_num
  have e1 : ∫ Q, f Q ∂muPlus d = 2 * ∫ Q in {Q : Od d | (Q : Matrix (Fin d) (Fin d) ℝ).det = 1},
      f Q ∂haarO d := by
    unfold muPlus
    rw [ProbabilityTheory.cond, integral_smul_measure, h1]
    simp only [smul_eq_mul]
    congr 1
    rw [ENNReal.toReal_inv, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
    norm_num
  have e2 : ∫ Q, f Q ∂muMinus d = 2 * ∫ Q in {Q : Od d | (Q : Matrix (Fin d) (Fin d) ℝ).det = -1},
      f Q ∂haarO d := by
    unfold muMinus
    rw [ProbabilityTheory.cond, integral_smul_measure, h2]
    simp only [smul_eq_mul]
    congr 1
    rw [ENNReal.toReal_inv, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
    norm_num
  rw [e1, e2, ← hcompl, ← integral_add_compl hm1 hf]
  ring

/-! ### Bounds on the statistic `Z` -/

lemma ad_pos {d : ℕ} (hd : 2 ≤ d) : 0 < ad d := by
  unfold ad gd
  have hdpos : (0 : ℝ) < d := by have : (2 : ℝ) ≤ d := by exact_mod_cast hd
                                 linarith
  have hα : 0 < alpha / d := by unfold alpha; positivity
  have hα2 : alpha / d ≤ Real.pi := by
    unfold alpha
    rw [div_le_iff₀ hdpos]
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    nlinarith [Real.pi_pos]
  have := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) hα2 hα
  rw [Real.cos_zero] at this
  linarith

lemma dot_self_nonneg {d : ℕ} (x : Fin d → ℝ) : 0 ≤ x ⬝ᵥ x := by
  unfold dotProduct; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

lemma orth_dot {d : ℕ} (Q : Od d) (x : Fin d → ℝ) :
    ((Q : Matrix (Fin d) (Fin d) ℝ) *ᵥ x) ⬝ᵥ ((Q : Matrix (Fin d) (Fin d) ℝ) *ᵥ x) = x ⬝ᵥ x := by
  have hQ : star (Q : Matrix (Fin d) (Fin d) ℝ) * (Q : Matrix (Fin d) (Fin d) ℝ) = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (n := Fin d) (R := ℝ)).mp Q.2
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at hQ
  rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, Matrix.vecMul_vecMul, hQ,
    Matrix.vecMul_one]

lemma AQ_mulVec {d : ℕ} (Q : Od d) (x : Fin d → ℝ) :
    x ⬝ᵥ (AQ Q *ᵥ x) = (1 / 2 + 2 * gd d) * (x ⬝ᵥ x) +
      (1 / 2) * (x ⬝ᵥ ((Q : Matrix (Fin d) (Fin d) ℝ) *ᵥ x)) := by
  unfold AQ
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.add_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul, dotProduct_add]
  have : x ⬝ᵥ ((Q : Matrix (Fin d) (Fin d) ℝ)ᵀ *ᵥ x) =
      x ⬝ᵥ ((Q : Matrix (Fin d) (Fin d) ℝ) *ᵥ x) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
  rw [this, smul_eq_mul, smul_eq_mul]
  ring

lemma AQ_quad_ge {d : ℕ} (Q : Od d) (x : Fin d → ℝ) : ad d * (x ⬝ᵥ x) ≤ x ⬝ᵥ (AQ Q *ᵥ x) := by
  rw [AQ_mulVec]
  have h0 := dot_self_nonneg (x + (Q : Matrix (Fin d) (Fin d) ℝ) *ᵥ x)
  rw [add_dotProduct, dotProduct_add, dotProduct_add, orth_dot,
    dotProduct_comm ((Q : Matrix (Fin d) (Fin d) ℝ) *ᵥ x) x] at h0
  unfold ad
  nlinarith

lemma AQ_det_ne {d : ℕ} (hd : 2 ≤ d) (Q : Od d) : (AQ Q).det ≠ 0 := by
  intro h0
  obtain ⟨v, hv, hAv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  have h1 := AQ_quad_ge Q v
  rw [hAv, dotProduct_zero] at h1
  have h2 : v ⬝ᵥ v = 0 := by
    have := ad_pos hd
    have h3 := dot_self_nonneg v
    nlinarith
  exact hv (dotProduct_self_eq_zero.1 h2)

lemma quad_inv_le {d : ℕ} (hd : 2 ≤ d) (Q : Od d) (v : Fin d → ℝ) :
    v ⬝ᵥ ((AQ Q)⁻¹ *ᵥ v) ≤ (v ⬝ᵥ v) / ad d := by
  have ha := ad_pos hd
  set x := (AQ Q)⁻¹ *ᵥ v with hx
  have hAx : AQ Q *ᵥ x = v := by
    rw [hx, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (Ne.isUnit (AQ_det_ne hd Q)),
      Matrix.one_mulVec]
  have hs : v ⬝ᵥ x = x ⬝ᵥ (AQ Q *ᵥ x) := by rw [hAx, dotProduct_comm]
  have h1 := AQ_quad_ge Q x
  have h2 := dot_self_nonneg (ad d • x - v)
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, smul_dotProduct, dotProduct_smul,
    smul_dotProduct, dotProduct_smul, dotProduct_comm v x] at h2
  simp only [smul_eq_mul] at h2
  rw [dotProduct_comm x v] at h2
  have hs' : ad d * (x ⬝ᵥ x) ≤ v ⬝ᵥ x := hs ▸ h1
  have h3 : ad d * (ad d * (x ⬝ᵥ x)) ≤ ad d * (v ⬝ᵥ x) := mul_le_mul_of_nonneg_left hs' ha.le
  rw [le_div_iff₀ ha]
  linarith

lemma signObj_dot {d : ℕ} (hd : 1 ≤ d) (σ : SignVec d) : signObj σ ⬝ᵥ signObj σ = 1 := by
  unfold signObj dotProduct
  have hdpos : (0 : ℝ) < d := by exact_mod_cast hd
  have : ∀ i, boolSign (σ i) / √(d : ℝ) * (boolSign (σ i) / √(d : ℝ)) = 1 / d := by
    intro i
    rw [div_mul_div_comm, Real.mul_self_sqrt hdpos.le]
    unfold boolSign
    split_ifs <;> norm_num
  simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

lemma Zstat_nonneg {d : ℕ} (Q : Od d) (v : Fin d → ℝ) : 0 ≤ Zstat Q v := Real.sqrt_nonneg _

lemma Zstat_sq_le {d : ℕ} (hd : 2 ≤ d) (Q : Od d) (σ : SignVec d) :
    Zstat Q (signObj σ) ^ 2 ≤ d := by
  have ha := ad_pos hd
  have hdpos : (0 : ℝ) < d := by have : (2 : ℝ) ≤ d := by exact_mod_cast hd
                                 linarith
  have h1 := quad_inv_le hd Q (signObj σ)
  rw [signObj_dot (by omega)] at h1
  have h2 : ad d * d * (signObj σ ⬝ᵥ ((AQ Q)⁻¹ *ᵥ signObj σ)) ≤ d := by
    calc _ ≤ ad d * d * (1 / ad d) := by gcongr
      _ = d := by field_simp
  unfold Zstat
  have h3 := Real.sqrt_le_sqrt h2
  have h4 := Real.sqrt_nonneg (ad d * d * (signObj σ ⬝ᵥ ((AQ Q)⁻¹ *ᵥ signObj σ)))
  calc _ ≤ (√(d : ℝ)) ^ 2 := pow_le_pow_left₀ h4 h3 2
    _ = d := Real.sq_sqrt hdpos.le

lemma AQ_inv_cont {d : ℕ} (hd : 2 ≤ d) : Continuous fun Q : Od d => (AQ Q)⁻¹ := by
  have hA : Continuous fun Q : Od d => AQ Q := by
    unfold AQ
    have h1 : Continuous fun Q : Od d => (Q : Matrix (Fin d) (Fin d) ℝ) +
        (Q : Matrix (Fin d) (Fin d) ℝ)ᵀ :=
      continuous_subtype_val.add continuous_subtype_val.matrix_transpose
    have h2 : Continuous fun Q : Od d => (1 / 4 : ℝ) • ((Q : Matrix (Fin d) (Fin d) ℝ) +
        (Q : Matrix (Fin d) (Fin d) ℝ)ᵀ) := (continuous_const_smul (1 / 4 : ℝ)).comp h1
    exact continuous_const.add h2
  rw [continuous_iff_continuousAt]
  intro Q
  refine (continuousAt_matrix_inv (AQ Q) ?_).comp hA.continuousAt
  rw [Ring.inverse_eq_inv']
  exact continuousAt_inv₀ (AQ_det_ne hd Q)

lemma Zstat_cont {d : ℕ} (hd : 2 ≤ d) (v : Fin d → ℝ) : Continuous fun Q : Od d => Zstat Q v := by
  unfold Zstat
  exact Real.continuous_sqrt.comp (continuous_const.mul
    (continuous_const.dotProduct ((AQ_inv_cont hd).matrix_mulVec continuous_const)))

/-! ### Per-instance success probability -/

lemma integrable_of_bdd {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {f : α → ℝ} (hf : Measurable f) (C : ℝ) (hC : ∀ x, |f x| ≤ C) : Integrable f μ :=
  memLp_one_iff_integrable.1 (MemLp.of_bound hf.aestronglyMeasurable C
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hC x))

lemma S_cont : Continuous S := by
  unfold S
  exact continuous_finsetSum _ fun T _ => (continuous_pow _).mul
    ((continuous_const.sub continuous_id).pow _)

lemma g_eq {d : ℕ} (κ : SignVec d → Kernel (Od d) ℝ) [∀ σ, IsMarkovKernel (κ σ)] (Q : Od d)
    (σ : SignVec d) :
    (Measure.pi fun _ : Fin 125 => κ σ Q).real
        {z | predictorOutput z = (Q : Matrix (Fin d) (Fin d) ℝ).det} =
      if (Q : Matrix (Fin d) (Fin d) ℝ).det = 1 then S ((κ σ Q).real (Set.Iic (9 / 16)))
      else 1 - S ((κ σ Q).real (Set.Iic (9 / 16))) := by
  rcases det_cases Q with h | h
  · rw [if_pos h]
    have : {z | predictorOutput z = (Q : Matrix (Fin d) (Fin d) ℝ).det} = Ev (9 / 16) := by
      ext z; rw [Set.mem_setOf_eq, h]; exact predictorOutput_eq_one_iff z
    rw [this, pi_Ev]
  · rw [if_neg (by rw [h]; norm_num)]
    have : {z | predictorOutput z = (Q : Matrix (Fin d) (Fin d) ℝ).det} = (Ev (9 / 16))ᶜ := by
      ext z; rw [Set.mem_setOf_eq, h, Set.mem_compl_iff]; exact predictorOutput_eq_neg_one_iff z
    rw [this, measureReal_compl (measurableSet_Ev _), probReal_univ, pi_Ev]

lemma g_meas {d : ℕ} (κ : SignVec d → Kernel (Od d) ℝ) [∀ σ, IsMarkovKernel (κ σ)]
    (σ : SignVec d) : Measurable fun Q : Od d => (Measure.pi fun _ : Fin 125 => κ σ Q).real
      {z | predictorOutput z = (Q : Matrix (Fin d) (Fin d) ℝ).det} := by
  have : (fun Q : Od d => (Measure.pi fun _ : Fin 125 => κ σ Q).real
      {z | predictorOutput z = (Q : Matrix (Fin d) (Fin d) ℝ).det}) = fun Q : Od d =>
      if (Q : Matrix (Fin d) (Fin d) ℝ).det = 1 then S ((κ σ Q).real (Set.Iic (9 / 16)))
      else 1 - S ((κ σ Q).real (Set.Iic (9 / 16))) := funext fun Q => g_eq κ Q σ
  rw [this]
  have ha : Measurable fun Q : Od d => (κ σ Q).real (Set.Iic (9 / 16)) :=
    ((κ σ).measurable_coe measurableSet_Iic).ennreal_toReal
  have hdetc : Continuous fun Q : Od d => (Q : Matrix (Fin d) (Fin d) ℝ).det :=
    continuous_subtype_val.matrix_det
  have hset : MeasurableSet {Q : Od d | (Q : Matrix (Fin d) (Fin d) ℝ).det = 1} :=
    measurableSet_eq_fun hdetc.measurable measurable_const
  have h1 : Measurable fun Q : Od d => S ((κ σ Q).real (Set.Iic (9 / 16))) :=
    S_cont.measurable.comp ha
  have h2 : Measurable fun Q : Od d => 1 - S ((κ σ Q).real (Set.Iic (9 / 16))) :=
    measurable_const.sub h1
  exact Measurable.ite hset h1 h2

/-- the good event for one instance -/
noncomputable def good {d : ℕ} (Q : Od d) (σ : SignVec d) : ℝ :=
  if (Q : Matrix (Fin d) (Fin d) ℝ).det = 1 then
    (if Zstat Q (signObj σ) ≤ 9 / 16 - 1 / 200 then 1 else 0)
  else (if 1 / √3 ≤ Zstat Q (signObj σ) then 1 else 0)

lemma inv_sqrt3_gt : (9 : ℝ) / 16 + 1 / 200 < 1 / √3 := by
  have h3 : √3 < 1.75 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hpos : 0 < √3 := by positivity
  rw [lt_div_iff₀ hpos]
  nlinarith

lemma g_ge {d : ℕ} (κ : SignVec d → Kernel (Od d) ℝ) [∀ σ, IsMarkovKernel (κ σ)]
    (hκ : ∀ (Q : Od d) (σ : SignVec d),
      2 / 3 ≤ (κ σ Q).real {z | |z - Zstat Q (signObj σ)| ≤ 1 / 200})
    (Q : Od d) (σ : SignVec d) :
    (1 - 1 / 1000) * good Q σ ≤ (Measure.pi fun _ : Fin 125 => κ σ Q).real
      {z | predictorOutput z = (Q : Matrix (Fin d) (Fin d) ℝ).det} := by
  have hnn := measureReal_nonneg (μ := Measure.pi fun _ : Fin 125 => κ σ Q)
    (s := {z | predictorOutput z = (Q : Matrix (Fin d) (Fin d) ℝ).det})
  set Z := Zstat Q (signObj σ) with hZ
  set a := (κ σ Q).real (Set.Iic (9 / 16)) with ha
  have ha1 : a ≤ 1 := by rw [ha]; exact measureReal_le_one
  have ha0 : 0 ≤ a := measureReal_nonneg
  have hG := hκ Q σ
  rw [← hZ] at hG
  unfold good
  rw [← hZ]
  rcases det_cases Q with h | h
  · rw [if_pos h]
    split_ifs with hz
    · rw [g_eq κ Q σ, if_pos h, ← ha]
      have hsub : {z : ℝ | |z - Z| ≤ 1 / 200} ⊆ Set.Iic (9 / 16) := by
        intro z hz'
        simp only [Set.mem_setOf_eq] at hz'
        rw [Set.mem_Iic]
        have := (abs_le.1 hz').2
        linarith
      have : 2 / 3 ≤ a := le_trans hG (measureReal_mono hsub)
      have := S_large a this ha1
      linarith
    · simp only [mul_zero]; exact hnn
  · rw [if_neg (by rw [h]; norm_num)]
    split_ifs with hz
    · rw [g_eq κ Q σ, if_neg (by rw [h]; norm_num), ← ha]
      have hsub : Set.Iic (9 / 16) ⊆ {z : ℝ | |z - Z| ≤ 1 / 200}ᶜ := by
        intro z hz'
        rw [Set.mem_Iic] at hz'
        simp only [Set.mem_compl_iff, Set.mem_setOf_eq, not_le]
        have := inv_sqrt3_gt
        rw [abs_sub_comm, abs_of_pos (by linarith)]
        linarith
      have hmeas : MeasurableSet {z : ℝ | |z - Z| ≤ 1 / 200} :=
        measurableSet_le (continuous_abs.comp (continuous_id.sub continuous_const)).measurable
          measurable_const
      have h1 : a ≤ 1 - (κ σ Q).real {z : ℝ | |z - Z| ≤ 1 / 200} := by
        have hc := measureReal_compl hmeas (μ := κ σ Q)
        rw [probReal_univ] at hc
        rw [ha, ← hc]
        exact measureReal_mono hsub
      have := S_small a ha0 (by linarith)
      linarith
    · simp only [mul_zero]; exact hnn

/-! ### Averages over sign vectors -/

lemma card_signVec (d : ℕ) : (Finset.univ : Finset (SignVec d)).card = 2 ^ d := by
  rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

lemma signAvg_mono {d : ℕ} {f g : SignVec d → ℝ} (h : ∀ σ, f σ ≤ g σ) :
    signAvg f ≤ signAvg g := by
  unfold signAvg
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ => h σ) (by positivity)

lemma signAvg_const_mul {d : ℕ} (c : ℝ) (f : SignVec d → ℝ) :
    signAvg (fun σ => c * f σ) = c * signAvg f := by
  unfold signAvg; rw [← Finset.mul_sum]; ring

lemma signAvg_const {d : ℕ} (c : ℝ) : signAvg (fun _ : SignVec d => c) = c := by
  unfold signAvg
  rw [Finset.sum_const, card_signVec, nsmul_eq_mul]
  push_cast
  field_simp

lemma signAvg_one_sub_div {d : ℕ} (c : ℝ) (f : SignVec d → ℝ) :
    signAvg (fun σ => 1 - f σ / c) = 1 - signAvg f / c := by
  unfold signAvg
  rw [Finset.sum_sub_distrib, Finset.sum_const, card_signVec, ← Finset.sum_div, nsmul_eq_mul]
  push_cast
  field_simp

lemma signAvg_meas {d : ℕ} (F : Od d → SignVec d → ℝ) (hF : ∀ σ, Measurable fun Q => F Q σ) :
    Measurable fun Q => signAvg (F Q) := by
  unfold signAvg
  exact measurable_const.mul (Finset.measurable_sum _ fun σ _ => hF σ)

lemma signAvg_bdd {d : ℕ} (f : SignVec d → ℝ) (C : ℝ) (h : ∀ σ, |f σ| ≤ C) :
    |signAvg f| ≤ C := by
  rw [abs_le]
  constructor
  · have := signAvg_mono (f := fun _ => -C) (g := f) fun σ => (abs_le.1 (h σ)).1
    rwa [signAvg_const] at this
  · have := signAvg_mono (f := f) (g := fun _ => C) fun σ => (abs_le.1 (h σ)).2
    rwa [signAvg_const] at this

end L48Aux

open L48Aux in
theorem solution {d : ℕ} (hd : 2 ≤ d) (hev : Even d) (κ : SignVec d → Kernel (Od d) ℝ)
    [∀ σ, IsMarkovKernel (κ σ)]
    (hκ : ∀ (Q : Od d) (σ : SignVec d),
      2 / 3 ≤ (κ σ Q).real {z | |z - Zstat Q (signObj σ)| ≤ 1 / 200}) :
    1 / 2 + 1 / 2000 < predictorSuccess κ := by
  obtain ⟨h47a, h47b, h47c, h47d⟩ := lemma_4_7 hd hev
  have hZ2 : ∫ Q, signAvg (fun σ => Zstat Q (signObj σ) ^ 2) ∂muPlus d ≤ 9 / 200 := by linarith
  have hdetc : Continuous fun Q : Od d => (Q : Matrix (Fin d) (Fin d) ℝ).det :=
    continuous_subtype_val.matrix_det
  have hset1 : MeasurableSet {Q : Od d | (Q : Matrix (Fin d) (Fin d) ℝ).det = 1} :=
    measurableSet_eq_fun hdetc.measurable measurable_const
  have hset2 : MeasurableSet {Q : Od d | (Q : Matrix (Fin d) (Fin d) ℝ).det = -1} :=
    measurableSet_eq_fun hdetc.measurable measurable_const
  obtain ⟨hh1, hh2⟩ := haar_half (d := d) (by omega)
  have hPprob : IsProbabilityMeasure (muPlus d) := by
    unfold muPlus; exact cond_isProbabilityMeasure (by rw [hh1]; norm_num)
  have hMprob : IsProbabilityMeasure (muMinus d) := by
    unfold muMinus; exact cond_isProbabilityMeasure (by rw [hh2]; norm_num)
  let G : Od d → SignVec d → ℝ := fun Q σ => (Measure.pi fun _ : Fin 125 => κ σ Q).real
    {z | predictorOutput z = (Q : Matrix (Fin d) (Fin d) ℝ).det}
  have hGm : ∀ σ, Measurable fun Q => G Q σ := fun σ => g_meas κ σ
  have hGb : ∀ Q σ, |G Q σ| ≤ 1 := fun Q σ => by
    rw [abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one
  have hZm : ∀ σ : SignVec d, Measurable fun Q : Od d => Zstat Q (signObj σ) := fun σ =>
    (Zstat_cont hd _).measurable
  have hgoodm : ∀ σ, Measurable fun Q : Od d => good Q σ := by
    intro σ
    unfold good
    refine Measurable.ite hset1 ?_ ?_
    · exact Measurable.ite (measurableSet_le (hZm σ) measurable_const) measurable_const
        measurable_const
    · exact Measurable.ite (measurableSet_le measurable_const (hZm σ)) measurable_const
        measurable_const
  have hgoodb : ∀ (Q : Od d) (σ : SignVec d), |good Q σ| ≤ 1 := by
    intro Q σ; unfold good; split_ifs <;> norm_num
  have hint1 : Integrable (fun Q => signAvg (G Q)) (haarO d) :=
    integrable_of_bdd (signAvg_meas G hGm) 1 (fun Q => signAvg_bdd _ 1 (hGb Q))
  have hint2 : ∀ μ : Measure (Od d), IsFiniteMeasure μ →
      Integrable (fun Q => signAvg (good Q)) μ := fun μ _ =>
    integrable_of_bdd (signAvg_meas _ hgoodm) 1 (fun Q => signAvg_bdd _ 1 (hgoodb Q))
  -- step 1
  have hstep1 : (1 - 1 / 1000) * ∫ Q, signAvg (good Q) ∂haarO d ≤ predictorSuccess κ := by
    unfold predictorSuccess
    rw [← integral_const_mul]
    refine integral_mono ((hint2 _ inferInstance).const_mul _) hint1 fun Q => ?_
    simp only
    rw [← signAvg_const_mul]
    exact signAvg_mono fun σ => g_ge κ hκ Q σ
  -- step 2
  have hsplit := integral_split (d := d) (by omega) _ (hint2 _ inferInstance)
  -- step 3: the rotation component
  have hplus : 1 - (9 / 200) / (9 / 16 - 1 / 200) ^ 2 ≤ ∫ Q, signAvg (good Q) ∂muPlus d := by
    have hZ2int : Integrable (fun Q => signAvg (fun σ => Zstat Q (signObj σ) ^ 2)) (muPlus d) :=
      integrable_of_bdd (signAvg_meas _ fun σ => (hZm σ).pow_const 2) d (fun Q =>
        signAvg_bdd _ d fun σ => by
          rw [abs_of_nonneg (sq_nonneg _)]; exact Zstat_sq_le hd Q σ)
    have hae : ∀ᵐ Q ∂muPlus d, 1 - signAvg (fun σ => Zstat Q (signObj σ) ^ 2) /
        (9 / 16 - 1 / 200) ^ 2 ≤ signAvg (good Q) := by
      have hmem : ∀ᵐ Q ∂muPlus d, Q ∈ {Q : Od d | (Q : Matrix (Fin d) (Fin d) ℝ).det = 1} := by
        unfold muPlus; exact ae_cond_mem hset1
      filter_upwards [hmem] with Q hQ
      rw [← signAvg_one_sub_div]
      refine signAvg_mono fun σ => ?_
      unfold good
      rw [if_pos hQ]
      have hc : (0 : ℝ) < (9 / 16 - 1 / 200) ^ 2 := by norm_num
      split_ifs with hz
      · have : 0 ≤ Zstat Q (signObj σ) ^ 2 / (9 / 16 - 1 / 200) ^ 2 := by positivity
        linarith
      · push Not at hz
        have h0 := Zstat_nonneg Q (signObj σ)
        rw [sub_nonpos, le_div_iff₀ hc, one_mul]
        nlinarith
    have hmono := integral_mono_ae ((integrable_const 1).sub (hZ2int.div_const _))
      (hint2 _ inferInstance) hae
    simp only [Pi.sub_apply] at hmono
    rw [integral_sub (integrable_const 1) (hZ2int.div_const _), integral_const, integral_div,
      probReal_univ, smul_eq_mul, one_mul] at hmono
    have : (∫ Q, signAvg (fun σ => Zstat Q (signObj σ) ^ 2) ∂muPlus d) / (9 / 16 - 1 / 200) ^ 2
        ≤ (9 / 200) / (9 / 16 - 1 / 200) ^ 2 :=
      div_le_div_of_nonneg_right hZ2 (by norm_num)
    linarith
  -- step 4: the reflection component
  have hminus : 4 / 27 ≤ ∫ Q, signAvg (good Q) ∂muMinus d := by
    have hmem : ∀ᵐ Q ∂muMinus d, Q ∈ {Q : Od d | (Q : Matrix (Fin d) (Fin d) ℝ).det = -1} := by
      unfold muMinus; exact ae_cond_mem hset2
    have hcongr : (fun Q => signAvg (good Q)) =ᵐ[muMinus d] fun Q =>
        signAvg (fun σ => if 1 / √3 ≤ Zstat Q (signObj σ) then (1 : ℝ) else 0) := by
      filter_upwards [hmem] with Q hQ
      have hQ' : (Q : Matrix (Fin d) (Fin d) ℝ).det = -1 := hQ
      congr 1
      funext σ
      unfold good
      rw [if_neg (by rw [hQ']; norm_num)]
    rw [integral_congr_ae hcongr]
    exact h47a
  have hfinal : (1 / 2) * (1 - (9 / 200) / (9 / 16 - 1 / 200) ^ 2) + (1 / 2) * (4 / 27) ≤
      ∫ Q, signAvg (good Q) ∂haarO d := by
    rw [hsplit]; linarith
  calc (1 / 2 : ℝ) + 1 / 2000 < (1 - 1 / 1000) *
        ((1 / 2) * (1 - (9 / 200) / (9 / 16 - 1 / 200) ^ 2) + (1 / 2) * (4 / 27)) := by norm_num
    _ ≤ (1 - 1 / 1000) * ∫ Q, signAvg (good Q) ∂haarO d :=
        mul_le_mul_of_nonneg_left hfinal (by norm_num)
    _ ≤ predictorSuccess κ := hstep1
