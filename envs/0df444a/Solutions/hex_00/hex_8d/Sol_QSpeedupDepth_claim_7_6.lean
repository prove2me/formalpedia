-- Prove2me | solution 1 for QSpeedupDepth.claim_7_6
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T18:33:51.178468+00:00
-- url     : https://prove2.me/submissions/164c0b35-f956-47cd-9312-545ef5eb194b

import Mathlib
import Definitions.hex_5c.hex_0e.Def_QSpeedupDepth_Distances
import Definitions.hex_cf.hex_f1.Def_QSpeedupDepth_QueryModel
import Theorems.hex_79.hex_62.Thm_QSpeedupDepth_proposition_7_8

set_option autoImplicit false

open QSpeedupDepth

namespace QSDAux

variable {N : ℕ}

/-! ### Probabilities over set distributions -/

lemma prS_eq_sum_ite (D : SetDist N) (P : Finset (Fin N) → Prop) [DecidablePred P] :
    prS D P = ∑ S, if P S then D S else 0 := by
  classical
  unfold prS
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl (fun S _ => ?_)
  by_cases h : P S <;> simp [h]

lemma prS_nonneg (D : SetDist N) (hD : ∀ S, 0 ≤ D S) (P : Finset (Fin N) → Prop) :
    0 ≤ prS D P := by
  classical
  rw [prS_eq_sum_ite]
  exact Finset.sum_nonneg (fun S _ => by split_ifs <;> simp [hD S])

lemma prS_mono (D : SetDist N) (hD : ∀ S, 0 ≤ D S) (P Q : Finset (Fin N) → Prop)
    (h : ∀ S, P S → Q S) : prS D P ≤ prS D Q := by
  classical
  rw [prS_eq_sum_ite, prS_eq_sum_ite]
  refine Finset.sum_le_sum (fun S _ => ?_)
  by_cases hP : P S
  · rw [if_pos hP, if_pos (h S hP)]
  · rw [if_neg hP]; split_ifs <;> simp [hD S]

lemma prS_compl (D : SetDist N) (hD : IsSetDist D) (P : Finset (Fin N) → Prop) :
    prS D P = 1 - prS D (fun S => ¬ P S) := by
  classical
  rw [prS_eq_sum_ite, prS_eq_sum_ite, ← hD.2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun S _ => ?_)
  by_cases h : P S <;> simp [h]

lemma prS_le_one (D : SetDist N) (hD : IsSetDist D) (P : Finset (Fin N) → Prop) :
    prS D P ≤ 1 := by
  rw [prS_compl D hD P]
  linarith [prS_nonneg D hD.1 (fun S => ¬ P S)]

/-! ### The union law -/

lemma unionLaw_cons_eq (D : SetDist N) (Ds : List (SetDist N)) (S : Finset (Fin N)) :
    unionLaw (D :: Ds) S =
      ∑ p : Finset (Fin N) × Finset (Fin N), if p.1 ∪ p.2 = S then D p.1 * unionLaw Ds p.2 else 0 := by
  classical
  simp only [unionLaw]
  rw [Finset.sum_filter]

lemma unionLaw_nil_eq (S : Finset (Fin N)) :
    unionLaw ([] : List (SetDist N)) S = if S = ∅ then 1 else 0 := by
  classical
  simp only [unionLaw]

/-- A predicate on sets that is "monotone for unions": `P (S₁ ∪ S₂) ↔ P S₁ ∨ P S₂`, `¬ P ∅`. -/
def UnionPred (P : Finset (Fin N) → Prop) : Prop :=
  (∀ S₁ S₂, P (S₁ ∪ S₂) ↔ P S₁ ∨ P S₂) ∧ ¬ P ∅

lemma isSetDist_unionLaw : ∀ (L : List (SetDist N)), (∀ D ∈ L, IsSetDist D) →
    IsSetDist (unionLaw L)
  | [], _ => by
    classical
    refine ⟨fun S => ?_, ?_⟩
    · rw [unionLaw_nil_eq]; split_ifs <;> norm_num
    · simp_rw [unionLaw_nil_eq]
      rw [Finset.sum_ite_eq']
      simp
  | D :: Ds, h => by
    classical
    have hD : IsSetDist D := h D (List.mem_cons_self)
    have hU : IsSetDist (unionLaw Ds) := isSetDist_unionLaw Ds (fun D' hD' => h D' (List.mem_cons_of_mem _ hD'))
    refine ⟨fun S => ?_, ?_⟩
    · rw [unionLaw_cons_eq]
      exact Finset.sum_nonneg (fun p _ => by
        split_ifs
        · exact mul_nonneg (hD.1 _) (hU.1 _)
        · exact le_refl 0)
    · simp_rw [unionLaw_cons_eq]
      rw [Finset.sum_comm]
      simp_rw [Finset.sum_ite_eq]
      simp only [Finset.mem_univ, if_true]
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum]
      rw [← Finset.sum_mul, hD.2, hU.2, one_mul]

/-- `Pr[¬P]` is multiplicative along the union law. -/
lemma prS_unionLaw_not (P : Finset (Fin N) → Prop) (hP : UnionPred P) :
    ∀ L : List (SetDist N),
      prS (unionLaw L) (fun S => ¬ P S) = (L.map (fun D => prS D (fun S => ¬ P S))).prod
  | [] => by
    classical
    rw [prS_eq_sum_ite]
    simp_rw [unionLaw_nil_eq]
    rw [Finset.sum_eq_single ∅]
    · simp [hP.2]
    · intro S _ hS; simp [hS]
    · intro h; exact absurd (Finset.mem_univ _) h
  | D :: Ds => by
    classical
    rw [List.map_cons, List.prod_cons, ← prS_unionLaw_not P hP Ds]
    rw [prS_eq_sum_ite, prS_eq_sum_ite, prS_eq_sum_ite]
    simp_rw [unionLaw_cons_eq]
    -- move the indicator inside and swap the sums
    have : ∀ S : Finset (Fin N), (if ¬ P S then ∑ p : Finset (Fin N) × Finset (Fin N),
        (if p.1 ∪ p.2 = S then D p.1 * unionLaw Ds p.2 else 0) else 0) =
        ∑ p : Finset (Fin N) × Finset (Fin N),
          if p.1 ∪ p.2 = S then (if ¬ P (p.1 ∪ p.2) then D p.1 * unionLaw Ds p.2 else 0) else 0 := by
      intro S
      by_cases hS : P S
      · rw [if_neg (not_not.mpr hS)]
        symm
        refine Finset.sum_eq_zero (fun p _ => ?_)
        by_cases hp : p.1 ∪ p.2 = S
        · rw [if_pos hp, hp, if_neg (not_not.mpr hS)]
        · rw [if_neg hp]
      · rw [if_pos hS]
        refine Finset.sum_congr rfl (fun p _ => ?_)
        by_cases hp : p.1 ∪ p.2 = S
        · rw [if_pos hp, if_pos hp, hp, if_pos hS]
        · rw [if_neg hp, if_neg hp]
    simp_rw [this]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_ite_eq]
    simp only [Finset.mem_univ, if_true]
    rw [Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun S₁ _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun S₂ _ => ?_)
    have hiff := hP.1 S₁ S₂
    by_cases h1 : P S₁
    · have : P (S₁ ∪ S₂) := hiff.mpr (Or.inl h1)
      simp [h1, this]
    · by_cases h2 : P S₂
      · have : P (S₁ ∪ S₂) := hiff.mpr (Or.inr h2)
        simp [h1, h2, this]
      · have : ¬ P (S₁ ∪ S₂) := fun h => (hiff.mp h).elim h1 h2
        simp [h1, h2, this]

/-- `Pr[P]` along the union law: `1 − Π(1 − Pr_D[P])`. -/
lemma prS_unionLaw (P : Finset (Fin N) → Prop) (hP : UnionPred P) (L : List (SetDist N))
    (hL : ∀ D ∈ L, IsSetDist D) :
    prS (unionLaw L) P = 1 - (L.map (fun D => 1 - prS D P)).prod := by
  rw [prS_compl _ (isSetDist_unionLaw L hL), prS_unionLaw_not P hP L]
  congr 2
  refine List.map_congr_left (fun D hD => ?_)
  rw [prS_compl D (hL D hD) P]
  ring

/-! ### Products and sums over the quadratic list -/

lemma map_flatMap_replicate_sum {α β : Type*} (l : List α) (g : α → ℕ) (h : α → β) (f : β → ℝ) :
    ((l.flatMap (fun a => List.replicate (g a) (h a))).map f).sum =
      (l.map (fun a => (g a : ℝ) * f (h a))).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_replicate,
      List.sum_replicate, List.map_cons, List.sum_cons, ih, nsmul_eq_mul]

lemma map_flatMap_replicate_prod {α β : Type*} (l : List α) (g : α → ℕ) (h : α → β) (f : β → ℝ) :
    ((l.flatMap (fun a => List.replicate (g a) (h a))).map f).prod =
      (l.map (fun a => f (h a) ^ g a)).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons, List.map_append, List.prod_append, List.map_replicate,
      List.prod_replicate, List.map_cons, List.prod_cons, ih]

lemma mem_quadList {r : ℕ} (D : Fin r → SetDist N) (D' : SetDist N)
    (h : D' ∈ (List.finRange r).flatMap (fun k => List.replicate ((r - k.val) ^ 2) (D k))) :
    ∃ k, D' = D k := by
  rw [List.mem_flatMap] at h
  obtain ⟨k, _, hk⟩ := h
  exact ⟨k, List.eq_of_mem_replicate hk⟩

/-- `Pr_{quad}[P] = 1 − Π_k (1 − Pr_{D_k}[P])^{(r−k)²}`. -/
lemma prS_quadLaw (P : Finset (Fin N) → Prop) (hP : UnionPred P) (r : ℕ) (D : Fin r → SetDist N)
    (hD : ∀ k, IsSetDist (D k)) :
    prS (quadLaw r D) P = 1 - ∏ k : Fin r, (1 - prS (D k) P) ^ ((r - k.val) ^ 2) := by
  unfold quadLaw
  rw [prS_unionLaw P hP _ (fun D' hD' => by
    obtain ⟨k, rfl⟩ := mem_quadList D D' hD'
    exact hD k)]
  rw [map_flatMap_replicate_prod (List.finRange r) (fun k => (r - k.val) ^ 2) D
    (fun D' => 1 - prS D' P)]
  rw [Fin.prod_univ_def]

/-! ### Elementary inequalities -/

lemma one_sub_prod_le_sum {r : ℕ} (p : Fin r → ℝ) (n : Fin r → ℕ) (hp0 : ∀ k, 0 ≤ p k)
    (hp1 : ∀ k, p k ≤ 1) :
    1 - ∏ k, (1 - p k) ^ n k ≤ ∑ k, (n k : ℝ) * p k := by
  -- induction over a Finset
  have key : ∀ s : Finset (Fin r), 1 - ∏ k ∈ s, (1 - p k) ^ n k ≤ ∑ k ∈ s, (n k : ℝ) * p k ∧
      0 ≤ ∏ k ∈ s, (1 - p k) ^ n k ∧ ∏ k ∈ s, (1 - p k) ^ n k ≤ 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      obtain ⟨ih1, ih2, ih3⟩ := ih
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      have hq0 : 0 ≤ (1 - p a) ^ n a := pow_nonneg (by linarith [hp1 a]) _
      have hq1 : (1 - p a) ^ n a ≤ 1 := pow_le_one₀ (by linarith [hp1 a]) (by linarith [hp0 a])
      have hbern : 1 - (n a : ℝ) * p a ≤ (1 - p a) ^ n a := by
        have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ -p a by linarith [hp1 a, hp0 a]) (n a)
        rw [← sub_eq_add_neg] at h
        have h' : (1 : ℝ) + (n a : ℝ) * -p a = 1 - (n a : ℝ) * p a := by ring
        rw [h'] at h
        exact h
      refine ⟨?_, mul_nonneg hq0 ih2, mul_le_one₀ hq1 ih2 ih3⟩
      have hprod := mul_nonneg (sub_nonneg.mpr hq1) (sub_nonneg.mpr ih3)
      nlinarith [hprod, hbern, ih1]
  exact (key Finset.univ).1

end QSDAux

open QSDAux

/-- The query distributions `D_x^{(r)}` of rounds `r ∈ [d]` are probability distributions. -/
lemma QSDAux.norm_phase {N t anc : ℕ} (x : Cube N) (b : QBasis N t anc) : ‖phase x b‖ = 1 := by
  unfold phase
  rw [norm_prod]
  refine Finset.prod_eq_one (fun j _ => ?_)
  split_ifs <;> simp

lemma QSDAux.norm_oracle {N t anc : ℕ} (x : Cube N) (v : QState N t anc) :
    ‖oracle x v‖ = ‖v‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  refine Finset.sum_congr rfl (fun b _ => ?_)
  have : (oracle x v) b = phase x b * v b := rfl
  rw [this, norm_mul, QSDAux.norm_phase, one_mul]

lemma QSDAux.norm_preAux {N t d : ℕ} (A : ParallelQueryAlg N t d) (x : Cube N) :
    ∀ (k : ℕ) (h : k < d), ‖A.preAux x k h‖ = 1
  | 0, h => by
    rw [ParallelQueryAlg.preAux, LinearIsometryEquiv.norm_map, A.init_norm]
  | k + 1, h => by
    rw [ParallelQueryAlg.preAux, LinearIsometryEquiv.norm_map, QSDAux.norm_oracle,
      QSDAux.norm_preAux A x k]

lemma QSDAux.isSetDist_Dx {N t d : ℕ} (A : ParallelQueryAlg N t d) (r : ℕ) (x : Cube N)
    (hr1 : 1 ≤ r) (hrd : r ≤ d) : IsSetDist (A.Dx r x) := by
  refine ⟨fun S => Finset.sum_nonneg (fun b _ => sq_nonneg _), ?_⟩
  unfold ParallelQueryAlg.Dx ParallelQueryAlg.wSet
  rw [Finset.sum_fiberwise Finset.univ qset (fun b => ‖(A.psi r x) b‖ ^ 2)]
  have hn : ‖A.psi r x‖ = 1 := by
    unfold ParallelQueryAlg.psi
    rw [dif_pos ⟨hr1, hrd⟩]
    exact QSDAux.norm_preAux A x _ _
  have h2 := EuclideanSpace.norm_eq (A.psi r x)
  rw [hn] at h2
  have h3 : (∑ b, ‖(A.psi r x) b‖ ^ 2) = 1 := by
    have := congrArg (· ^ 2) h2
    simp only [one_pow] at this
    rw [this, Real.sq_sqrt (Finset.sum_nonneg (fun b _ => sq_nonneg _))]
  exact h3


/-- `Π_k (1 − p_k)^{n_k} ≤ exp(−Σ_k n_k p_k)` for `p_k ≤ 1`. -/
lemma QSDAux.prod_le_exp {r : ℕ} (p : Fin r → ℝ) (n : Fin r → ℕ) (hp1 : ∀ k, p k ≤ 1) :
    ∏ k, (1 - p k) ^ n k ≤ Real.exp (-(∑ k, (n k : ℝ) * p k)) := by
  rw [← Finset.sum_neg_distrib, Real.exp_sum]
  refine Finset.prod_le_prod (fun k _ => pow_nonneg (by linarith [hp1 k]) _) (fun k _ => ?_)
  have h1 : 1 - p k ≤ Real.exp (-p k) := by linarith [Real.add_one_le_exp (-p k)]
  calc (1 - p k) ^ n k ≤ Real.exp (-p k) ^ n k := pow_le_pow_left₀ (by linarith [hp1 k]) h1 _
    _ = Real.exp (-((n k : ℝ) * p k)) := by rw [← Real.exp_nat_mul]; ring_nf

/-- `1 − e^{−s} ≥ (1 − e^{−1}) min{1, s}` for `s ≥ 0`. -/
lemma QSDAux.one_sub_exp_ge (s : ℝ) (hs : 0 ≤ s) :
    (1 - Real.exp (-1)) * min 1 s ≤ 1 - Real.exp (-s) := by
  rcases le_or_gt s 1 with h | h
  · rw [min_eq_right h]
    have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-1 : ℝ))
      (show 0 ≤ 1 - s by linarith) hs (by ring)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
    have : s * -1 = -s := by ring
    rw [this] at hconv
    nlinarith [hconv]
  · rw [min_eq_left h.le, mul_one]
    have : Real.exp (-s) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
    linarith

/-- **Claim 7.6** (arXiv:2608.19158v1, p. 27). With `D_x^{(quad,r)}` the product distribution (19),
for all `x, y`: `Pr_{S∼D_x^{(quad,r)}}[x_S ≠ y_S] ≥ (1/3) min{1, (Σ_{r'∈[r]} √Pr_{S∼D_x^{(r')}}[x_S ≠ y_S])²}`. -/
theorem solution : ∀ (N t d : ℕ) (A : ParallelQueryAlg N t d) (x : Cube N) (r : ℕ), 1 ≤ r → r ≤ d →
    ∀ y : Cube N,
      1 / 3 * min 1 ((∑ r' ∈ Finset.Icc 1 r,
          Real.sqrt (prS (A.Dx r' x) (fun S => ∃ i ∈ S, x i ≠ y i))) ^ 2) ≤
        prS (A.Dquad r x) (fun S => ∃ i ∈ S, x i ≠ y i) := by
  intro N t d A x r hr1 hrd y
  classical
  set D : Fin r → SetDist N := fun k => A.Dx (k.val + 1) x with hDdef
  have hDdist : ∀ k : Fin r, IsSetDist (D k) := fun k =>
    QSDAux.isSetDist_Dx A (k.val + 1) x (by omega) (by have := k.isLt; omega)
  set E : Finset (Fin N) → Prop := fun S => ∃ i ∈ S, x i ≠ y i with hEdef
  have hE : UnionPred E := by
    refine ⟨fun S₁ S₂ => ?_, by simp [hEdef]⟩
    simp only [hEdef, Finset.mem_union]
    constructor
    · rintro ⟨i, hi | hi, hne⟩
      · exact Or.inl ⟨i, hi, hne⟩
      · exact Or.inr ⟨i, hi, hne⟩
    · rintro (⟨i, hi, hne⟩ | ⟨i, hi, hne⟩)
      · exact ⟨i, Or.inl hi, hne⟩
      · exact ⟨i, Or.inr hi, hne⟩
  set p : Fin r → ℝ := fun k => prS (D k) E with hpdef
  have hp0 : ∀ k, 0 ≤ p k := fun k => prS_nonneg _ (hDdist k).1 _
  have hp1 : ∀ k, p k ≤ 1 := fun k => prS_le_one _ (hDdist k) _
  set n : Fin r → ℕ := fun k => (r - k.val) ^ 2 with hndef
  set s : ℝ := ∑ k, (n k : ℝ) * p k with hsdef
  have hs0 : 0 ≤ s := Finset.sum_nonneg (fun k _ => mul_nonneg (Nat.cast_nonneg _) (hp0 k))
  -- the probability under the quadratic product distribution
  have hq : prS (A.Dquad r x) E = 1 - ∏ k, (1 - p k) ^ n k := by
    unfold ParallelQueryAlg.Dquad
    exact prS_quadLaw E hE r D hDdist
  have hlow : 1 - Real.exp (-s) ≤ prS (A.Dquad r x) E := by
    rw [hq]
    linarith [QSDAux.prod_le_exp p n hp1]
  -- Proposition 7.8
  set X : ℝ := (∑ k : Fin r, Real.sqrt (p k)) ^ 2 with hXdef
  have h78 : 6 / Real.pi ^ 2 * X ≤ s := by
    have := proposition_7_8 N r D hDdist x y
    have hcast : ∀ k : Fin r, ((r : ℝ) - k) ^ 2 = (n k : ℝ) := by
      intro k
      have hk : k.val ≤ r := k.isLt.le
      simp only [hndef]
      push_cast [Nat.cast_sub hk]
      ring
    simp_rw [hcast] at this
    exact this
  -- reindex the sum over rounds
  have hreindex : ∑ r' ∈ Finset.Icc 1 r, Real.sqrt (prS (A.Dx r' x) E) =
      ∑ k : Fin r, Real.sqrt (p k) := by
    rw [Fin.sum_univ_eq_sum_range (fun k => Real.sqrt (prS (A.Dx (k + 1) x) E)) r]
    rw [← Finset.Ico_add_one_right_eq_Icc, Finset.range_eq_Ico]
    rw [← Finset.sum_Ico_add' (fun r' => Real.sqrt (prS (A.Dx r' x) E)) 0 r 1]
  have hgoal : 1 / 3 * min 1 X ≤ prS (A.Dquad r x) E := by
    have hX0 : 0 ≤ X := sq_nonneg _
    have hpi3 : 3 < Real.pi := Real.pi_gt_three
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    have hc1 : 6 / Real.pi ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]; nlinarith
    have hc0 : 0 ≤ 6 / Real.pi ^ 2 := by positivity
    have hc : (6 : ℝ) / 9.9225 ≤ 6 / Real.pi ^ 2 := by
      apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
      nlinarith
    have he : Real.exp (-1) < 0.3678794412 := Real.exp_neg_one_lt_d9
    have hmin1 : 6 / Real.pi ^ 2 * min 1 X ≤ min 1 s := by
      apply le_min
      · calc 6 / Real.pi ^ 2 * min 1 X ≤ 1 * 1 :=
              mul_le_mul hc1 (min_le_left _ _) (le_min zero_le_one hX0) zero_le_one
          _ = 1 := one_mul 1
      · calc 6 / Real.pi ^ 2 * min 1 X ≤ 6 / Real.pi ^ 2 * X :=
              mul_le_mul_of_nonneg_left (min_le_right _ _) hc0
          _ ≤ s := h78
    have hexp := QSDAux.one_sub_exp_ge s hs0
    have hm0 : 0 ≤ min 1 X := le_min zero_le_one hX0
    have hm1 : min 1 X ≤ 1 := min_le_left _ _
    have hfac : 1 / 3 ≤ (1 - Real.exp (-1)) * (6 / Real.pi ^ 2) := by
      nlinarith
    calc 1 / 3 * min 1 X ≤ ((1 - Real.exp (-1)) * (6 / Real.pi ^ 2)) * min 1 X :=
          mul_le_mul_of_nonneg_right hfac hm0
      _ = (1 - Real.exp (-1)) * (6 / Real.pi ^ 2 * min 1 X) := by ring
      _ ≤ (1 - Real.exp (-1)) * min 1 s :=
          mul_le_mul_of_nonneg_left hmin1 (by linarith)
      _ ≤ 1 - Real.exp (-s) := hexp
      _ ≤ prS (A.Dquad r x) E := hlow
  rw [hreindex]
  exact hgoal
