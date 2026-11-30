-- Prove2me | solution 1 for IdentityTesting39.ExactRadius.up_fixed_block
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:54:42.054867+00:00
-- url     : https://prove2.me/submissions/fb486908-4414-4dc2-8805-1a06b5e3f5c2

import Definitions.hex_49.hex_d0.Def_IdentityTesting39_ExactRadius_PoissonExperiments


open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Nat

namespace UPBlock

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Label counts of a finite sequence. -/
def cnt {N : ℕ} (y : Fin N → ι) : ι → ℕ := fun l => ∑ j, if y j = l then 1 else 0

/-- Remove one unit at label `i`. -/
def dec (X : ι → ℕ) (i : ι) : ι → ℕ := fun l => if l = i then X l - 1 else X l

lemma cons_apply' {N : ℕ} (i : ι) (y : Fin N → ι) :
    (Fin.consEquiv (fun _ => ι)) (i, y) = (Fin.cons i y : Fin (N+1) → ι) := rfl

lemma cnt_cons {N : ℕ} (i : ι) (y : Fin N → ι) (l : ι) :
    cnt (Fin.cons i y : Fin (N+1) → ι) l = cnt y l + if l = i then 1 else 0 := by
  simp only [cnt, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  by_cases h : l = i
  · subst h; simp [add_comm]
  · simp [h, Ne.symm h]

lemma cnt_cons_eq {N : ℕ} (i : ι) (y : Fin N → ι) (X : ι → ℕ) :
    cnt (Fin.cons i y : Fin (N+1) → ι) = X ↔ (1 ≤ X i ∧ cnt y = dec X i) := by
  constructor
  · intro h
    have hi := congrFun h i
    rw [cnt_cons, if_pos rfl] at hi
    refine ⟨by omega, ?_⟩
    funext l
    have hl := congrFun h l
    rw [cnt_cons] at hl
    simp only [dec]
    split_ifs at hl ⊢ <;> omega
  · rintro ⟨h1, h2⟩
    funext l
    rw [cnt_cons, h2]
    simp only [dec]
    split_ifs with hl
    · subst hl; omega
    · rfl

/-- Probability that `N` i.i.d. draws from `p` have count vector `X`. -/
noncomputable def W (p : ι → ℝ) (N : ℕ) (X : ι → ℕ) : ℝ :=
  ∑ y : Fin N → ι, (∏ j, p (y j)) * (if cnt y = X then 1 else 0)

omit [Fintype ι] in
lemma W_zero (p : ι → ℝ) (X : ι → ℕ) [Fintype ι] : W p 0 X = if X = 0 then 1 else 0 := by
  unfold W
  rw [Fintype.sum_unique]
  have : cnt (default : Fin 0 → ι) = 0 := by funext l; simp [cnt]
  rw [this]; simp [eq_comm]

lemma W_succ (p : ι → ℝ) (N : ℕ) (X : ι → ℕ) :
    W p (N+1) X = ∑ i, p i * (if 1 ≤ X i then W p N (dec X i) else 0) := by
  unfold W
  rw [← (Fin.consEquiv (fun _ => ι)).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [cons_apply', Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, cnt_cons_eq]
  split_ifs with hX
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [hX, true_and]; ring
  · rw [mul_zero]
    refine Finset.sum_eq_zero fun y _ => ?_
    simp [hX]

lemma dec_sum (X : ι → ℕ) (i : ι) (h : 1 ≤ X i) :
    ∑ l, dec X i l = (∑ l, X l) - 1 := by
  have h2 : ∑ l, dec X i l + 1 = ∑ l, X l := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), ← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    have : ∑ x ∈ Finset.univ.erase i, dec X i x = ∑ x ∈ Finset.univ.erase i, X x :=
      Finset.sum_congr rfl fun l hl => by simp [dec, Finset.ne_of_mem_erase hl]
    rw [this]; simp [dec]; omega
  omega

lemma W_formula (p : ι → ℝ) (N : ℕ) (X : ι → ℕ) :
    W p N X * ∏ l, ((X l)! : ℝ) =
      if (∑ l, X l) = N then (N ! : ℝ) * ∏ l, p l ^ X l else 0 := by
  induction N generalizing X with
  | zero =>
    rw [W_zero]
    by_cases h : X = 0
    · subst h; simp
    · have : (∑ l, X l) ≠ 0 := by
        intro hs; apply h; funext l
        exact (Finset.sum_eq_zero_iff.mp hs) l (Finset.mem_univ l)
      simp [h, this]
  | succ N ih =>
    rw [W_succ, Finset.sum_mul]
    have term : ∀ i, p i * (if 1 ≤ X i then W p N (dec X i) else 0) *
        ∏ l, ((X l)! : ℝ) =
        if (∑ l, X l) = N + 1 then (X i : ℝ) * ((N ! : ℝ) * ∏ l, p l ^ X l) else 0 := by
      intro i
      by_cases hX : 1 ≤ X i
      · rw [if_pos hX]
        have hXi : dec X i i = X i - 1 := by simp [dec]
        have hfac : ∏ l, ((X l)! : ℝ) = (X i : ℝ) * ∏ l, ((dec X i l)! : ℝ) := by
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
            ← Finset.mul_prod_erase _ (fun l => ((dec X i l)! : ℝ)) (Finset.mem_univ i)]
          have : ∏ x ∈ Finset.univ.erase i, ((dec X i x)! : ℝ) =
              ∏ x ∈ Finset.univ.erase i, ((X x)! : ℝ) :=
            Finset.prod_congr rfl fun l hl => by simp [dec, Finset.ne_of_mem_erase hl]
          rw [this, hXi, ← mul_assoc]
          congr 1
          obtain ⟨k, hk⟩ : ∃ k, X i = k + 1 := ⟨X i - 1, by omega⟩
          rw [hk, Nat.add_sub_cancel, Nat.factorial_succ]; push_cast; ring
        have hpow : p i * ∏ l, p l ^ dec X i l = ∏ l, p l ^ X l := by
          rw [← Finset.mul_prod_erase _ (fun l => p l ^ dec X i l) (Finset.mem_univ i),
            ← Finset.mul_prod_erase _ (fun l => p l ^ X l) (Finset.mem_univ i)]
          have : ∏ x ∈ Finset.univ.erase i, p x ^ dec X i x =
              ∏ x ∈ Finset.univ.erase i, p x ^ X x :=
            Finset.prod_congr rfl fun l hl => by simp [dec, Finset.ne_of_mem_erase hl]
          rw [this, hXi, ← mul_assoc, ← pow_succ']
          congr 2; omega
        rw [hfac]
        have e := ih (dec X i)
        rw [dec_sum X i hX] at e
        have hs : 1 ≤ ∑ l, X l := le_trans hX
          (Finset.single_le_sum (f := X) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
        calc p i * W p N (dec X i) * ((X i : ℝ) * ∏ l, ((dec X i l)! : ℝ))
            = (X i : ℝ) * p i * (W p N (dec X i) * ∏ l, ((dec X i l)! : ℝ)) := by ring
          _ = _ := by
            rw [e]
            by_cases hN : (∑ l, X l) = N + 1
            · rw [if_pos (by omega), if_pos hN, ← hpow]; ring
            · rw [if_neg (by omega), if_neg hN]; ring
      · rw [if_neg hX]
        have : X i = 0 := by omega
        simp [this]
    rw [Finset.sum_congr rfl fun i _ => term i]
    by_cases hN : (∑ l, X l) = N + 1
    · simp only [if_pos hN]
      rw [← Finset.sum_mul]
      have : (∑ i, (X i : ℝ)) = ((N + 1 : ℕ) : ℝ) := by rw [← hN]; push_cast; rfl
      rw [this, Nat.factorial_succ]; push_cast; ring
    · simp [hN]

end UPBlock


open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Nat

namespace UPBlock

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma cnt_le {N : ℕ} (y : Fin N → ι) (l : ι) : cnt y l ≤ N := by
  unfold cnt
  calc (∑ j, if y j = l then 1 else 0) ≤ ∑ _j : Fin N, 1 :=
        Finset.sum_le_sum fun j _ => by split_ifs <;> simp
    _ = N := by simp

/-- The box of count vectors with all entries at most `m`. -/
def box (ι : Type) [Fintype ι] [DecidableEq ι] (m : ℕ) : Finset (ι → ℕ) :=
  Fintype.piFinset fun _ => Finset.range (m+1)

lemma sum_cnt (p : ι → ℝ) {N m : ℕ} (hN : N ≤ m) (g : (ι → ℕ) → ℝ) :
    ∑ y : Fin N → ι, (∏ j, p (y j)) * g (cnt y) = ∑ X ∈ box ι m, W p N X * g X := by
  unfold W
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hy : cnt y ∈ box ι m := by
    simp only [box, Fintype.mem_piFinset, Finset.mem_range]
    intro l; exact Nat.lt_succ_of_le ((cnt_le y l).trans hN)
  rw [Finset.sum_eq_single (cnt y)]
  · simp
  · intro X _ hX; simp [Ne.symm hX]
  · intro h; exact absurd hy h

lemma marg (p : ι → ℝ) (hp : ∑ i, p i = 1) {N : ℕ} (h : (Fin N → ι) → ℝ) :
    ∀ m (hNm : N ≤ m), ∑ x : Fin m → ι, (∏ j, p (x j)) * h (fun j => x (Fin.castLE hNm j)) =
      ∑ y : Fin N → ι, (∏ j, p (y j)) * h y := by
  intro m hNm
  induction m, hNm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [← (Fin.snocEquiv (fun _ => ι)).sum_comp, Fintype.sum_prod_type]
    have : ∀ (i : ι) (x : Fin m → ι),
        (∏ j, p ((Fin.snocEquiv (fun _ => ι)) (i, x) j)) *
          h (fun j => (Fin.snocEquiv (fun _ => ι)) (i, x) (Fin.castLE (Nat.le_succ_of_le hm) j)) =
        p i * ((∏ j, p (x j)) * h (fun j => x (Fin.castLE hm j))) := by
      intro i x
      have e1 : (fun j => (Fin.snocEquiv (fun _ => ι)) (i, x) (Fin.castLE (Nat.le_succ_of_le hm) j))
          = fun j => x (Fin.castLE hm j) := by
        funext j
        have : (Fin.castLE (Nat.le_succ_of_le hm) j : Fin (m+1)) = Fin.castSucc (Fin.castLE hm j) :=
          Fin.ext rfl
        simp only [Fin.snocEquiv, Equiv.coe_fn_mk, this, Fin.snoc_castSucc]
      rw [e1, Fin.prod_univ_castSucc]
      simp only [Fin.snocEquiv, Equiv.coe_fn_mk, Fin.snoc_castSucc, Fin.snoc_last]
      ring
    simp_rw [this, ← Finset.mul_sum, ih, ← Finset.sum_mul, hp, one_mul]

noncomputable def pmr (r : ℝ) (k : ℕ) : ℝ := Real.exp (-r) * r^k / (k)!

lemma pmr_nonneg {r : ℝ} (hr : 0 ≤ r) (k : ℕ) : 0 ≤ pmr r k := by unfold pmr; positivity

/-- Poissonization identity. -/
lemma poissonize (p : ι → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp : ∑ i, p i = 1) (n : ℝ) (m : ℕ)
    (X : ι → ℕ) :
    ∑ N ∈ Finset.range (m+1), pmr n N * W p N X =
      if (∑ l, X l) ≤ m then ∏ l, pmr (n * p l) (X l) else 0 := by
  have hW : ∀ N, W p N X = (if (∑ l, X l) = N then (N ! : ℝ) * ∏ l, p l ^ X l else 0) /
      ∏ l, ((X l)! : ℝ) := by
    intro N
    rw [← W_formula, mul_div_assoc, div_self (Finset.prod_ne_zero_iff.mpr
      fun l _ => by positivity), mul_one]
  simp_rw [hW]
  set S := ∑ l, X l
  have hprod : ∏ l, pmr (n * p l) (X l) =
      Real.exp (-n) * n ^ S * (∏ l, p l ^ X l) / ∏ l, ((X l)! : ℝ) := by
    unfold pmr
    rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, ← Real.exp_sum]
    have e1 : ∑ l, -(n * p l) = -n := by rw [Finset.sum_neg_distrib, ← Finset.mul_sum, hp, mul_one]
    have e2 : ∏ l, (n * p l) ^ X l = n ^ S * ∏ l, p l ^ X l := by
      simp_rw [mul_pow]; rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    rw [e1, e2]; ring
  by_cases hS : S ≤ m
  · rw [if_pos hS, Finset.sum_eq_single S]
    · rw [if_pos rfl, hprod]; unfold pmr
      field_simp
    · intro N _ hN; rw [if_neg (Ne.symm hN)]; simp
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hS)) h
  · rw [if_neg hS]
    refine Finset.sum_eq_zero fun N hN => ?_
    have : S ≠ N := by
      intro h; apply hS; rw [h]; exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hN)
    rw [if_neg this]; simp

end UPBlock


open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Nat
open IdentityTesting39.ExactRadius

namespace UPBlock

variable {ι : Type} [Fintype ι] [DecidableEq ι]

instance instProbPE (n : ℝ) (p : ι → ℝ) : IsProbabilityMeasure (poissonExperiment n p) := by
  unfold poissonExperiment; infer_instance

lemma pe_real_singleton (n : ℝ) (p : ι → ℝ) (hn : 0 ≤ n) (hp0 : ∀ i, 0 ≤ p i) (X : ι → ℕ) :
    (poissonExperiment n p).real {X} = ∏ l, pmr (n * p l) (X l) := by
  rw [measureReal_def, poissonExperiment, Measure.pi_singleton, ENNReal.toReal_prod]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [← measureReal_def, poissonMeasure_real_singleton,
    Real.coe_toNNReal _ (mul_nonneg hn (hp0 l))]
  rfl

lemma pe_real_finset (n : ℝ) (p : ι → ℝ) (hn : 0 ≤ n) (hp0 : ∀ i, 0 ≤ p i) (S : Finset (ι → ℕ)) :
    (poissonExperiment n p).real (S : Set (ι → ℕ)) = ∑ X ∈ S, ∏ l, pmr (n * p l) (X l) := by
  rw [← sum_measureReal_singleton]
  exact Finset.sum_congr rfl fun X _ => pe_real_singleton n p hn hp0 X

lemma key (p : ι → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp : ∑ i, p i = 1) (n : ℝ) (m : ℕ)
    (g : (ι → ℕ) → ℝ) :
    ∑ N : Fin (m+1), pmr n N * ∑ y : Fin N → ι, (∏ j, p (y j)) * g (cnt y) =
      ∑ X ∈ box ι m, (if (∑ l, X l) ≤ m then ∏ l, pmr (n * p l) (X l) else 0) * g X := by
  have h1 : ∀ N : Fin (m+1), ∑ y : Fin N → ι, (∏ j, p (y j)) * g (cnt y) =
      ∑ X ∈ box ι m, W p N X * g X := fun N => sum_cnt p (Nat.lt_succ_iff.mp N.isLt) g
  simp_rw [h1, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun X _ => ?_
  rw [← poissonize p hp0 hp n m X, Finset.sum_mul, ← Fin.sum_univ_eq_sum_range
    (fun N => pmr n N * W p N X * g X)]
  exact Finset.sum_congr rfl fun N _ => by ring

lemma sum_prod_one (p : ι → ℝ) (hp : ∑ i, p i = 1) (N : ℕ) :
    ∑ y : Fin N → ι, ∏ j, p (y j) = 1 := by
  rw [← Fintype.prod_sum (fun (_ : Fin N) (i : ι) => p i)]
  simp [hp]

/-- The simulated Poisson test on a fixed block of `m` observations. -/
noncomputable def ftest (n : ℝ) (m : ℕ) (R : Set (ι → ℕ)) (x : Fin m → ι) : ℝ := by
  classical
  exact ∑ N : Fin (m+1), pmr n N *
    (if cnt (fun j : Fin N => x (Fin.castLE (Nat.lt_succ_iff.mp N.isLt) j)) ∈ R then 1 else 0)

open Classical in
lemma expect_ftest (p : ι → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp : ∑ i, p i = 1) (n : ℝ) (hn : 0 ≤ n)
    (m : ℕ) (R : Set (ι → ℕ)) :
    sampleExpectation p m (ftest n m R) = (poissonExperiment n p).real
      (((box ι m).filter (fun X => (∑ l, X l) ≤ m ∧ X ∈ R) : Finset (ι → ℕ)) : Set (ι → ℕ)) := by
  classical
  rw [pe_real_finset n p hn hp0]
  unfold sampleExpectation ftest
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  have hm : ∀ N : Fin (m+1),
      ∑ x : Fin m → ι, (∏ j, p (x j)) * (pmr n N *
        (if cnt (fun j : Fin N => x (Fin.castLE (Nat.lt_succ_iff.mp N.isLt) j)) ∈ R then 1 else 0)) =
      pmr n N * ∑ y : Fin N → ι, (∏ j, p (y j)) * (if cnt y ∈ R then 1 else 0) := by
    intro N
    rw [← marg p hp (fun y => if cnt y ∈ R then (1:ℝ) else 0) m (Nat.lt_succ_iff.mp N.isLt),
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [Finset.sum_congr rfl fun N _ => hm N, key p hp0 hp n m (fun X => if X ∈ R then 1 else 0),
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun X _ => ?_
  by_cases h1 : (∑ l, X l) ≤ m <;> by_cases h2 : X ∈ R <;> simp [h1, h2]

lemma prob_box (p : ι → ℝ) (hp0 : ∀ i, 0 ≤ p i) (hp : ∑ i, p i = 1) (n : ℝ) (hn : 0 ≤ n)
    (m : ℕ) :
    (poissonExperiment n p).real
      (((box ι m).filter (fun X => (∑ l, X l) ≤ m) : Finset (ι → ℕ)) : Set (ι → ℕ)) =
      ∑ N ∈ Finset.range (m+1), pmr n N := by
  rw [pe_real_finset n p hn hp0, ← Fin.sum_univ_eq_sum_range (fun N => pmr n N)]
  have := key p hp0 hp n m (fun _ => 1)
  simp only [mul_one, sum_prod_one p hp] at this
  rw [this, Finset.sum_filter]

end UPBlock


open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal Nat
open IdentityTesting39.ExactRadius

namespace UPBlock

lemma pmr_hasSum (n : ℝ) (hn : 0 ≤ n) : HasSum (fun k => pmr n k) 1 := by
  have := ProbabilityTheory.hasSum_one_poissonMeasure (Real.toNNReal n)
  rw [Real.coe_toNNReal _ hn] at this
  exact this

lemma pmr_succ (n : ℝ) (k : ℕ) : pmr n (k+1) * ((k:ℝ)+1) = n * pmr n k := by
  unfold pmr
  rw [Nat.factorial_succ]; push_cast
  field_simp
  ring

lemma pmr_hasSum_mean (n : ℝ) (hn : 0 ≤ n) : HasSum (fun k => pmr n k * (k:ℝ)) n := by
  rw [← hasSum_nat_add_iff' 1]
  have h := (pmr_hasSum n hn).mul_left n
  simp only [mul_one] at h
  have e : (fun k : ℕ => pmr n (k+1) * (((k+1 : ℕ) : ℝ))) = fun k => n * pmr n k := by
    funext k; push_cast; rw [pmr_succ]
  have e2 : n - ∑ i ∈ Finset.range 1, pmr n i * (i:ℝ) = n := by simp
  rw [e2]
  exact e ▸ h

lemma tail_bound (n : ℝ) (hn : 0 ≤ n) (m : ℕ) :
    1 - n / (m+1) ≤ ∑ N ∈ Finset.range (m+1), pmr n N ∧
      ∑ N ∈ Finset.range (m+1), pmr n N ≤ 1 := by
  have A := (hasSum_nat_add_iff' (m+1)).mpr (pmr_hasSum n hn)
  have B := (hasSum_nat_add_iff' (m+1)).mpr (pmr_hasSum_mean n hn)
  set S0 := ∑ N ∈ Finset.range (m+1), pmr n N
  set S1 := ∑ N ∈ Finset.range (m+1), pmr n N * (N:ℝ)
  have hS1 : 0 ≤ S1 := Finset.sum_nonneg fun N _ => mul_nonneg (pmr_nonneg hn N) (Nat.cast_nonneg _)
  have hm1 : (0:ℝ) < m + 1 := by positivity
  have hle : 1 - S0 ≤ (n - S1) / (m+1) := by
    refine hasSum_le (fun k => ?_) A (B.div_const ((m:ℝ)+1))
    have h0 := pmr_nonneg hn (k + (m+1))
    rw [le_div_iff₀ hm1]
    have : ((m:ℝ)+1) ≤ ((k + (m+1) : ℕ) : ℝ) := by push_cast; linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)]
    exact mul_le_mul_of_nonneg_left this h0
  have hnn : 0 ≤ 1 - S0 := A.nonneg fun k => pmr_nonneg hn _
  refine ⟨?_, by linarith⟩
  have : (n - S1) / (m+1) ≤ n / (m+1) := div_le_div_of_nonneg_right (by linarith) hm1.le
  linarith

end UPBlock

open UPBlock in
theorem solution {ι : Type} [Fintype ι] (q : ι → ℝ) (ε n : ℝ) (R : Set (ι → ℕ))
    (hq : ProbabilityVector q) (hn : 0 < n)
    (hnull : (poissonExperiment n q R).toReal ≤ 1/5)
    (halt : ∀ p, ProbabilityVector p → ε < FoundationsRL.GeneralDM.totalVariationDiscrete p q →
      (poissonExperiment n p Rᶜ).toReal ≤ 1/10) :
    ∃ m ∈ admissibleSizes q ε, (m : ℝ) ≤ 9*(n+1) := by
  classical
  set m := ⌈8*n⌉₊ with hmdef
  have hm8 : 8*n ≤ (m:ℝ) := Nat.le_ceil _
  have hm9 : (m:ℝ) < 8*n + 1 := Nat.ceil_lt_add_one (by positivity)
  obtain ⟨tl, tu⟩ := tail_bound n hn.le m
  have htail : 7/8 ≤ ∑ N ∈ Finset.range (m+1), pmr n N := by
    have : n / (m+1) ≤ 1/8 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    linarith
  refine ⟨m, ⟨ftest n m R, ?_, ?_, ?_⟩, by linarith⟩
  · intro x
    unfold ftest
    constructor
    · exact Finset.sum_nonneg fun N _ => mul_nonneg (pmr_nonneg hn.le _) (by split_ifs <;> norm_num)
    · calc _ ≤ ∑ N : Fin (m+1), pmr n N := Finset.sum_le_sum fun N _ => by
              have := pmr_nonneg hn.le N
              split_ifs <;> simp [this]
        _ = ∑ N ∈ Finset.range (m+1), pmr n N := Fin.sum_univ_eq_sum_range (fun N => pmr n N) _
        _ ≤ 1 := tu
  · rw [expect_ftest q hq.1 hq.2 n hn.le m R]
    refine le_trans (measureReal_mono ?_) (hnull.trans (by norm_num))
    intro X hX
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hX
    exact hX.2.2
  · intro p hp hpε
    have h1 : sampleExpectation p m (fun x => 1 - ftest n m R x) =
        1 - sampleExpectation p m (ftest n m R) := by
      unfold sampleExpectation
      simp_rw [mul_sub, mul_one]
      rw [Finset.sum_sub_distrib, sum_prod_one p hp.2]
    rw [h1, expect_ftest p hp.1 hp.2 n hn.le m R]
    have hB := prob_box p hp.1 hp.2 n hn.le m
    have hsub : (((box ι m).filter (fun X => (∑ l, X l) ≤ m) : Finset (ι → ℕ)) : Set (ι → ℕ)) ⊆
        (((box ι m).filter (fun X => (∑ l, X l) ≤ m ∧ X ∈ R) : Finset (ι → ℕ)) : Set (ι → ℕ)) ∪ Rᶜ := by
      intro X hX
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hX
      by_cases hR : X ∈ R
      · left; simp only [Finset.coe_filter, Set.mem_ofPred_eq]; exact ⟨hX.1, hX.2, hR⟩
      · right; exact hR
    have u := (measureReal_mono (μ := poissonExperiment n p) hsub).trans
      (measureReal_union_le _ _)
    have ha := halt p hp hpε
    change (poissonExperiment n p).real Rᶜ ≤ 1/10 at ha
    linarith
