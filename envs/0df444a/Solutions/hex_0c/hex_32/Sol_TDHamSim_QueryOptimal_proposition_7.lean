-- Prove2me | solution 1 for TDHamSim.QueryOptimal.proposition_7
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:46:56.777992+00:00
-- url     : https://prove2.me/submissions/16babec1-cd1e-41fe-972f-0f3c7ae713f9

import Mathlib
import Definitions.hex_f7.hex_9d.Def_TDHamSim_QueryOptimal_LCU
import Theorems.hex_3e.hex_54.Thm_TDHamSim_QueryOptimal_lemma_6

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open scoped Matrix.Norms.L2Operator
open TDHamSim.QueryOptimal

section schur

variable {J : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]

/-- The `(r, j)` block of a matrix on `Fin J × κ`. -/
private def blk (X : Matrix (Fin J × κ) (Fin J × κ) ℂ) (r j : Fin J) : Matrix κ κ ℂ :=
  fun u v => X (r, u) (j, v)

private lemma blk_mul (X Y : Matrix (Fin J × κ) (Fin J × κ) ℂ) (r j : Fin J) :
    blk (X * Y) r j = ∑ k, blk X r k * blk Y k j := by
  ext u v
  simp only [blk, Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type]

/-- Schur's test for block matrices. -/
private lemma schur (X : Matrix (Fin J × κ) (Fin J × κ) ℂ) (R : ℝ) (hR : 0 ≤ R)
    (hrow : ∀ r, ∑ j, ‖blk X r j‖ ≤ R) (hcol : ∀ j, ∑ r, ‖blk X r j‖ ≤ R) : ‖X‖ ≤ R := by
  rw [Matrix.cstar_norm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ hR
  intro v
  set f : Fin J × κ → ℂ := v.ofLp with hf
  have hv' : (Matrix.toEuclideanCLM (n := Fin J × κ) (𝕜 := ℂ) X) v = WithLp.toLp 2 (X.mulVec f) := by
    have : v = WithLp.toLp 2 f := (WithLp.toLp_ofLp (p := 2) v).symm
    rw [this]
    exact Matrix.toEuclideanCLM_toLp X f
  rw [hv']
  -- block vectors
  set fb : Fin J → κ → ℂ := fun j u => f (j, u) with hfb
  set vb : Fin J → EuclideanSpace ℂ κ := fun j => WithLp.toLp 2 (fb j) with hvb
  set b : Fin J → Fin J → ℝ := fun r j => ‖blk X r j‖ with hb
  set y : Fin J → ℝ := fun j => ‖vb j‖ with hy
  have hb0 : ∀ r j, 0 ≤ b r j := fun r j => norm_nonneg _
  have hv : ‖v‖ ^ 2 = ∑ j, y j ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    congr 1; funext j
    simp only [hy, hvb, EuclideanSpace.norm_sq_eq, hfb, hf]
  set w : Fin J → EuclideanSpace ℂ κ := fun r => ∑ j, WithLp.toLp 2 ((blk X r j).mulVec (fb j)) with hw
  have hXv : ‖(WithLp.toLp 2 (X.mulVec f) : EuclideanSpace ℂ (Fin J × κ))‖ ^ 2 = ∑ r, ‖w r‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    congr 1; funext r
    rw [EuclideanSpace.norm_sq_eq]
    congr 1; funext u
    congr 2
    simp only [hw, WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_toLp]
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, blk, hfb]
  have hwr : ∀ r, ‖w r‖ ≤ ∑ j, b r j * y j := by
    intro r
    calc ‖w r‖ ≤ ∑ j, ‖(WithLp.toLp 2 ((blk X r j).mulVec (fb j)) : EuclideanSpace ℂ κ)‖ := norm_sum_le _ _
      _ ≤ ∑ j, b r j * y j := by
          apply Finset.sum_le_sum
          intro j _
          exact Matrix.l2_opNorm_mulVec (blk X r j) (vb j)
  have hcs : ∀ r, (∑ j, b r j * y j) ^ 2 ≤ R * ∑ j, b r j * y j ^ 2 := by
    intro r
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => Real.sqrt (b r j))
      (fun j => Real.sqrt (b r j) * y j)
    have e1 : ∀ j, Real.sqrt (b r j) * (Real.sqrt (b r j) * y j) = b r j * y j := by
      intro j; rw [← mul_assoc, Real.mul_self_sqrt (hb0 r j)]
    have e2 : ∀ j, Real.sqrt (b r j) ^ 2 = b r j := fun j => Real.sq_sqrt (hb0 r j)
    have e3 : ∀ j, (Real.sqrt (b r j) * y j) ^ 2 = b r j * y j ^ 2 := by
      intro j; rw [mul_pow, e2]
    simp only [e1, e2, e3] at this
    refine this.trans ?_
    apply mul_le_mul_of_nonneg_right (hrow r)
    exact Finset.sum_nonneg (fun j _ => mul_nonneg (hb0 r j) (sq_nonneg _))
  have hsq : ‖(WithLp.toLp 2 (X.mulVec f) : EuclideanSpace ℂ (Fin J × κ))‖ ^ 2 ≤ (R * ‖v‖) ^ 2 := by
    rw [hXv, mul_pow, hv]
    calc ∑ r, ‖w r‖ ^ 2 ≤ ∑ r, (∑ j, b r j * y j) ^ 2 := by
          apply Finset.sum_le_sum; intro r _
          exact pow_le_pow_left₀ (norm_nonneg _) (hwr r) 2
      _ ≤ ∑ r, R * ∑ j, b r j * y j ^ 2 := Finset.sum_le_sum (fun r _ => hcs r)
      _ = R * ∑ j, (∑ r, b r j) * y j ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          congr 1; apply Finset.sum_congr rfl; intro j _; rw [Finset.sum_mul]
      _ ≤ R * ∑ j, R * y j ^ 2 := by
          apply mul_le_mul_of_nonneg_left _ hR
          apply Finset.sum_le_sum; intro j _
          exact mul_le_mul_of_nonneg_right (hcol j) (sq_nonneg _)
      _ = R ^ 2 * ∑ j, y j ^ 2 := by rw [← Finset.mul_sum]; ring
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by norm_num : (2 : ℕ) ≠ 0)).1 hsq

end schur

section lowtri

variable {J : ℕ}

/-- The lower-triangular all-ones matrix. -/
private def Lt : Matrix (Fin J) (Fin J) ℝ := fun r k => if k ≤ r then 1 else 0

private lemma sum_fin_range (g : ℕ → ℝ) : ∑ k : Fin J, g k.val = ∑ i ∈ Finset.range J, g i :=
  Fin.sum_univ_eq_sum_range g J

private lemma sum_Icc_fin (f : ℕ → ℝ) (j r : Fin J) (hjr : j ≤ r) :
    ∑ k : Fin J, (if j ≤ k ∧ k ≤ r then f (k.val - j.val) else 0) =
      ∑ i ∈ Finset.range (r.val - j.val + 1), f i := by
  have e : ∀ k : Fin J, (if j ≤ k ∧ k ≤ r then f (k.val - j.val) else 0) =
      (fun i : ℕ => if j.val ≤ i ∧ i ≤ r.val then f (i - j.val) else 0) k.val := by
    intro k; simp only [Fin.le_def]
  rw [Finset.sum_congr rfl (fun k _ => e k),
    sum_fin_range (fun i : ℕ => if j.val ≤ i ∧ i ≤ r.val then f (i - j.val) else 0), ← Finset.sum_filter]
  have hset : (Finset.range J).filter (fun i => j.val ≤ i ∧ i ≤ r.val) = Finset.Ico j.val (r.val + 1) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    constructor
    · rintro ⟨_, h1, h2⟩; exact ⟨h1, by omega⟩
    · rintro ⟨h1, h2⟩; exact ⟨by have := r.isLt; omega, h1, by omega⟩
  rw [hset, Finset.sum_Ico_eq_sum_range]
  have : r.val + 1 - j.val = r.val - j.val + 1 := by have : j.val ≤ r.val := hjr; omega
  rw [this]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  omega

private lemma Lt_pow (p : ℕ) (r j : Fin J) :
    ((Lt : Matrix (Fin J) (Fin J) ℝ) ^ (p + 1)) r j =
      if j ≤ r then ((r.val - j.val + p).choose p : ℝ) else 0 := by
  induction p generalizing r j with
  | zero => simp [Lt]
  | succ p ih =>
    rw [pow_succ', Matrix.mul_apply]
    simp_rw [ih]
    have e : ∀ k : Fin J, Lt r k * (if j ≤ k then ((k.val - j.val + p).choose p : ℝ) else 0) =
        if j ≤ k ∧ k ≤ r then (((k.val - j.val) + p).choose p : ℝ) else 0 := by
      intro k
      simp only [Lt]
      by_cases h1 : k ≤ r <;> by_cases h2 : j ≤ k <;> simp [h1, h2]
    simp_rw [e]
    by_cases hjr : j ≤ r
    · rw [sum_Icc_fin (fun i => ((i + p).choose p : ℝ)) j r hjr, if_pos hjr]
      have := Nat.sum_range_add_choose (r.val - j.val) p
      rw [← Nat.cast_sum] at *
      rw [this]
      congr 2
    · rw [if_neg hjr]
      apply Finset.sum_eq_zero
      intro k _
      have : ¬ (j ≤ k ∧ k ≤ r) := fun h => hjr (h.1.trans h.2)
      simp [this]

private lemma Lt_pow_nonneg (q : ℕ) (r j : Fin J) : 0 ≤ ((Lt : Matrix (Fin J) (Fin J) ℝ) ^ q) r j := by
  induction q generalizing r j with
  | zero => rw [pow_zero, Matrix.one_apply]; positivity
  | succ q ih =>
    rw [pow_succ', Matrix.mul_apply]
    apply Finset.sum_nonneg
    intro k _
    apply mul_nonneg _ (ih k j)
    simp only [Lt]; split_ifs <;> norm_num

private lemma Lt_row (p : ℕ) (r : Fin J) :
    ∑ j, ((Lt : Matrix (Fin J) (Fin J) ℝ) ^ (p + 1)) r j ≤ ((J - 1 + (p + 1)).choose (p + 1) : ℝ) := by
  simp_rw [Lt_pow]
  have e : ∀ j : Fin J, (if j ≤ r then ((r.val - j.val + p).choose p : ℝ) else 0) =
      (fun i : ℕ => if i ≤ r.val then (((r.val - i + p).choose p : ℕ) : ℝ) else 0) j.val := by
    intro j; simp only [Fin.le_def]
  rw [Finset.sum_congr rfl (fun j _ => e j),
    sum_fin_range (fun i : ℕ => if i ≤ r.val then (((r.val - i + p).choose p : ℕ) : ℝ) else 0),
    ← Finset.sum_filter]
  have hset : (Finset.range J).filter (fun i => i ≤ r.val) = Finset.range (r.val + 1) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨_, h⟩; omega
    · intro h; exact ⟨by have := r.isLt; omega, by omega⟩
  rw [hset]
  have hrefl := Finset.sum_range_reflect (fun i => (((i + p).choose p : ℕ) : ℝ)) (r.val + 1)
  have e2 : ∀ i ∈ Finset.range (r.val + 1), ((((r.val - i) + p).choose p : ℕ) : ℝ) =
      ((((r.val + 1 - 1 - i) + p).choose p : ℕ) : ℝ) := by
    intro i _; congr 3
  rw [Finset.sum_congr rfl e2, hrefl, ← Nat.cast_sum, Nat.sum_range_add_choose]
  have hr : r.val + p + 1 ≤ J - 1 + (p + 1) := by have := r.isLt; omega
  exact_mod_cast Nat.choose_le_choose (p + 1) hr

private lemma Lt_col (p : ℕ) (j : Fin J) :
    ∑ r, ((Lt : Matrix (Fin J) (Fin J) ℝ) ^ (p + 1)) r j ≤ ((J - 1 + (p + 1)).choose (p + 1) : ℝ) := by
  simp_rw [Lt_pow]
  have e : ∀ r : Fin J, (if j ≤ r then ((r.val - j.val + p).choose p : ℝ) else 0) =
      (fun i : ℕ => if j.val ≤ i then (((i - j.val + p).choose p : ℕ) : ℝ) else 0) r.val := by
    intro r; simp only [Fin.le_def]
  rw [Finset.sum_congr rfl (fun r _ => e r),
    sum_fin_range (fun i : ℕ => if j.val ≤ i then (((i - j.val + p).choose p : ℕ) : ℝ) else 0),
    ← Finset.sum_filter]
  have hset : (Finset.range J).filter (fun i => j.val ≤ i) = Finset.Ico j.val J := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    tauto
  rw [hset, Finset.sum_Ico_eq_sum_range]
  have e2 : ∀ i ∈ Finset.range (J - j.val), ((((j.val + i - j.val) + p).choose p : ℕ) : ℝ) =
      (((i + p).choose p : ℕ) : ℝ) := by
    intro i _; congr 3; omega
  rw [Finset.sum_congr rfl e2]
  have hJ : J - j.val = (J - j.val - 1) + 1 := by have := j.isLt; omega
  rw [hJ, ← Nat.cast_sum, Nat.sum_range_add_choose]
  have hr : J - j.val - 1 + p + 1 ≤ J - 1 + (p + 1) := by omega
  exact_mod_cast Nat.choose_le_choose (p + 1) hr

end lowtri

section powbound

variable {J : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]

private lemma pow_blk (Q : Matrix (Fin J × κ) (Fin J × κ) ℂ) (b : ℝ) (hb : 0 ≤ b)
    (hQ : ∀ r k, ‖blk Q r k‖ ≤ b * (Lt : Matrix (Fin J) (Fin J) ℝ) r k) :
    ∀ p : ℕ, ∀ r j, ‖blk (Q ^ (p + 1)) r j‖ ≤ b ^ (p + 1) * ((Lt : Matrix (Fin J) (Fin J) ℝ) ^ (p + 1)) r j := by
  intro p
  induction p with
  | zero => intro r j; simpa using hQ r j
  | succ p ih =>
    intro r j
    rw [pow_succ' Q (p + 1), blk_mul, pow_succ' (Lt : Matrix (Fin J) (Fin J) ℝ) (p + 1), Matrix.mul_apply]
    calc ‖∑ k, blk Q r k * blk (Q ^ (p + 1)) k j‖
        ≤ ∑ k, ‖blk Q r k‖ * ‖blk (Q ^ (p + 1)) k j‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum (fun k _ => norm_mul_le _ _))
      _ ≤ ∑ k, (b * Lt r k) * (b ^ (p + 1) * ((Lt : Matrix (Fin J) (Fin J) ℝ) ^ (p + 1)) k j) := by
          apply Finset.sum_le_sum
          intro k _
          apply mul_le_mul (hQ r k) (ih k j) (norm_nonneg _)
          have : 0 ≤ (Lt : Matrix (Fin J) (Fin J) ℝ) r k := by simp only [Lt]; split_ifs <;> norm_num
          positivity
      _ = b ^ (p + 1 + 1) * ∑ k, Lt r k * ((Lt : Matrix (Fin J) (Fin J) ℝ) ^ (p + 1)) k j := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro k _
          ring

private lemma pow_norm (Q : Matrix (Fin J × κ) (Fin J × κ) ℂ) (b : ℝ) (hb : 0 ≤ b)
    (hQ : ∀ r k, ‖blk Q r k‖ ≤ b * (Lt : Matrix (Fin J) (Fin J) ℝ) r k) (p : ℕ) :
    ‖Q ^ (p + 1)‖ ≤ b ^ (p + 1) * ((J - 1 + (p + 1)).choose (p + 1) : ℝ) := by
  have hpb := pow_blk Q b hb hQ p
  apply schur _ _ (by positivity)
  · intro r
    calc ∑ j, ‖blk (Q ^ (p + 1)) r j‖
        ≤ ∑ j, b ^ (p + 1) * ((Lt : Matrix (Fin J) (Fin J) ℝ) ^ (p + 1)) r j :=
          Finset.sum_le_sum (fun j _ => hpb r j)
      _ = b ^ (p + 1) * ∑ j, ((Lt : Matrix (Fin J) (Fin J) ℝ) ^ (p + 1)) r j := by rw [Finset.mul_sum]
      _ ≤ b ^ (p + 1) * ((J - 1 + (p + 1)).choose (p + 1) : ℝ) :=
          mul_le_mul_of_nonneg_left (Lt_row p r) (by positivity)
  · intro j
    calc ∑ r, ‖blk (Q ^ (p + 1)) r j‖
        ≤ ∑ r, b ^ (p + 1) * ((Lt : Matrix (Fin J) (Fin J) ℝ) ^ (p + 1)) r j :=
          Finset.sum_le_sum (fun r _ => hpb r j)
      _ = b ^ (p + 1) * ∑ r, ((Lt : Matrix (Fin J) (Fin J) ℝ) ^ (p + 1)) r j := by rw [Finset.mul_sum]
      _ ≤ b ^ (p + 1) * ((J - 1 + (p + 1)).choose (p + 1) : ℝ) :=
          mul_le_mul_of_nonneg_left (Lt_col p j) (by positivity)

end powbound


section blocks

variable {J : ℕ} {κ : Type} [Fintype κ] [DecidableEq κ]

private lemma blk_add (X Y : Matrix (Fin J × κ) (Fin J × κ) ℂ) (r j : Fin J) :
    blk (X + Y) r j = blk X r j + blk Y r j := rfl
private lemma blk_sub (X Y : Matrix (Fin J × κ) (Fin J × κ) ℂ) (r j : Fin J) :
    blk (X - Y) r j = blk X r j - blk Y r j := rfl
private lemma blk_smul (c : ℂ) (X : Matrix (Fin J × κ) (Fin J × κ) ℂ) (r j : Fin J) :
    blk (c • X) r j = c • blk X r j := rfl

/-- Majorants multiply like real matrices. -/
private lemma maj_mul (X Y : Matrix (Fin J × κ) (Fin J × κ) ℂ) (A B : Matrix (Fin J) (Fin J) ℝ)
    (hA0 : ∀ r k, 0 ≤ A r k) (hX : ∀ r k, ‖blk X r k‖ ≤ A r k) (hY : ∀ k j, ‖blk Y k j‖ ≤ B k j) :
    ∀ r j, ‖blk (X * Y) r j‖ ≤ (A * B) r j := by
  intro r j
  rw [blk_mul, Matrix.mul_apply]
  calc ‖∑ k, blk X r k * blk Y k j‖ ≤ ∑ k, ‖blk X r k‖ * ‖blk Y k j‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum (fun k _ => norm_mul_le _ _))
    _ ≤ ∑ k, A r k * B k j := by
        apply Finset.sum_le_sum
        intro k _
        exact mul_le_mul (hX r k) (hY k j) (norm_nonneg _) (hA0 r k)

private lemma unit_norm_le {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ)
    (h : star M * M = 1) : ‖M‖ ≤ 1 := by
  have h1 : ‖M‖ * ‖M‖ = ‖(1 : Matrix ι ι ℂ)‖ := by
    rw [← CStarRing.norm_star_mul_self, h]
  have h2 : ‖(1 : Matrix ι ι ℂ)‖ = ‖(1 : Matrix ι ι ℂ)‖ * ‖(1 : Matrix ι ι ℂ)‖ := by
    have := CStarRing.norm_star_mul_self (x := (1 : Matrix ι ι ℂ))
    rw [star_one, one_mul] at this
    exact this
  have h3 : ‖(1 : Matrix ι ι ℂ)‖ ≤ 1 := by nlinarith [norm_nonneg (1 : Matrix ι ι ℂ)]
  nlinarith [norm_nonneg M]

end blocks

section structure6

variable {a n m : ℕ}

private lemma iota_ct_iota : (iota a n).conjTranspose * iota a n = 1 := by
  ext s s'
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, iota]
  by_cases hss : s = s'
  · subst hss
    rw [Finset.sum_eq_single ((fun _ => false), s)]
    · simp
    · intro b _ hb
      by_cases h : b.1 = (fun _ => false) ∧ b.2 = s
      · exact absurd (Prod.ext h.1 h.2) hb
      · simp [h]
    · simp
  · rw [Finset.sum_eq_zero]
    · simp [hss]
    · intro b _
      by_cases h1 : b.1 = (fun _ => false) ∧ b.2 = s
      · have : ¬ (b.1 = (fun _ => false) ∧ b.2 = s') := by
          intro h2; exact hss (h1.2.symm.trans h2.2)
        simp [h1, this, hss]
      · simp [h1]

private lemma ancProj_norm : ‖ancProj a n‖ ≤ 1 := by
  have hι : ‖iota a n‖ ≤ 1 := by
    have h := Matrix.l2_opNorm_conjTranspose_mul_self (iota a n)
    rw [iota_ct_iota] at h
    have h3 : ‖(1 : Matrix (Bits n) (Bits n) ℂ)‖ ≤ 1 := by
      have h2 : ‖(1 : Matrix (Bits n) (Bits n) ℂ)‖ = ‖(1 : Matrix (Bits n) (Bits n) ℂ)‖ * ‖(1 : Matrix (Bits n) (Bits n) ℂ)‖ := by
        have := CStarRing.norm_star_mul_self (x := (1 : Matrix (Bits n) (Bits n) ℂ))
        rw [star_one, one_mul] at this
        exact this
      nlinarith [norm_nonneg (1 : Matrix (Bits n) (Bits n) ℂ)]
    nlinarith [norm_nonneg (iota a n)]
  unfold ancProj
  calc ‖iota a n * (iota a n).conjTranspose‖ ≤ ‖iota a n‖ * ‖(iota a n).conjTranspose‖ :=
        Matrix.l2_opNorm_mul _ _
    _ = ‖iota a n‖ * ‖iota a n‖ := by rw [Matrix.l2_opNorm_conjTranspose]
    _ ≤ 1 * 1 := by gcongr
    _ = 1 := one_mul 1

/-- The real coefficient pattern of `Δ`. -/
private noncomputable def Dco (J : ℕ) (w : ℝ) : Matrix (Fin J) (Fin J) ℝ := fun r k =>
  if r = k then 1 - cosine w else if k < r then sine w ^ 2 * cosine w ^ (r.val - k.val - 1) else 0

private lemma blk_delta (J : ℕ) (w : ℝ) (r k : Fin J) :
    blk (delta J a n w) r k = ((Dco J w r k : ℝ) : ℂ) • ancProj a n := by
  ext u v
  simp only [blk, delta, Dco, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> push_cast <;> ring

private lemma blk_hamT (J : ℕ) (O : Fin J → Mat (Bits a × Bits n)) (r k : Fin J) :
    blk (hamT O) r k = if r = k then O r else 0 := by
  ext u v
  simp only [blk, hamT]
  split_ifs with h
  · subst h; rfl
  · rfl

private lemma hamT_sq (J : ℕ) (O : Fin J → Mat (Bits a × Bits n)) (hO : ∀ j, O j * O j = 1) :
    hamT O * hamT O = 1 := by
  ext x y
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [hamT]
  rw [Finset.sum_eq_single x.1]
  · simp only [if_true]
    by_cases hxy : x.1 = y.1
    · simp only [hxy, if_true]
      have h1 : (∑ j, O y.1 x.2 j * O y.1 j y.2) = (1 : Mat (Bits a × Bits n)) x.2 y.2 := by
        rw [← hO y.1, Matrix.mul_apply]
      rw [h1]
      by_cases h2 : x.2 = y.2
      · have : x = y := Prod.ext hxy h2
        subst this
        rw [Matrix.one_apply_eq, Matrix.one_apply_eq]
      · have : x ≠ y := fun h => h2 (congrArg Prod.snd h)
        rw [Matrix.one_apply_ne h2, Matrix.one_apply_ne this]
    · simp only [hxy, if_false, mul_zero, Finset.sum_const_zero]
      rw [Matrix.one_apply_ne (fun h => hxy (congrArg Prod.fst h))]
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

end structure6

section scalar6

variable (w : ℝ) (hw : 0 < w) (hw1 : w ≤ 1)

include hw hw1 in
private lemma cos_facts : 0 < cosine w ∧ cosine w < 1 ∧ 1 - cosine w ≤ w ∧ 1 - cosine w ≤ 1 ∧
    sine w ^ 2 ≤ 2 * (1 - cosine w) := by
  have h1 : 0 < 1 + w / 2 := by linarith
  have hc : cosine w = (1 - w / 2) / (1 + w / 2) := rfl
  have ha : 1 - cosine w = w / (1 + w / 2) := by rw [hc]; field_simp; try ring
  have hs : sine w ^ 2 = 2 * w / (1 + w / 2) ^ 2 := by
    unfold sine
    rw [div_pow, Real.sq_sqrt (by linarith)]
  refine ⟨by rw [hc]; apply div_pos <;> linarith, ?_, ?_, ?_, ?_⟩
  · rw [hc, div_lt_one h1]; linarith
  · rw [ha, div_le_iff₀ h1]; nlinarith
  · rw [ha, div_le_iff₀ h1]; linarith
  · rw [hs, ha]
    rw [div_le_iff₀ (by positivity)]
    have : 2 * (w / (1 + w / 2)) * (1 + w / 2) ^ 2 = 2 * w * (1 + w / 2) := by field_simp; try ring
    rw [this]
    nlinarith

end scalar6

section Dbounds

variable {J : ℕ} (w : ℝ) (hw : 0 < w) (hw1 : w ≤ 1)

include hw hw1 in
private lemma Dco_nonneg (r k : Fin J) : 0 ≤ Dco J w r k := by
  obtain ⟨hc0, hc1, _, _, _⟩ := cos_facts w hw hw1
  simp only [Dco]
  split_ifs
  · linarith
  · positivity
  · exact le_refl 0

include hw hw1 in
private lemma Dco_le (r k : Fin J) : Dco J w r k ≤ 2 * (1 - cosine w) * (Lt : Matrix (Fin J) (Fin J) ℝ) r k := by
  obtain ⟨hc0, hc1, _, _, hs⟩ := cos_facts w hw hw1
  by_cases h1 : r = k
  · subst h1
    simp only [Dco, Lt, if_true, le_refl, mul_one]
    linarith
  · by_cases h2 : k < r
    · simp only [Dco, Lt, h1, h2, h2.le, if_true, if_false, mul_one]
      have : cosine w ^ (r.val - k.val - 1) ≤ 1 := pow_le_one₀ hc0.le hc1.le
      have hs0 : 0 ≤ sine w ^ 2 := sq_nonneg _
      nlinarith
    · simp only [Dco, h1, h2, if_false]
      have : 0 ≤ (Lt : Matrix (Fin J) (Fin J) ℝ) r k := by simp only [Lt]; split_ifs <;> norm_num
      have : 0 ≤ 1 - cosine w := by linarith
      positivity

include hw hw1 in
private lemma Dco_row (r : Fin J) : ∑ l, Dco J w r l ≤ 3 := by
  obtain ⟨hc0, hc1, ha, ha1, hs⟩ := cos_facts w hw hw1
  have e : ∀ l : Fin J, Dco J w r l = (if r = l then 1 - cosine w else 0) +
      (fun i : ℕ => if i < r.val then sine w ^ 2 * cosine w ^ (r.val - i - 1) else 0) l.val := by
    intro l
    simp only [Dco]
    by_cases h1 : r = l
    · subst h1; simp
    · simp only [h1, if_false, zero_add, Fin.lt_def]
  rw [Finset.sum_congr rfl (fun l _ => e l), Finset.sum_add_distrib, Finset.sum_ite_eq,
    if_pos (Finset.mem_univ _),
    sum_fin_range (fun i : ℕ => if i < r.val then sine w ^ 2 * cosine w ^ (r.val - i - 1) else 0),
    ← Finset.sum_filter]
  have hset : (Finset.range J).filter (fun i => i < r.val) = Finset.range r.val := by
    ext i; simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨_, h⟩; exact h
    · intro h; exact ⟨by have := r.isLt; omega, h⟩
  rw [hset, ← Finset.mul_sum]
  have hrefl := Finset.sum_range_reflect (fun i => cosine w ^ i) r.val
  have e2 : ∀ i ∈ Finset.range r.val, cosine w ^ (r.val - i - 1) = cosine w ^ (r.val - 1 - i) := by
    intro i _; congr 1; omega
  rw [Finset.sum_congr rfl e2, hrefl]
  have hne : cosine w - 1 ≠ 0 := by linarith
  have hne' : 1 - cosine w ≠ 0 := by linarith
  have hgeom : ∑ i ∈ Finset.range r.val, cosine w ^ i ≤ 1 / (1 - cosine w) := by
    rw [geom_sum_eq hc1.ne, le_div_iff₀ (by linarith)]
    have : 0 ≤ cosine w ^ r.val := pow_nonneg hc0.le _
    have h2 : (cosine w ^ r.val - 1) / (cosine w - 1) * (1 - cosine w) = 1 - cosine w ^ r.val := by
      rw [div_mul_eq_mul_div, div_eq_iff hne]; ring
    rw [h2]; linarith
  have h3 : sine w ^ 2 * ∑ i ∈ Finset.range r.val, cosine w ^ i ≤ 2 := by
    calc sine w ^ 2 * ∑ i ∈ Finset.range r.val, cosine w ^ i
        ≤ 2 * (1 - cosine w) * (1 / (1 - cosine w)) := by
          apply mul_le_mul hs hgeom (Finset.sum_nonneg (fun i _ => pow_nonneg hc0.le i)) (by linarith)
      _ = 2 := by rw [mul_one_div, mul_div_assoc, div_self hne', mul_one]
  linarith

include hw hw1 in
private lemma DD_le (r k : Fin J) :
    ((Dco J w) * (Dco J w)) r k ≤ 6 * (1 - cosine w) * (Lt : Matrix (Fin J) (Fin J) ℝ) r k := by
  obtain ⟨hc0, hc1, ha, ha1, hs⟩ := cos_facts w hw hw1
  rw [Matrix.mul_apply]
  by_cases hkr : k ≤ r
  · have hL : (Lt : Matrix (Fin J) (Fin J) ℝ) r k = 1 := by simp [Lt, hkr]
    rw [hL, mul_one]
    calc ∑ l, Dco J w r l * Dco J w l k ≤ ∑ l, Dco J w r l * (2 * (1 - cosine w)) := by
          apply Finset.sum_le_sum
          intro l _
          apply mul_le_mul_of_nonneg_left _ (Dco_nonneg w hw hw1 r l)
          have := Dco_le w hw hw1 l k
          have hL1 : (Lt : Matrix (Fin J) (Fin J) ℝ) l k ≤ 1 := by simp only [Lt]; split_ifs <;> norm_num
          nlinarith
      _ = 2 * (1 - cosine w) * ∑ l, Dco J w r l := by rw [← Finset.sum_mul]; ring
      _ ≤ 2 * (1 - cosine w) * 3 := by
          apply mul_le_mul_of_nonneg_left (Dco_row w hw hw1 r); linarith
      _ = 6 * (1 - cosine w) := by ring
  · have hL : (Lt : Matrix (Fin J) (Fin J) ℝ) r k = 0 := by simp [Lt, hkr]
    rw [hL, mul_zero]
    apply le_of_eq
    apply Finset.sum_eq_zero
    intro l _
    simp only [Dco]
    by_cases h1 : l ≤ r
    · have h2 : ¬ k ≤ l := fun h => hkr (h.trans h1)
      have h3 : l ≠ k := fun h => h2 (h ▸ le_refl l)
      have h4 : ¬ k < l := fun h => h2 h.le
      simp [h3, h4]
    · have h3 : r ≠ l := fun h => h1 (h ▸ le_refl r)
      have h4 : ¬ l < r := fun h => h1 h.le
      simp [h3, h4]

end Dbounds

section assemble

private lemma mat_nonneg_mul {J : ℕ} (A B : Matrix (Fin J) (Fin J) ℝ) (hA : ∀ r k, 0 ≤ A r k)
    (hB : ∀ r k, 0 ≤ B r k) : ∀ r k, 0 ≤ (A * B) r k := by
  intro r k
  rw [Matrix.mul_apply]
  exact Finset.sum_nonneg (fun l _ => mul_nonneg (hA r l) (hB l k))

private lemma one_nonneg' {J : ℕ} : ∀ r k : Fin J, 0 ≤ (1 : Matrix (Fin J) (Fin J) ℝ) r k := by
  intro r k; rw [Matrix.one_apply]; split_ifs <;> norm_num

private lemma QA_eq {ι : Type} [Fintype ι] [DecidableEq ι] (D H : Matrix ι ι ℂ) (hH : H * H = 1) :
    Q (Complex.I • ((1 - D) * H)) = (1 / 2 : ℂ) • (D + H * D * H - D * H * D * H) := by
  unfold Q
  congr 1
  have h1 : (Complex.I • ((1 - D) * H)) ^ 2 = -(((1 - D) * H) * ((1 - D) * H)) := by
    rw [pow_two, smul_mul_smul_comm, Complex.I_mul_I, neg_one_smul]
  have h2 : ((1 - D) * H) * ((1 - D) * H) = H * H - H * D * H - D * (H * H) + D * H * D * H := by
    noncomm_ring
  rw [h1, h2, hH, Matrix.mul_one]
  abel

variable {a n m : ℕ}

private lemma Q_blk (w : ℝ) (hw : 0 < w) (hw1 : w ≤ 1) (O : Fin (2 ^ m) → Mat (Bits a × Bits n))
    (hOn : ∀ j, ‖O j‖ ≤ 1) (r k : Fin (2 ^ m)) :
    ‖blk ((1 / 2 : ℂ) • (delta (2 ^ m) a n w + hamT O * delta (2 ^ m) a n w * hamT O -
      delta (2 ^ m) a n w * hamT O * delta (2 ^ m) a n w * hamT O)) r k‖ ≤
      6 * w * (Lt : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℝ) r k := by
  obtain ⟨hc0, hc1, ha, ha1, hs⟩ := cos_facts w hw hw1
  set Δ := delta (2 ^ m) a n w
  set Hm := hamT O
  set D := Dco (2 ^ m) w
  have hD0 : ∀ r k, 0 ≤ D r k := fun r k => Dco_nonneg w hw hw1 r k
  have hΔ : ∀ r k, ‖blk Δ r k‖ ≤ D r k := by
    intro r k
    rw [blk_delta, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hD0 r k)]
    calc D r k * ‖ancProj a n‖ ≤ D r k * 1 := mul_le_mul_of_nonneg_left ancProj_norm (hD0 r k)
      _ = D r k := mul_one _
  have hHm : ∀ r k, ‖blk Hm r k‖ ≤ (1 : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℝ) r k := by
    intro r k
    rw [blk_hamT, Matrix.one_apply]
    split_ifs with h
    · subst h; exact hOn r
    · simp
  -- `HΔH`
  have h1 := maj_mul Hm Δ 1 D one_nonneg' hHm hΔ
  have h2 := maj_mul (Hm * Δ) Hm (1 * D) 1 (mat_nonneg_mul _ _ one_nonneg' hD0) h1 hHm
  rw [Matrix.one_mul, Matrix.mul_one] at h2
  -- `ΔHΔH`
  have h3 := maj_mul Δ Hm D 1 hD0 hΔ hHm
  rw [Matrix.mul_one] at h3
  have h4 := maj_mul (Δ * Hm) Δ D D hD0 h3 hΔ
  have h5 := maj_mul (Δ * Hm * Δ) Hm (D * D) 1 (mat_nonneg_mul _ _ hD0 hD0) h4 hHm
  rw [Matrix.mul_one] at h5
  rw [blk_smul, norm_smul, blk_sub, blk_add]
  have hnorm : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by simp
  rw [hnorm]
  have hDle := Dco_le w hw hw1 r k
  have hDD := DD_le w hw hw1 r k
  have hL0 : 0 ≤ (Lt : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℝ) r k := by
    simp only [Lt]; split_ifs <;> norm_num
  calc 1 / 2 * ‖blk Δ r k + blk (Hm * Δ * Hm) r k - blk (Δ * Hm * Δ * Hm) r k‖
      ≤ 1 / 2 * (‖blk Δ r k‖ + ‖blk (Hm * Δ * Hm) r k‖ + ‖blk (Δ * Hm * Δ * Hm) r k‖) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ 1 / 2 * (D r k + D r k + (D * D) r k) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact add_le_add (add_le_add (hΔ r k) (h2 r k)) (h5 r k)
    _ ≤ 1 / 2 * (2 * (1 - cosine w) * Lt r k + 2 * (1 - cosine w) * Lt r k +
          6 * (1 - cosine w) * Lt r k) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact add_le_add (add_le_add hDle hDle) hDD
    _ = 5 * (1 - cosine w) * Lt r k := by ring
    _ ≤ 6 * w * Lt r k := by
        apply mul_le_mul_of_nonneg_right _ hL0
        linarith

end assemble

section arith

private lemma arith6 (w αT : ℝ) (J q : ℕ) (hq : 1 ≤ q) (hJ : q ≤ J) (hw0 : 0 ≤ w)
    (hwJ : w * J = αT) :
    (6 * w) ^ q * ((J - 1 + q).choose q : ℝ) ≤ (12 * Real.exp 1 * αT / q) ^ q := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  set N := J - 1 + q with hN
  have hNr : (N : ℝ) ≤ J + q := by
    have : N ≤ J + q := by omega
    exact_mod_cast this
  have h1 : ((N.choose q : ℕ) : ℝ) ≤ (N : ℝ) ^ q / (q.factorial : ℝ) := Nat.choose_le_pow_div q N
  have hfact : (q : ℝ) ^ q / (q.factorial : ℝ) ≤ Real.exp q := Real.pow_div_factorial_le_exp (q : ℝ) hq0.le q
  have hf0 : (0 : ℝ) < q.factorial := by exact_mod_cast Nat.factorial_pos q
  have h2 : 1 / (q.factorial : ℝ) ≤ Real.exp 1 ^ q / (q : ℝ) ^ q := by
    rw [← Real.exp_nat_mul, mul_one, div_le_div_iff₀ hf0 (by positivity), one_mul]
    rw [div_le_iff₀ hf0] at hfact
    linarith
  have h3 : ((N.choose q : ℕ) : ℝ) ≤ ((N : ℝ) * Real.exp 1 / q) ^ q := by
    calc ((N.choose q : ℕ) : ℝ) ≤ (N : ℝ) ^ q / (q.factorial : ℝ) := h1
      _ = (N : ℝ) ^ q * (1 / (q.factorial : ℝ)) := by ring
      _ ≤ (N : ℝ) ^ q * (Real.exp 1 ^ q / (q : ℝ) ^ q) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = ((N : ℝ) * Real.exp 1 / q) ^ q := by rw [div_pow, mul_pow]; ring
  have hwq : w * q ≤ αT := by
    rw [← hwJ]
    apply mul_le_mul_of_nonneg_left _ hw0
    exact_mod_cast hJ
  have h4 : 6 * w * ((N : ℝ) * Real.exp 1 / q) ≤ 12 * Real.exp 1 * αT / q := by
    rw [mul_div_assoc', div_le_div_iff_of_pos_right hq0]
    have he : 0 < Real.exp 1 := Real.exp_pos 1
    have : w * N ≤ 2 * αT := by
      calc w * N ≤ w * (J + q) := mul_le_mul_of_nonneg_left hNr hw0
        _ = w * J + w * q := by ring
        _ ≤ αT + αT := by rw [hwJ]; linarith
        _ = 2 * αT := by ring
    nlinarith
  calc (6 * w) ^ q * ((N.choose q : ℕ) : ℝ) ≤ (6 * w) ^ q * ((N : ℝ) * Real.exp 1 / q) ^ q :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = (6 * w * ((N : ℝ) * Real.exp 1 / q)) ^ q := by rw [mul_pow (6 * w)]
    _ ≤ (12 * Real.exp 1 * αT / q) ^ q := by
        apply pow_le_pow_left₀ (by positivity) h4

end arith

/-- Proposition 7, p.21, including the constant 12e. -/
theorem solution {n a : ℕ} (m q : ℕ) (H : ℝ → Mat (Bits n))
    (O : Fin (2^m) → Mat (Bits a × Bits n)) (α β T : ℝ)
    (hα : 0 < α) (hβ : 0 ≤ β) (hT : 0 < T) (hH : IsHamiltonian H α β T)
    (hO : IsHAMT H α T O) (hq : 1 ≤ q) (hαT : α*T ≤ q) (hJ : q ≤ 2^m) :
    opNorm (Q (privateBlock (stepWeight α T (2^m)) O) ^ q) ≤ (12*Real.exp 1*α*T/q)^q := by
  have hJpos : (0 : ℝ) < ((2 ^ m : ℕ) : ℝ) := by positivity
  set w := stepWeight α T (2 ^ m) with hwdef
  have hw : 0 < w := by
    rw [hwdef]; unfold stepWeight; positivity
  have hqJ : (q : ℝ) ≤ ((2 ^ m : ℕ) : ℝ) := by exact_mod_cast hJ
  have hw1 : w ≤ 1 := by
    rw [hwdef]; unfold stepWeight
    rw [div_le_one hJpos]
    linarith
  have hOj : ∀ j, (O j).IsHermitian ∧ IsUnitary (O j) := fun j => ⟨(hO j).1, (hO j).2.1⟩
  have hOO : ∀ j, O j * O j = 1 := by
    intro j
    have h1 := (hO j).2.1.1
    have h2 : (O j).conjTranspose = O j := (hO j).1
    rw [h2] at h1
    exact h1
  have hOn : ∀ j, ‖O j‖ ≤ 1 := fun j => unit_norm_le (O j) (hO j).2.1.1
  rw [TDHamSim.QueryOptimal.lemma_6 m w hw hw1 O hOj, QA_eq _ _ (hamT_sq _ O hOO)]
  obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
  have hb := pow_norm _ (6 * w) (by positivity) (Q_blk w hw hw1 O hOn) p
  unfold opNorm
  refine hb.trans ?_
  have hwJ : w * ((2 ^ m : ℕ) : ℝ) = α * T := by
    rw [hwdef]; unfold stepWeight; field_simp
  exact arith6 w (α * T) (2 ^ m) (p + 1) hq hJ hw.le hwJ |>.trans (le_of_eq (by ring_nf))
