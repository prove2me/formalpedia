-- Prove2me | solution 1 for YuanDGD.Sublinear.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T11:50:39.212187+00:00
-- url     : https://prove2.me/submissions/b783fa3f-48eb-496d-a33c-e9c0e1f01006

import Mathlib
import Definitions.hex_99.hex_50.Def_YuanDGD_Sublinear_Setting

open YuanDGD.Linear Matrix WithLp

namespace YuanDGDLemma1Aux

/-- For a real symmetric `W`, `⟪b, W v⟫ = ⟪W b, v⟫` on `EuclideanSpace ℝ (Fin n)`. -/
lemma inner_mulVec_symm {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ} (hW : Wᵀ = W)
    (u v : EuclideanSpace ℝ (Fin n)) :
    inner ℝ u (toLp 2 (W *ᵥ ofLp v)) = inner ℝ (toLp 2 (W *ᵥ ofLp u)) v := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hW, dotProduct_comm]

end YuanDGDLemma1Aux

open YuanDGDLemma1Aux in
/-- Spectral contraction on the complement of the ones vector. Let `W` be a real symmetric matrix
with `W 𝟙 = 𝟙`, and let `b < 1` bound `|λᵢ|` for every sorted eigenvalue `λᵢ = eigenvalues₀ i`
except the top one (`i ≥ 1`). Then `‖W v‖ ≤ b ‖v‖` for every `v` with `∑ᵢ vᵢ = 0`. -/
theorem Matrix.IsHermitian.norm_mulVec_le_of_sum_eq_zero {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ}
    (hW : W.IsHermitian) (hW1 : W *ᵥ (fun _ => (1 : ℝ)) = fun _ => 1)
    {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1)
    (hb : ∀ i : Fin (Fintype.card (Fin n)), 1 ≤ i.val → |hW.eigenvalues₀ i| ≤ b)
    (v : EuclideanSpace ℝ (Fin n)) (hv : ∑ i, v i = 0) :
    ‖toLp 2 (W *ᵥ ofLp v)‖ ≤ b * ‖v‖ := by
  have hWt : Wᵀ = W := by
    have := hW.eq; rwa [conjTranspose_eq_transpose_of_trivial] at this
  set B := hW.eigenvectorBasis with hBdef
  set e : Fin (Fintype.card (Fin n)) ≃ Fin n := Fintype.equivOfCardEq (Fintype.card_fin _)
  -- coefficient identity
  have hcoef : ∀ j (u : EuclideanSpace ℝ (Fin n)),
      inner ℝ (B j) (toLp 2 (W *ᵥ ofLp u)) = hW.eigenvalues j * inner ℝ (B j) u := by
    intro j u
    rw [inner_mulVec_symm hWt, hW.mulVec_eigenvectorBasis j]
    simp [inner_smul_left, hBdef]
  -- only the top index can have a large eigenvalue
  have htop : ∀ j, (e.symm j).val ≠ 0 → |hW.eigenvalues j| ≤ b := by
    intro j hj
    exact hb _ (Nat.one_le_iff_ne_zero.mpr hj)
  set one : EuclideanSpace ℝ (Fin n) := toLp 2 (fun _ => (1 : ℝ))
  have hone : ∀ j, |hW.eigenvalues j| ≤ b → inner ℝ (B j) one = 0 := by
    intro j hj
    have h1 := hcoef j one
    have : toLp 2 (W *ᵥ ofLp one) = one := by simp [one, hW1]
    rw [this] at h1
    have hne : hW.eigenvalues j ≠ 1 := by
      intro h; rw [h] at hj; simp at hj; linarith
    have : (1 - hW.eigenvalues j) * inner ℝ (B j) one = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · exact absurd (by linarith : hW.eigenvalues j = 1) hne
    · exact h
  have hvone : inner ℝ one v = 0 := by
    simp [one, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, hv]
  have key : ∀ j, inner ℝ (B j) v = 0 ∨ |hW.eigenvalues j| ≤ b := by
    intro j
    by_cases hj : |hW.eigenvalues j| ≤ b
    · exact Or.inr hj
    left
    have hj0 : (e.symm j).val = 0 := by
      by_contra h; exact hj (htop j h)
    have hothers : ∀ k, k ≠ j → inner ℝ (B k) one = 0 := by
      intro k hk
      apply hone
      apply htop
      intro hk0
      apply hk
      apply e.symm.injective
      exact Fin.ext (hk0.trans hj0.symm)
    have hsum := B.sum_inner_mul_inner one v
    rw [Finset.sum_eq_single j (fun k _ hk => by rw [real_inner_comm, hothers k hk, zero_mul])
      (by simp), hvone] at hsum
    have hcj : inner ℝ one (B j) ≠ 0 := by
      intro h0
      have hn := B.sum_inner_mul_inner one one
      rw [Finset.sum_eq_single j (fun k _ hk => by rw [real_inner_comm, hothers k hk, zero_mul])
        (by simp), h0, zero_mul] at hn
      have : inner ℝ one one = (n : ℝ) := by
        simp only [one, EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct]
      have hpos : 0 < n := Fin.pos j
      rw [this] at hn
      have : (0 : ℝ) < n := by exact_mod_cast hpos
      linarith
    rcases mul_eq_zero.mp hsum with h | h
    · exact absurd h hcj
    · exact h
  -- Parseval
  have hsq : ‖toLp 2 (W *ᵥ ofLp v)‖ ^ 2 ≤ (b * ‖v‖) ^ 2 := by
    rw [← B.sum_sq_inner_right, mul_pow, ← B.sum_sq_inner_right, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    rw [hcoef, mul_pow]
    rcases key j with h | h
    · rw [h]; simp
    · apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h 2
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq

namespace YuanDGDLemma1Aux

/-- Every sorted eigenvalue of `W` other than the top one lies in `[λₙ, λ₂]`, so its absolute value
is at most `β = max {|λ₂|, |λₙ|}`. -/
lemma abs_eigenvalues₀_le_beta {n : ℕ} {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsHermitian)
    (hn : 2 ≤ n) (i : Fin (Fintype.card (Fin n))) (hi : 1 ≤ i.val) :
    |hW.eigenvalues₀ i| ≤ beta W := by
  unfold beta lam2 lamN
  rw [dif_pos ⟨hW, hn⟩, dif_pos ⟨hW, hn⟩]
  have hc : Fintype.card (Fin n) = n := Fintype.card_fin n
  rw [max_comm]
  apply abs_le_max_abs_abs
  · apply hW.eigenvalues₀_antitone
    rw [Fin.le_def]; have := i.isLt; simp only; omega
  · apply hW.eigenvalues₀_antitone
    rw [Fin.le_def]; simpa using hi

variable {n p : ℕ}

/-- The deviation from the mean, `[x₍ᵢ₎ − x̄]`. -/
noncomputable def dev (x : Stack n p) : Stack n p :=
  toLp 2 (fun i => x i - (1 / (n : ℝ)) • ∑ j, x j)

lemma sum_dev (hn : 0 < n) (x : Stack n p) : ∑ i, dev x i = 0 := by
  simp only [dev, PiLp.toLp_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin]
  have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_one_div_cancel this, one_smul, sub_self]

lemma norm_dev_le (x : Stack n p) : ‖dev x‖ ≤ ‖x‖ := by
  set m : E p := (1 / (n : ℝ)) • ∑ j, x j with hm
  have hs : ∑ j, x j = (n : ℝ) • m := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp
    · have : (n : ℝ) ≠ 0 := by exact_mod_cast h.ne'
      rw [hm, smul_smul, mul_one_div_cancel this, one_smul]
  have h2 : ‖dev x‖ ^ 2 = ‖x‖ ^ 2 - (n : ℝ) * ‖m‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    simp only [dev, PiLp.toLp_apply, ← hm]
    simp_rw [norm_sub_sq_real]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← sum_inner, hs,
      inner_smul_left, real_inner_self_eq_norm_sq]
    simp; ring
  have : ‖dev x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [h2]; have : 0 ≤ (n : ℝ) * ‖m‖ ^ 2 := by positivity
    linarith
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp this

lemma dev_sub_smul (x y : Stack n p) (a : ℝ) : dev (x - a • y) = dev x - a • dev y := by
  ext i c
  simp [dev, Finset.sum_sub_distrib, Finset.smul_sum, smul_sub, smul_smul, mul_comm]
  ring

lemma dev_mix {W : Matrix (Fin n) (Fin n) ℝ} (hds : W ∈ doublyStochastic ℝ (Fin n))
    (x : Stack n p) : dev (mix W x) = mix W (dev x) := by
  rw [mem_doublyStochastic_iff_sum] at hds
  obtain ⟨-, hrow, hcol⟩ := hds
  have hsum : ∑ i, mix W x i = ∑ j, x j := by
    simp only [mix, PiLp.toLp_apply]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul, hcol, one_smul]
  ext i : 1
  simp only [dev, PiLp.toLp_apply, hsum]
  simp only [mix, PiLp.toLp_apply, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hrow,
    one_smul]

/-- The contraction of `mix W` on stacks with zero mean. -/
lemma norm_mix_le {W : Matrix (Fin n) (Fin n) ℝ} (hW : W.IsHermitian)
    (hW1 : W *ᵥ (fun _ => (1 : ℝ)) = fun _ => 1) {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1)
    (hb : ∀ i : Fin (Fintype.card (Fin n)), 1 ≤ i.val → |hW.eigenvalues₀ i| ≤ b)
    (y : Stack n p) (hy : ∑ i, y i = 0) : ‖mix W y‖ ≤ b * ‖y‖ := by
  let v : Fin p → EuclideanSpace ℝ (Fin n) := fun c => toLp 2 (fun i => y i c)
  have hv : ∀ c, ∑ i, v c i = 0 := by
    intro c
    have := congrArg (fun z : E p => z c) hy
    simpa [v] using this
  have hmix : ∀ i c, mix W y i c = (W *ᵥ ofLp (v c)) i := by
    intro i c
    simp [mix, v, mulVec, dotProduct]
  have hsq : ‖mix W y‖ ^ 2 ≤ (b * ‖y‖) ^ 2 := by
    rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    simp_rw [EuclideanSpace.norm_sq_eq, hmix]
    rw [Finset.sum_comm, Finset.sum_comm (f := fun i c => ‖y i c‖ ^ 2), Finset.mul_sum]
    apply Finset.sum_le_sum
    intro c _
    have h := Matrix.IsHermitian.norm_mulVec_le_of_sum_eq_zero hW hW1 hb0 hb1 hb (v c) (hv c)
    have h' := pow_le_pow_left₀ (norm_nonneg _) h 2
    rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h'
    simpa [v] using h'
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq

end YuanDGDLemma1Aux

open YuanDGDLemma1Aux in
theorem solution {n p : ℕ} (W : Matrix (Fin n) (Fin n) ℝ) (f : Fin n → E p → ℝ)
    (hn : 2 ≤ n) (hsymm : Wᵀ = W) (hds : W ∈ doublyStochastic ℝ (Fin n)) (hβ : beta W < 1)
    (α : ℝ) (hα : 0 < α) (B : ℝ) (hB : ∀ s : ℕ, ‖hvec f (dgd W f α) s‖ ≤ B) :
    ∀ (k : ℕ) (i : Fin n), ‖dgd W f α k i - xbar (dgd W f α) k‖ ≤ α * B / (1 - beta W) := by
  have hW : W.IsHermitian := by
    unfold IsHermitian; rw [conjTranspose_eq_transpose_of_trivial]; exact hsymm
  have hW1 : W *ᵥ (fun _ => (1 : ℝ)) = fun _ => 1 := (mem_doublyStochastic.mp hds).2.1
  have hb0 : 0 ≤ beta W := le_max_of_le_left (abs_nonneg _)
  have hb := abs_eigenvalues₀_le_beta hW hn
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have h1β : 0 < 1 - beta W := by linarith
  have key : ∀ k, ‖dev (dgd W f α k)‖ ≤ α * B / (1 - beta W) := by
    intro k
    induction k with
    | zero =>
      have : dev (dgd W f α 0) = 0 := by
        ext i c; simp [dev, dgd]
      rw [this, norm_zero]; positivity
    | succ k ih =>
      have hstep : dgd W f α (k + 1) = mix W (dgd W f α k) - α • hvec f (dgd W f α) k := rfl
      rw [hstep, dev_sub_smul, dev_mix hds]
      have h1 := norm_mix_le hW hW1 hb0 hβ hb (dev (dgd W f α k)) (sum_dev (by omega) _)
      have h2 : ‖α • dev (hvec f (dgd W f α) k)‖ ≤ α * B := by
        rw [norm_smul, Real.norm_of_nonneg hα.le]
        exact mul_le_mul_of_nonneg_left ((norm_dev_le _).trans (hB k)) hα.le
      calc ‖mix W (dev (dgd W f α k)) - α • dev (hvec f (dgd W f α) k)‖
          ≤ beta W * ‖dev (dgd W f α k)‖ + α * B := (norm_sub_le _ _).trans (add_le_add h1 h2)
        _ ≤ beta W * (α * B / (1 - beta W)) + α * B := by gcongr
        _ = α * B / (1 - beta W) := by field_simp; ring
  intro k i
  exact (PiLp.norm_apply_le (dev (dgd W f α k)) i).trans (key k)
