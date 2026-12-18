-- Prove2me | solution 1 for TriangleMagic.theorem_6
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T23:21:57.250717+00:00
-- url     : https://prove2.me/submissions/a3c6294b-1ee5-413e-9c46-01c76db22aa9

import Mathlib
import Definitions.hex_56.hex_be.Def_TriangleMagic_Basic

set_option autoImplicit false

open scoped Kronecker ComplexOrder

open QThermalClassical.Supplement

open TriangleMagic

namespace TM6

open Matrix

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- The scalar core of the rank-one bound. -/
lemma scalar_core (a m P x p : ℝ) (ha : 0 < a) (hm : 0 ≤ m) (hP : P * (a + m) = 1)
    (hxP : (1 - p) ^ 2 ≤ m * (P - x)) (hxP' : x ≤ P) : a * x ≤ p ^ 2 := by
  rcases hm.lt_or_eq with hm | hm
  · have h1 : m * (a + m) * (p ^ 2 - a * x) ≥ ((a + m) * p - a) ^ 2 := by
      have e : m * (a + m) * (p ^ 2 - a * x) - ((a + m) * p - a) ^ 2 =
          a * (a + m) * (m * P - m * x - (1 - p) ^ 2) - a * m * (P * (a + m) - 1) := by ring
      have h2 : 0 ≤ a * (a + m) * (m * P - m * x - (1 - p) ^ 2) :=
        mul_nonneg (by positivity) (by nlinarith)
      rw [hP] at e
      linarith
    have h3 : 0 ≤ m * (a + m) * (p ^ 2 - a * x) := le_trans (sq_nonneg _) h1
    have h4 : 0 < m * (a + m) := by positivity
    have := (mul_nonneg_iff_of_pos_left h4).mp h3
    linarith
  · subst hm
    simp at hxP
    have hp : p = 1 := by nlinarith [sq_nonneg (1 - p)]
    subst hp
    have : P * a = 1 := by simpa using hP
    nlinarith

/-- Partial trace over `B` is cyclic for operators acting on `B` only. -/
lemma kron_mul_apply (X : Matrix β β ℂ) (Y : Matrix (α × β) (α × β) ℂ) (i j : α) (k k' : β) :
    (((1 : Matrix α α ℂ) ⊗ₖ X) * Y) (i, k) (j, k') = ∑ k'', X k k'' * Y (i, k'') (j, k') := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl; intro k'' _
  rw [Finset.sum_eq_single i]
  · simp [Matrix.kronecker_apply]
  · intro a _ ha; simp [Matrix.kronecker_apply, Matrix.one_apply, Ne.symm ha]
  · simp

lemma mul_kron_apply (X : Matrix β β ℂ) (Y : Matrix (α × β) (α × β) ℂ) (i j : α) (k k' : β) :
    (Y * ((1 : Matrix α α ℂ) ⊗ₖ X)) (i, k) (j, k') = ∑ k'', Y (i, k) (j, k'') * X k'' k' := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl; intro k'' _
  rw [Finset.sum_eq_single j]
  · simp [Matrix.kronecker_apply]
  · intro a _ ha; simp [Matrix.kronecker_apply, Matrix.one_apply, ha]
  · simp

/-- Partial trace over `B` is cyclic for operators acting on `B` only. -/
lemma ptr_comm (X : Matrix β β ℂ) (Y : Matrix (α × β) (α × β) ℂ) :
    WildeQIT.partialTraceRight (((1 : Matrix α α ℂ) ⊗ₖ X) * Y) =
      WildeQIT.partialTraceRight (Y * ((1 : Matrix α α ℂ) ⊗ₖ X)) := by
  ext i j
  simp only [WildeQIT.partialTraceRight, Matrix.of_apply, kron_mul_apply, mul_kron_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro k _; apply Finset.sum_congr rfl; intro k' _
  ring

/-- Purity is unitarily invariant. -/
lemma purity_conj (V : Matrix α α ℂ) (hV : V ∈ Matrix.unitaryGroup α ℂ) (X : Matrix α α ℂ) :
    purity (V * X * star V) = purity X := by
  have h : star V * V = 1 := Matrix.mem_unitaryGroup_iff'.mp hV
  unfold purity ovl
  have e1 : V * X * star V * (V * X * star V) = V * (X * X) * star V := by
    calc V * X * star V * (V * X * star V) = V * X * (star V * V) * X * star V := by
          simp only [Matrix.mul_assoc]
      _ = V * (X * X) * star V := by rw [h, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [e1, Matrix.trace_mul_comm, ← Matrix.mul_assoc, h, Matrix.one_mul]

/-- `Re Tr(X²) ≤ ∑ |X_ij|²`. -/
lemma purity_le_frob (X : Matrix α α ℂ) : purity X ≤ ∑ i, ∑ j, ‖X i j‖ ^ 2 := by
  unfold purity ovl
  rw [Matrix.trace, Complex.re_sum]
  simp only [Matrix.diag, Matrix.mul_apply, Complex.re_sum]
  have h : ∀ i j, (X i j * X j i).re ≤ (‖X i j‖ ^ 2 + ‖X j i‖ ^ 2) / 2 := by
    intro i j
    have h1 : (X i j * X j i).re ≤ ‖X i j * X j i‖ := Complex.re_le_norm _
    rw [norm_mul] at h1
    nlinarith [sq_nonneg (‖X i j‖ - ‖X j i‖)]
  calc ∑ i, ∑ j, (X i j * X j i).re ≤ ∑ i, ∑ j, (‖X i j‖ ^ 2 + ‖X j i‖ ^ 2) / 2 :=
        Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => h i j))
    _ = ∑ i, ∑ j, ‖X i j‖ ^ 2 := by
        simp only [add_div, Finset.sum_add_distrib]
        rw [Finset.sum_comm (f := fun i j => ‖X j i‖ ^ 2 / 2)]
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro i _
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro j _
        ring

/-- For Hermitian `X`, `Re Tr(X²) = ∑ |X_ij|²`. -/
lemma purity_herm (X : Matrix α α ℂ) (hX : X.IsHermitian) : purity X = ∑ i, ∑ j, ‖X i j‖ ^ 2 := by
  unfold purity ovl
  rw [Matrix.trace, Complex.re_sum]
  simp only [Matrix.diag, Matrix.mul_apply, Complex.re_sum]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  have : X j i = star (X i j) := by
    rw [← hX.apply j i]
  rw [this, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

lemma block_bound (S : Matrix (α × β) (α × β) ℂ) (k : β) :
    (∑ i ∈ Finset.univ.filter (fun i : α × β => i.2 ≠ k), (S i i).re) ^ 2 ≤
      ((Fintype.card α * (Fintype.card β - 1) : ℕ) : ℝ) *
        (∑ i, ∑ j, ‖S i j‖ ^ 2 - ∑ a, ∑ a', ‖S (a, k) (a', k)‖ ^ 2) := by
  set s := Finset.univ.filter (fun i : α × β => i.2 ≠ k) with hs
  have hcard : s.card = Fintype.card α * (Fintype.card β - 1) := by
    have : s = Finset.univ ×ˢ (Finset.univ.erase k) := by
      ext i; simp [hs]
    rw [this, Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ,
      Finset.card_univ]
  -- the off-block diagonal is dominated by the off-block mass
  have h1 : ∑ a, ∑ a', ‖S (a, k) (a', k)‖ ^ 2 + ∑ i ∈ s, ‖S i i‖ ^ 2 ≤ ∑ i, ∑ j, ‖S i j‖ ^ 2 := by
    have hf : ∀ i : α × β, (if i.2 = k then ∑ a', ‖S i (a', k)‖ ^ 2 else ‖S i i‖ ^ 2) ≤
        ∑ j, ‖S i j‖ ^ 2 := by
      intro i
      split_ifs with hi
      · rw [Fintype.sum_prod_type]
        apply Finset.sum_le_sum
        intro a' _
        exact Finset.single_le_sum (f := fun k' => ‖S i (a', k')‖ ^ 2) (fun _ _ => by positivity)
          (Finset.mem_univ k)
      · exact Finset.single_le_sum (f := fun j => ‖S i j‖ ^ 2) (fun _ _ => by positivity)
          (Finset.mem_univ i)
    refine le_trans ?_ (Finset.sum_le_sum (fun i _ => hf i))
    rw [Finset.sum_ite]
    apply le_of_eq
    congr 1
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro a _
    rw [Finset.sum_ite_eq' Finset.univ k, if_pos (Finset.mem_univ k)]
  have h2 : (∑ i ∈ s, (S i i).re) ^ 2 ≤ s.card * ∑ i ∈ s, ((S i i).re) ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  have h3 : ∑ i ∈ s, ((S i i).re) ^ 2 ≤ ∑ i ∈ s, ‖S i i‖ ^ 2 := by
    apply Finset.sum_le_sum
    intro i _
    have := Complex.abs_re_le_norm (S i i)
    nlinarith [abs_nonneg (S i i).re, sq_abs (S i i).re]
  rw [hcard] at h2
  push_cast at h2 ⊢
  have h4 : (0 : ℝ) ≤ (Fintype.card α : ℝ) * ((Fintype.card β - 1 : ℕ) : ℝ) := by positivity
  calc (∑ i ∈ s, (S i i).re) ^ 2 ≤ (Fintype.card α : ℝ) * ((Fintype.card β - 1 : ℕ) : ℝ) *
        ∑ i ∈ s, ((S i i).re) ^ 2 := h2
    _ ≤ (Fintype.card α : ℝ) * ((Fintype.card β - 1 : ℕ) : ℝ) * ∑ i ∈ s, ‖S i i‖ ^ 2 :=
        mul_le_mul_of_nonneg_left h3 h4
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) h4

/-- A matrix as a vector (for the Frobenius norm). -/
noncomputable def vecM (M : Matrix α α ℂ) : EuclideanSpace ℂ (α × α) := WithLp.toLp 2 (fun q => M q.1 q.2)

omit [DecidableEq α] in
lemma vecM_norm_sq (M : Matrix α α ℂ) : ‖vecM M‖ ^ 2 = ∑ x, ∑ y, ‖M x y‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  rfl

lemma sub_block_le (S : Matrix (α × β) (α × β) ℂ) (k : β) :
    ∑ x, ∑ y, ‖S (x, k) (y, k)‖ ^ 2 ≤ ∑ i, ∑ j, ‖S i j‖ ^ 2 := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_le_sum
  intro x _
  refine le_trans ?_ (Finset.single_le_sum (f := fun b => ∑ j, ‖S (x, b) j‖ ^ 2)
    (fun _ _ => by positivity) (Finset.mem_univ k))
  show ∑ y, ‖S (x, k) (y, k)‖ ^ 2 ≤ ∑ j, ‖S (x, k) j‖ ^ 2
  rw [Fintype.sum_prod_type]
  apply Finset.sum_le_sum
  intro y _
  exact Finset.single_le_sum (f := fun b => ‖S (x, k) (y, b)‖ ^ 2) (fun _ _ => by positivity)
    (Finset.mem_univ k)

lemma main_ineq (S : Matrix (α × β) (α × β) ℂ) (htr : ∑ i, (S i i).re = 1) (hdiag : ∀ i, 0 ≤ (S i i).re)
    (a : ℝ) (ha : 0 < a)
    (hP : (∑ i, ∑ j, ‖S i j‖ ^ 2) * (a + ((Fintype.card α * (Fintype.card β - 1) : ℕ) : ℝ)) = 1)
    (e : β → ℝ) (he : ∀ k, 0 ≤ e k) :
    a * purity (Matrix.of fun x y => ∑ k, (e k : ℂ) * S (x, k) (y, k)) ≤
      (∑ k, e k * ∑ x, (S (x, k) (x, k)).re) ^ 2 := by
  set T := ∑ i, ∑ j, ‖S i j‖ ^ 2 with hT
  set N : ℝ := ((Fintype.card α * (Fintype.card β - 1) : ℕ) : ℝ) with hN
  have hN0 : 0 ≤ N := by positivity
  -- per-block bound
  have hblk : ∀ k, a * (∑ x, ∑ y, ‖S (x, k) (y, k)‖ ^ 2) ≤ (∑ x, (S (x, k) (x, k)).re) ^ 2 := by
    intro k
    have hb := block_bound S k
    have hsplit : ∑ i ∈ Finset.univ.filter (fun i : α × β => i.2 ≠ k), (S i i).re =
        1 - ∑ x, (S (x, k) (x, k)).re := by
      rw [← htr, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : α × β => i.2 = k)]
      have : ∑ i ∈ Finset.univ.filter (fun i : α × β => i.2 = k), (S i i).re =
          ∑ x, (S (x, k) (x, k)).re := by
        rw [Finset.sum_filter, Fintype.sum_prod_type]
        apply Finset.sum_congr rfl
        intro x _
        rw [Finset.sum_ite_eq' Finset.univ k, if_pos (Finset.mem_univ k)]
      rw [this]
      simp only [ne_eq]
      ring
    rw [hsplit] at hb
    exact scalar_core a N T _ _ ha hN0 hP hb (sub_block_le S k)
  -- assemble with the triangle inequality
  set τ : Matrix α α ℂ := Matrix.of fun x y => ∑ k, (e k : ℂ) * S (x, k) (y, k) with hτ
  have hpk : ∀ k, 0 ≤ ∑ x, (S (x, k) (x, k)).re := fun k => Finset.sum_nonneg (fun x _ => hdiag _)
  have hv : ∀ k, ‖vecM (Matrix.of fun x y => S (x, k) (y, k))‖ ≤
      (∑ x, (S (x, k) (x, k)).re) / Real.sqrt a := by
    intro k
    have h1 := hblk k
    have h2 : ‖vecM (Matrix.of fun x y => S (x, k) (y, k))‖ ^ 2 ≤
        ((∑ x, (S (x, k) (x, k)).re) / Real.sqrt a) ^ 2 := by
      rw [vecM_norm_sq, div_pow, Real.sq_sqrt ha.le, le_div_iff₀ ha]
      simp only [Matrix.of_apply]
      linarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (div_nonneg (hpk k) (Real.sqrt_nonneg _))
      two_ne_zero).mp h2
  have hsum : vecM τ = ∑ k, (e k : ℂ) • vecM (Matrix.of fun x y => S (x, k) (y, k)) := by
    ext q
    simp [vecM, hτ, Finset.sum_apply]
  have htri : ‖vecM τ‖ ≤ (∑ k, e k * ∑ x, (S (x, k) (x, k)).re) / Real.sqrt a := by
    rw [hsum]
    refine le_trans (norm_sum_le _ _) ?_
    rw [Finset.sum_div]
    apply Finset.sum_le_sum
    intro k _
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (he k), mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (hv k) (he k)
  have hfrob := purity_le_frob τ
  rw [← vecM_norm_sq] at hfrob
  have hp0 : 0 ≤ (∑ k, e k * ∑ x, (S (x, k) (x, k)).re) / Real.sqrt a :=
    div_nonneg (Finset.sum_nonneg (fun k _ => mul_nonneg (he k) (hpk k))) (Real.sqrt_nonneg _)
  have h3 : ‖vecM τ‖ ^ 2 ≤ ((∑ k, e k * ∑ x, (S (x, k) (x, k)).re) / Real.sqrt a) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  rw [div_pow, Real.sq_sqrt ha.le] at h3
  calc a * purity τ ≤ a * ‖vecM τ‖ ^ 2 := mul_le_mul_of_nonneg_left hfrob ha.le
    _ ≤ a * ((∑ k, e k * ∑ x, (S (x, k) (x, k)).re) ^ 2 / a) := mul_le_mul_of_nonneg_left h3 ha.le
    _ = _ := by field_simp

lemma purity_smul_real (r : ℝ) (X : Matrix α α ℂ) : purity ((r : ℂ) • X) = r ^ 2 * purity X := by
  unfold purity ovl
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul]
  rw [← Complex.ofReal_mul, Complex.re_ofReal_mul]
  ring

lemma partA (dA dB : ℕ) (hB : 1 ≤ dB) (c : ℝ) (hc1 : c ≤ (dA : ℝ) - 1)
    (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) (hρ : IsDensity ρ)
    (hpur : purity ρ = 1 / ((dA : ℝ) * dB - c))
    (U : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) (hU : U ∈ Matrix.unitaryGroup (Fin dA × Fin dB) ℂ)
    (E : Matrix (Fin dB) (Fin dB) ℂ) (hE : E.PosSemidef) (hpos : 0 < (postSelectA U E ρ).trace.re) :
    purity (((postSelectA U E ρ).trace)⁻¹ • postSelectA U E ρ) ≤ 1 / ((dA : ℝ) - c) := by
  set σ := U * ρ * star U with hσ
  set Wm : Matrix (Fin dB) (Fin dB) ℂ := (hE.1.eigenvectorUnitary : Matrix (Fin dB) (Fin dB) ℂ) with hWm
  have hWu : Wm ∈ Matrix.unitaryGroup (Fin dB) ℂ := (hE.1.eigenvectorUnitary).2
  set ev := hE.1.eigenvalues with hev
  have hspec : E = Wm * Matrix.diagonal (fun k => ((ev k : ℝ) : ℂ)) * star Wm := by
    have := hE.1.spectral_theorem
    rw [this]
    rfl
  set Wb : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ := (1 : Matrix (Fin dA) (Fin dA) ℂ) ⊗ₖ Wm with hWb
  have hstarWb : star Wb = (1 : Matrix (Fin dA) (Fin dA) ℂ) ⊗ₖ star Wm := by
    rw [hWb, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      Matrix.star_eq_conjTranspose]
  have hWbu : Wb ∈ Matrix.unitaryGroup (Fin dA × Fin dB) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff', hstarWb, hWb, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
      Matrix.mem_unitaryGroup_iff'.mp hWu, Matrix.one_kronecker_one]
  set S := star Wb * σ * Wb with hS
  -- the postselected operator in the eigenbasis of `E`
  have hpost : postSelectA U E ρ = Matrix.of fun x y => ∑ k, ((ev k : ℝ) : ℂ) * S (x, k) (y, k) := by
    have h1 : (1 : Matrix (Fin dA) (Fin dA) ℂ) ⊗ₖ E =
        Wb * ((1 : Matrix (Fin dA) (Fin dA) ℂ) ⊗ₖ Matrix.diagonal (fun k => ((ev k : ℝ) : ℂ))) * star Wb := by
      rw [hstarWb, hWb, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one,
        Matrix.mul_one, ← hspec]
    unfold postSelectA
    rw [← hσ, h1, Matrix.mul_assoc, Matrix.mul_assoc, hWb, ptr_comm, ← hWb]
    ext x y
    simp only [WildeQIT.partialTraceRight, Matrix.of_apply]
    apply Finset.sum_congr rfl
    intro k _
    have : ((1 : Matrix (Fin dA) (Fin dA) ℂ) ⊗ₖ Matrix.diagonal (fun k => ((ev k : ℝ) : ℂ))) *
        (star Wb * σ) * Wb = ((1 : Matrix (Fin dA) (Fin dA) ℂ) ⊗ₖ Matrix.diagonal (fun k => ((ev k : ℝ) : ℂ))) * S := by
      rw [hS]; simp only [Matrix.mul_assoc]
    rw [this, kron_mul_apply]
    rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hb; simp [Matrix.diagonal_apply_ne _ (Ne.symm hb)]
    · simp
  -- properties of `S`
  have hσpsd : σ.PosSemidef := by
    rw [hσ, Matrix.star_eq_conjTranspose]; exact hρ.1.mul_mul_conjTranspose_same U
  have hSpsd : S.PosSemidef := by
    rw [hS, Matrix.star_eq_conjTranspose]; exact hσpsd.conjTranspose_mul_mul_same Wb
  have hSh : S.IsHermitian := hSpsd.1
  have hdiag : ∀ i, 0 ≤ (S i i).re := by
    intro i
    have := hSpsd.diag_nonneg (i := i)
    exact (Complex.nonneg_iff.mp this).1
  have hdiag_im : ∀ i, (S i i).im = 0 := by
    intro i
    have := hSh.apply i i
    have h2 : (star (S i i)).im = (S i i).im := by rw [this]
    simp only [Complex.star_def, Complex.conj_im] at h2
    linarith
  have htrS : ∑ i, (S i i).re = 1 := by
    have h1 : S.trace = 1 := by
      rw [hS, Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.mem_unitaryGroup_iff.mp hWbu,
        Matrix.one_mul, hσ, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
        Matrix.mem_unitaryGroup_iff'.mp hU, Matrix.one_mul, hρ.2]
    have := congrArg Complex.re h1
    rw [Matrix.trace, Complex.re_sum] at this
    simpa using this
  have hpurS : purity S = 1 / ((dA : ℝ) * dB - c) := by
    have h1 : purity S = purity σ := by
      have := purity_conj (star Wb) (Unitary.star_mem hWbu) σ
      rw [star_star] at this
      rw [hS, this]
    rw [h1, hσ, purity_conj U hU ρ, hpur]
  have ha : 0 < (dA : ℝ) - c := by linarith
  have hfrob : (∑ i, ∑ j, ‖S i j‖ ^ 2) *
      (((dA : ℝ) - c) + ((Fintype.card (Fin dA) * (Fintype.card (Fin dB) - 1) : ℕ) : ℝ)) = 1 := by
    rw [← purity_herm S hSh, hpurS]
    simp only [Fintype.card_fin]
    rw [Nat.cast_mul, Nat.cast_sub hB]
    have hD : (dA : ℝ) * dB - c ≠ 0 := by
      have : (1 : ℝ) ≤ dB := by exact_mod_cast hB
      nlinarith
    field_simp
    ring
  have key := main_ineq S htrS hdiag ((dA : ℝ) - c) ha hfrob ev (fun k => hE.eigenvalues_nonneg k)
  rw [← hpost] at key
  set p := ∑ k, ev k * ∑ x, (S (x, k) (x, k)).re with hp
  have htrace : (postSelectA U E ρ).trace = (p : ℂ) := by
    rw [hpost, Matrix.trace]
    simp only [Matrix.diag, Matrix.of_apply]
    rw [Finset.sum_comm, hp]
    push_cast
    apply Finset.sum_congr rfl
    intro k _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    congr 1
    apply Complex.ext
    · simp
    · simp [hdiag_im]
  rw [htrace] at hpos ⊢
  simp only [Complex.ofReal_re] at hpos
  rw [show ((p : ℂ))⁻¹ = ((p⁻¹ : ℝ) : ℂ) by push_cast; rfl, purity_smul_real]
  have hpτ : purity (postSelectA U E ρ) ≤ p ^ 2 / ((dA : ℝ) - c) := by
    rw [le_div_iff₀ ha]; linarith [key]
  calc (p⁻¹) ^ 2 * purity (postSelectA U E ρ) ≤ (p⁻¹) ^ 2 * (p ^ 2 / ((dA : ℝ) - c)) :=
        mul_le_mul_of_nonneg_left hpτ (by positivity)
    _ = 1 / ((dA : ℝ) - c) := by field_simp

lemma purity_diag (r : α → ℝ) : purity (Matrix.diagonal fun i => ((r i : ℝ) : ℂ)) = ∑ i, r i ^ 2 := by
  unfold purity ovl
  rw [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Complex.re_sum]
  apply Finset.sum_congr rfl; intro i _
  rw [← Complex.ofReal_mul, Complex.ofReal_re]; ring

lemma ptr_diag (h : α × β → ℂ) :
    WildeQIT.partialTraceRight (Matrix.diagonal h) = Matrix.diagonal fun x => ∑ k, h (x, k) := by
  ext x y
  simp only [WildeQIT.partialTraceRight, Matrix.of_apply, Matrix.diagonal_apply, Prod.mk.injEq, and_true]
  split_ifs <;> simp

lemma diag_psd (r : α → ℝ) (hr : ∀ i, 0 ≤ r i) : (Matrix.diagonal fun i => ((r i : ℝ) : ℂ)).PosSemidef := by
  apply Matrix.PosSemidef.diagonal
  intro i
  simp only [Pi.zero_apply]
  exact_mod_cast hr i

lemma gsetup (dA : ℕ) (hA : 1 ≤ dA) (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ (dA : ℝ) - 1) :
    ∃ g : Fin dA → ℝ, (∀ x, 0 ≤ g x) ∧ ∑ x, g x = 1 ∧ ∑ x, g x ^ 2 = 1 / ((dA : ℝ) - c) := by
  have hdA : (1 : ℝ) ≤ dA := by exact_mod_cast hA
  have ha : 0 < (dA : ℝ) - c := by linarith
  obtain ⟨t, ht0, ht1, htsq⟩ : ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
      t ^ 2 * (1 - 1 / (dA : ℝ)) = 1 / ((dA : ℝ) - c) - 1 / dA := by
    rcases (sub_nonneg.mpr hdA).lt_or_eq with h | h
    · refine ⟨Real.sqrt (c / (((dA : ℝ) - c) * ((dA : ℝ) - 1))), Real.sqrt_nonneg _, ?_, ?_⟩
      · rw [Real.sqrt_le_one, div_le_one (by positivity)]
        nlinarith
      · rw [Real.sq_sqrt (by positivity)]
        field_simp
        ring
    · have h1 : (dA : ℝ) = 1 := by linarith
      have hc : c = 0 := by linarith
      refine ⟨0, le_refl _, zero_le_one, ?_⟩
      rw [h1, hc]; norm_num
  set x0 : Fin dA := ⟨0, hA⟩
  refine ⟨fun x => (1 - t) / dA + (if x = x0 then t else 0), ?_, ?_, ?_⟩
  · intro x
    have : 0 ≤ (1 - t) / (dA : ℝ) := div_nonneg (by linarith) (by linarith)
    simp only
    split_ifs <;> linarith
  · rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.sum_ite_eq' Finset.univ x0, if_pos (Finset.mem_univ x0)]
    field_simp
    ring
  · have e : ∀ x, ((1 - t) / dA + (if x = x0 then t else 0)) ^ 2 =
        ((1 - t) / dA) ^ 2 + (if x = x0 then 2 * ((1 - t) / dA) * t + t ^ 2 else 0) := by
      intro x; split_ifs <;> ring
    simp only [e]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.sum_ite_eq' Finset.univ x0, if_pos (Finset.mem_univ x0)]
    have h2 : (dA : ℝ) * ((1 - t) / dA) ^ 2 + (2 * ((1 - t) / dA) * t + t ^ 2) =
        1 / dA + t ^ 2 * (1 - 1 / (dA : ℝ)) := by
      field_simp; ring
    rw [h2, htsq]; ring

lemma sumk (dB : ℕ) (k0 : Fin dB) (u v : ℝ) :
    ∑ k : Fin dB, (if k = k0 then u else v) = (dB : ℝ) * v + (u - v) := by
  have : ∀ k : Fin dB, (if k = k0 then u else v) = v + (if k = k0 then u - v else 0) := by
    intro k; split_ifs <;> ring
  simp only [this]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Finset.sum_ite_eq' Finset.univ k0, if_pos (Finset.mem_univ k0)]

lemma fsetup (dA dB : ℕ) (hA : 1 ≤ dA) (hB : 1 ≤ dB) (c : ℝ) (hc0 : 0 ≤ c)
    (hc1 : c ≤ (dA : ℝ) - 1) (k0 : Fin dB) (g : Fin dA → ℝ) (hg0 : ∀ x, 0 ≤ g x) (hgsum : ∑ x, g x = 1)
    (hgsq : ∑ x, g x ^ 2 = 1 / ((dA : ℝ) - c)) :
    ∃ (f : Fin dA × Fin dB → ℝ) (w : ℝ), 0 < w ∧ (∀ i, 0 ≤ f i) ∧ ∑ i, f i = 1 ∧
      ∑ i, f i ^ 2 = 1 / ((dA : ℝ) * dB - c) ∧ (∀ x, f (x, k0) = w * g x) := by
  have hdA : (1 : ℝ) ≤ dA := by exact_mod_cast hA
  have hdB : (1 : ℝ) ≤ dB := by exact_mod_cast hB
  have ha : 0 < (dA : ℝ) - c := by linarith
  set D : ℝ := (dA : ℝ) * dB with hD
  have hDA : (dA : ℝ) ≤ D := by rw [hD]; nlinarith
  have hDc : 0 < D - c := by linarith
  set w : ℝ := ((dA : ℝ) - c) / (D - c) with hw
  have hw0 : 0 < w := div_pos ha hDc
  have h1w : 1 - w = (D - dA) / (D - c) := by rw [hw]; field_simp; ring
  set q : ℝ := (1 - w) / (D - dA) with hq
  have hq0 : 0 ≤ q := div_nonneg (by rw [h1w]; exact div_nonneg (by linarith) hDc.le) (by linarith)
  have hDq : (D - dA) * q = (D - dA) / (D - c) := by
    rw [hq, h1w]
    by_cases h : D - dA = 0
    · rw [h]; simp
    · field_simp
  have hDq2 : (D - dA) * q ^ 2 = (D - dA) / (D - c) ^ 2 := by
    rw [hq, h1w]
    by_cases h : D - dA = 0
    · rw [h]; simp
    · field_simp
  clear_value q w
  refine ⟨fun i => if i.2 = k0 then w * g i.1 else q, w, hw0, ?_, ?_, ?_, ?_⟩
  · intro i; simp only; split_ifs
    · exact mul_nonneg hw0.le (hg0 _)
    · exact hq0
  · rw [Fintype.sum_prod_type]
    simp only [sumk]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.sum_sub_distrib, ← Finset.mul_sum, hgsum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have : (dA : ℝ) * (dB * q) + (w * 1 - dA * q) = (D - dA) * q + w := by rw [hD]; ring
    rw [this, hDq, hw]
    field_simp
    ring
  · rw [Fintype.sum_prod_type]
    have e : ∀ x : Fin dA, ∀ k : Fin dB, (if k = k0 then w * g x else q) ^ 2 =
        if k = k0 then (w * g x) ^ 2 else q ^ 2 := by
      intro x k; split_ifs <;> rfl
    simp only [e, sumk]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    simp only [mul_pow]
    rw [← Finset.mul_sum, hgsq]
    have : (dA : ℝ) * (dB * q ^ 2) + (w ^ 2 * (1 / ((dA : ℝ) - c)) - dA * q ^ 2) =
        (D - dA) * q ^ 2 + w ^ 2 * (1 / ((dA : ℝ) - c)) := by rw [hD]; ring
    rw [this, hDq2, hw]
    field_simp
    ring
  · intro x; simp

lemma partB (dA dB : ℕ) (hA : 1 ≤ dA) (hB : 1 ≤ dB) (c : ℝ) (hc0 : 0 ≤ c)
    (hc1 : c ≤ (dA : ℝ) - 1) :
    ∃ ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ, IsDensity ρ ∧
      purity ρ = 1 / ((dA : ℝ) * dB - c) ∧
      ∃ U ∈ Matrix.unitaryGroup (Fin dA × Fin dB) ℂ, ∃ E : Matrix (Fin dB) (Fin dB) ℂ,
        E.PosSemidef ∧ (1 - E).PosSemidef ∧ 0 < (postSelectA U E ρ).trace.re ∧
        purity (((postSelectA U E ρ).trace)⁻¹ • postSelectA U E ρ) = 1 / ((dA : ℝ) - c) := by
  set k0 : Fin dB := ⟨0, hB⟩
  obtain ⟨g, hg0, hgsum, hgsq⟩ := gsetup dA hA c hc0 hc1
  obtain ⟨f, w, hw0, hf0, hfsum, hfsq, hfk⟩ := fsetup dA dB hA hB c hc0 hc1 k0 g hg0 hgsum hgsq
  set ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ := Matrix.diagonal fun i => ((f i : ℝ) : ℂ) with hρ
  have hρd : IsDensity ρ := by
    refine ⟨diag_psd f hf0, ?_⟩
    rw [hρ, Matrix.trace_diagonal, ← Complex.ofReal_sum, hfsum, Complex.ofReal_one]
  have hρp : purity ρ = 1 / ((dA : ℝ) * dB - c) := by
    rw [hρ, purity_diag, hfsq]
  set e : Fin dB → ℝ := fun k => if k = k0 then 1 else 0 with he
  set E : Matrix (Fin dB) (Fin dB) ℂ := Matrix.diagonal fun k => ((e k : ℝ) : ℂ) with hE
  have hEpsd : E.PosSemidef := diag_psd _ (fun k => by simp only [he]; split_ifs <;> norm_num)
  have hE1 : (1 - E).PosSemidef := by
    have : (1 : Matrix (Fin dB) (Fin dB) ℂ) - E = Matrix.diagonal fun k => (((1 - e k) : ℝ) : ℂ) := by
      rw [hE, ← Matrix.diagonal_one, Matrix.diagonal_sub]
      congr 1; funext k; push_cast; rfl
    rw [this]
    exact diag_psd _ (fun k => by simp only [he]; split_ifs <;> norm_num)
  have hk : (1 : Matrix (Fin dA) (Fin dA) ℂ) ⊗ₖ E =
      Matrix.diagonal fun i : Fin dA × Fin dB => ((e i.2 : ℝ) : ℂ) := by
    rw [hE, ← Matrix.diagonal_one, Matrix.diagonal_kronecker_diagonal]
    congr 1; funext i; simp
  have hpost : postSelectA 1 E ρ = Matrix.diagonal fun x => ((w * g x : ℝ) : ℂ) := by
    unfold postSelectA
    rw [star_one, Matrix.mul_one, Matrix.one_mul, hk, hρ, Matrix.diagonal_mul_diagonal, ptr_diag]
    congr 1
    funext x
    rw [← Finset.sum_erase_add Finset.univ _ (Finset.mem_univ k0)]
    rw [Finset.sum_eq_zero]
    · simp only [he, if_true, Complex.ofReal_one, one_mul, zero_add, hfk]
    · intro k hk
      have hk' : k ≠ k0 := Finset.ne_of_mem_erase hk
      simp only [he, if_neg hk', Complex.ofReal_zero, zero_mul]
  refine ⟨ρ, hρd, hρp, 1, Submonoid.one_mem _, E, hEpsd, hE1, ?_, ?_⟩
  · rw [hpost, Matrix.trace_diagonal, ← Complex.ofReal_sum, Complex.ofReal_re, ← Finset.mul_sum, hgsum,
      mul_one]
    exact hw0
  · rw [hpost, Matrix.trace_diagonal, ← Complex.ofReal_sum, ← Finset.mul_sum, hgsum, mul_one]
    have : ((w : ℂ))⁻¹ • (Matrix.diagonal fun x => ((w * g x : ℝ) : ℂ)) =
        Matrix.diagonal fun x => ((g x : ℝ) : ℂ) := by
      rw [← Matrix.diagonal_smul]
      congr 1; funext x
      simp only [Pi.smul_apply, smul_eq_mul]
      push_cast
      field_simp
    rw [this, purity_diag, hgsq]

end TM6

open TM6

theorem solution (dA dB : ℕ) (hA : 1 ≤ dA) (hB : 1 ≤ dB) (c : ℝ) (hc0 : 0 ≤ c)
    (hc1 : c ≤ (dA : ℝ) - 1) :
    (∀ ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ, IsDensity ρ →
      purity ρ = 1 / ((dA : ℝ) * dB - c) →
      ∀ U ∈ Matrix.unitaryGroup (Fin dA × Fin dB) ℂ, ∀ E : Matrix (Fin dB) (Fin dB) ℂ,
        E.PosSemidef → (1 - E).PosSemidef → 0 < (postSelectA U E ρ).trace.re →
        purity (((postSelectA U E ρ).trace)⁻¹ • postSelectA U E ρ) ≤ 1 / ((dA : ℝ) - c)) ∧
    (∃ ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ, IsDensity ρ ∧
      purity ρ = 1 / ((dA : ℝ) * dB - c) ∧
      ∃ U ∈ Matrix.unitaryGroup (Fin dA × Fin dB) ℂ, ∃ E : Matrix (Fin dB) (Fin dB) ℂ,
        E.PosSemidef ∧ (1 - E).PosSemidef ∧ 0 < (postSelectA U E ρ).trace.re ∧
        purity (((postSelectA U E ρ).trace)⁻¹ • postSelectA U E ρ) = 1 / ((dA : ℝ) - c)) := by
  refine ⟨?_, partB dA dB hA hB c hc0 hc1⟩
  intro ρ hρ hpur U hU E hE _ hpos
  exact partA dA dB hB c hc1 ρ hρ hpur U hU E hE hpos
