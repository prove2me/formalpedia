-- Prove2me | Definitions.hex_aa.hex_8a.Def_NCOverlap
-- name    : NCOverlap
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:03:02.459361+00:00
-- url     : https://prove2.me/theorems/aa8adbd2-c7a8-5531-9af8-b9be02f60b09
-- title:
--   Spectral mass and the overlap of a projection
-- statement:
--   The maximum squared overlap with a vector of Schmidt rank at most $k$ is expressed through the sum of the $k$ largest reduced eigenvalues. For a channel and a nonnegative rate $R$, take $k=2^{\lfloor nR\rfloor}$ in the $n$-fold problem and maximize over joint input states. The supremum over $n$ of the $n$th roots of these maxima is the least uniform exponential base.
-- source:
--   Jinzhao Wang, Noncomputability of quantum, private and classical capacities, manuscript of December 13, 2026, Theorem 1 and its Lean formalization. Lean modules include Advances.Decay.Model, Advances.Decay.Words, Advances.Decay.SchmidtReshape, Advances.Decay.SchmidtProjection.

import Definitions.hex_e2.hex_6b.Def_NCModel
import Definitions.hex_9f.hex_2f.Def_NCAnalytic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/- Advances.Decay.Model -/
section
/-! # Leading Schmidt mass and uniform exponential decay

Block index n denotes n+1 uses. The vector v ranges over the full input
tensor product, with no assumption of separability. We use the spectral
form of the overlap and prove the variational characterization separately.
-/
noncomputable section
namespace Noncomputability.Advances
open Nonadditivity Entropy Channels RegularizedHolevo

def maxMass {I O K : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    [Fintype K] (N : KrausChannel I O K) (d : ℕ) : ℝ :=
  sSup {p | ∃ (v : I → ℂ) (hv : ∑ i, Complex.normSq (v i) = 1) (s : Finset O),
    s.card ≤ d ∧ p = ∑ i ∈ s, (N.output (pureState v hv)).weights i}

def rankBudget (R : ℝ) (n : ℕ) : ℕ := 2 ^ ⌊(↑(n+1:ℕ):ℝ) * R⌋₊

def overlap (T : Channel) (R : ℝ) (n : ℕ) : ℝ :=
  maxMass (positiveTensorPower T.kraus n) (rankBudget R n)

/-- A single strict base works simultaneously at every positive blocklength. -/
def ExponentialDecay (T : Channel) (R : ℝ) : Prop :=
  ∃ b : ℝ, 0 < b ∧ b < 1 ∧ ∀ n : ℕ, overlap T R n ≤ b^(n+1)

end Noncomputability.Advances
end
end

/- Advances.Decay.Words -/
section
/-! Grouping the two tensor factors across uses. -/
noncomputable section
namespace Noncomputability.Advances
open Polynomial

abbrev PairWords (E B : Type) (n : ℕ) := (Fin n → E) × (Fin n → B)
variable {E B : Type} {n : ℕ}

def wordMatrix (F : Fin n → Matrix (E × B) (E × B) ℂ) :
    Matrix (PairWords E B n) (PairWords E B n) ℂ :=
  Matrix.of fun x y => ∏ i, F i (x.1 i,x.2 i) (y.1 i,y.2 i)

variable [DecidableEq E] [DecidableEq B]

def pattern (D : Matrix (E × B) (E × B) ℂ) (S : Finset (Fin n)) :=
  wordMatrix fun i => if i ∈ S then D else 1

def layer (P : Matrix (E × B) (E × B) ℂ) (S : Finset (Fin n)) :=
  wordMatrix fun i => if i ∈ S then 1-P else P

def wordFilter (P : Matrix (E × B) (E × B) ℂ) (p : ℝ[X]) :
    Matrix (PairWords E B n) (PairWords E B n) ℂ :=
  ∑ S : Finset (Fin n), ((p.eval (S.card : ℝ) : ℝ) : ℂ) • layer P S

end Noncomputability.Advances
end
end

/- Advances.Decay.SchmidtReshape -/
section
/-! Rank bounds for sums of products of local maps on the two factors. -/

noncomputable section
namespace Noncomputability.Advances

open Finset

variable {E B : Type}

/-- Coefficient matrix of a bipartite vector. -/
def reshape (x : E × B → ℂ) : Matrix E B ℂ := Matrix.of fun i j => x (i,j)

@[simp] lemma reshape_apply (x : E × B → ℂ) (i : E) (j : B) : reshape x i j = x (i,j) := rfl

namespace Schmidt

variable {A : Type}

lemma reshape_sum (s : Finset A) (f : A → E × B → ℂ) :
    reshape (∑ a ∈ s, f a) = ∑ a ∈ s, reshape (f a) := by
  ext i j
  simp only [Matrix.sum_apply, reshape_apply, Finset.sum_apply]

lemma reshape_smul (c : ℂ) (x : E × B → ℂ) :
    reshape (c • x) = c • reshape x := rfl

variable [Fintype B]

lemma rank_add (M N : Matrix E B ℂ) : (M + N).rank ≤ M.rank + N.rank := by
  unfold Matrix.rank
  rw [Matrix.mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

lemma rank_sum (s : Finset A) (f : A → Matrix E B ℂ) :
    (∑ a ∈ s, f a).rank ≤ ∑ a ∈ s, (f a).rank := by
  refine sum_hom_rel (r := fun (M : Matrix E B ℂ) k => M.rank ≤ k) Matrix.rank_zero.le ?_
  intro a M k hk
  exact (rank_add (f a) M).trans (Nat.add_le_add_left hk _)

lemma rank_smul (c : ℂ) (M : Matrix E B ℂ) : (c • M).rank ≤ M.rank := by
  by_cases h : c = 0
  · simp [h]
  · exact (Matrix.rank_smul_of_mem_nonZeroDivisors M (mem_nonZeroDivisors_of_ne_zero h)).le

/-- A decomposition into products of local maps acts as a sum of two-sided
matrix multiplications, each of which cannot increase rank. -/
lemma rank_mulVec [Fintype E] [Fintype A] (T : Matrix (E × B) (E × B) ℂ)
    (L : A → Matrix E E ℂ) (R : A → Matrix B B ℂ)
    (hT : ∀ i j k l, T (i,j) (k,l) = ∑ a, L a i k * R a l j) (y : E × B → ℂ) :
    (reshape (T.mulVec y)).rank ≤ (reshape y).rank * Fintype.card A := by
  have hsum : reshape (T.mulVec y) = ∑ a, L a * (reshape y * R a) := by
    ext i j
    rw [reshape_apply, Matrix.mulVec, dotProduct]
    simp only [hT, sum_mul, Matrix.sum_apply, Matrix.mul_apply, reshape_apply, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [Fintype.sum_prod_type]
    exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by ring
  rw [hsum]
  refine (rank_sum _ _).trans ?_
  calc
    _ ≤ ∑ _a : A, (reshape y).rank := by
      exact sum_le_sum fun a _ => (Matrix.rank_mul_le_right _ _).trans
        (Matrix.rank_mul_le_left _ _)
    _ = _ := by rw [sum_const, card_univ, smul_eq_mul, mul_comm]

end Schmidt
end Noncomputability.Advances
end
end

/- Advances.Decay.SchmidtProjection -/
section
/-! Orthogonal projections onto selected eigenvectors. In particular the
nonzero spectrum of `YYᴴ` supplies a projection fixing every column of `Y`. -/

noncomputable section
namespace Noncomputability.Advances.Schmidt
open Finset Nonadditivity.Entropy
open scoped Matrix ComplexOrder

variable {E B : Type} [Fintype E] [DecidableEq E] [Fintype B]

lemma trace_conj (U : unitary (Matrix E E ℂ)) (A : Matrix E E ℂ) :
    (Unitary.conjStarAlgAut ℂ _ U A).trace = A.trace := by
  rw [Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self,
    Matrix.one_mul]

private def mask (s : Finset E) := Matrix.diagonal (fun i => if i ∈ s then (1 : ℂ) else 0)

private def cut (U : unitary (Matrix E E ℂ)) (s : Finset E) :=
  Unitary.conjStarAlgAut ℂ _ U (mask s)

private lemma cut_proj (U : unitary (Matrix E E ℂ)) (s : Finset E) :
    (cut U s).IsHermitian ∧ cut U s * cut U s = cut U s ∧
      (cut U s).trace = s.card ∧ (cut U s).rank ≤ s.card := by
  have hs : star (mask s) = mask s :=
    (Matrix.isHermitian_diagonal_of_self_adjoint _
      (show IsSelfAdjoint (fun i => if i ∈ s then (1 : ℂ) else 0)
        from funext fun i => by by_cases h : i ∈ s <;> simp [h])).eq
  have hi : mask s * mask s = mask s := by
    unfold mask
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    split <;> simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · change star (cut U s) = cut U s
    rw [cut, ← map_star, hs]
  · rw [cut, ← map_mul, hi]
  · rw [cut, trace_conj, mask, Matrix.trace_diagonal,
      sum_ite_mem univ s (fun _ => (1 : ℂ)), univ_inter, sum_const, nsmul_eq_mul, mul_one]
  · rw [cut, Unitary.conjStarAlgAut_apply]
    refine (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans ?_)
    rw [mask, Matrix.rank_diagonal, Fintype.card_subtype]
    exact card_le_card (fun i hi' => by
      by_contra h
      simpa [h] using (mem_filter.mp hi').2)

lemma support (Y : Matrix E B ℂ) :
    ∃ P : Matrix E E ℂ, P.IsHermitian ∧ P * P = P ∧ P.trace = Y.rank ∧ P * Y = Y := by
  let H := (Matrix.posSemidef_self_mul_conjTranspose Y).isHermitian
  let U := H.eigenvectorUnitary
  let s := univ.filter (fun i => H.eigenvalues i ≠ 0)
  have hcard : s.card = Y.rank := by
    rw [← Matrix.rank_self_mul_conjTranspose Y, H.rank_eq_card_non_zero_eigs,
      Fintype.card_subtype]
  have hfix : cut U s * (Y * Yᴴ) = Y * Yᴴ := by
    rw [H.spectral_theorem]
    unfold cut U
    rw [← map_mul]
    congr 1
    rw [mask, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    by_cases h : H.eigenvalues i = 0 <;> simp [s, h]
  obtain ⟨h₁, h₂, ht, _⟩ := cut_proj U s
  refine ⟨cut U s, h₁, h₂, ht.trans (by rw [hcard]), ?_⟩
  have h : (cut U s * Y - Y) * Yᴴ = 0 := by
    rw [Matrix.sub_mul, Matrix.mul_assoc, hfix, sub_self]
  apply sub_eq_zero.mp
  apply Matrix.self_mul_conjTranspose_eq_zero.mp
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.mul_sub, ← Matrix.mul_assoc,
    h, Matrix.zero_mul, sub_zero]

lemma spectral_cut_trace (ρ : DensityMatrix E) (s : Finset E) :
    ∃ P : Matrix E E ℂ, P.IsHermitian ∧ P * P = P ∧ P.trace = (s.card : ℂ) ∧
      P.rank ≤ s.card ∧
      (P * ρ.matrix).trace = ↑(∑ i ∈ s, ρ.weights i) := by
  let U := ρ.positive.isHermitian.eigenvectorUnitary
  let D := Matrix.diagonal fun i => (ρ.weights i : ℂ)
  have h : ρ.matrix = Unitary.conjStarAlgAut ℂ _ U D := ρ.positive.isHermitian.spectral_theorem
  obtain ⟨h₁, h₂, ht, hr⟩ := cut_proj U s
  refine ⟨cut U s, h₁, h₂, ht, hr, ?_⟩
  rw [cut, h, ← map_mul, trace_conj, mask, Matrix.diagonal_mul_diagonal,
    Matrix.trace_diagonal, Complex.ofReal_sum]
  conv_rhs => rw [← univ_inter s, ← sum_ite_mem]
  refine sum_congr rfl fun i _ => ?_
  split <;> simp

lemma spectral_cut (ρ : DensityMatrix E) (s : Finset E) :
    ∃ P : Matrix E E ℂ, P.IsHermitian ∧ P * P = P ∧ P.rank ≤ s.card ∧
      (P * ρ.matrix).trace = ↑(∑ i ∈ s, ρ.weights i) := by
  obtain ⟨P, h₁, h₂, _, hr, ht⟩ := spectral_cut_trace ρ s
  exact ⟨P, h₁, h₂, hr, ht⟩

end Noncomputability.Advances.Schmidt
end
end

/- Advances.Decay.SchmidtSelection -/
section
/-! Rounding a fractional choice of eigenvectors to a subfamily of the
same size can only increase its weight if we choose the largest entries. -/

namespace Noncomputability.Advances.Schmidt
open Finset

variable {E : Type} [DecidableEq E]

private lemma top (w : E → ℝ) (u : Finset E) (k : ℕ) (hk : k ≤ u.card) :
    ∃ s : Finset E, s ⊆ u ∧ s.card = k ∧
      ∀ i ∈ s, ∀ j ∈ u, j ∉ s → w j ≤ w i := by
  induction k generalizing u with
  | zero => exact ⟨∅, empty_subset u, rfl, by simp⟩
  | succ k ih =>
    obtain ⟨p, hp, hmax⟩ := u.exists_max_image w (card_pos.mp (by omega))
    obtain ⟨s, hsu, hk', hs⟩ := ih (u.erase p) (by rw [card_erase_of_mem hp]; omega)
    have hn : p ∉ s := fun h => (mem_erase.mp (hsu h)).1 rfl
    refine ⟨insert p s, insert_subset hp (hsu.trans (erase_subset _ _)), ?_, ?_⟩
    · rw [card_insert_of_notMem hn, hk']
    · intro i hi j hj hn'
      rcases mem_insert.mp hi with rfl | hi
      · exact hmax j hj
      · have hjp : j ≠ p := fun h => hn' (mem_insert.mpr (.inl h))
        exact hs i hi j (mem_erase.mpr ⟨hjp, hj⟩)
          (fun h => hn' (mem_insert.mpr (.inr h)))

variable [Fintype E]

/-- The diagonal of a rank-`k` orthogonal projection consists of numbers
in `[0,1]` summing to `k`. Such coefficients cannot beat a set of `k` indices. -/
lemma select (a w : E → ℝ) (k : ℕ) (hk : k ≤ Fintype.card E)
    (ha : ∀ i, 0 ≤ a i) (ha' : ∀ i, a i ≤ 1) (hw : ∀ i, 0 ≤ w i)
    (haSum : ∑ i, a i = k) :
    ∃ s : Finset E, s.card = k ∧ (∑ i, a i * w i) ≤ ∑ i ∈ s, w i := by
  obtain ⟨s, _, hcard, htop⟩ := top w univ k (by simpa using hk)
  refine ⟨s, hcard, ?_⟩
  by_cases hall : s = univ
  · rw [hall]
    exact sum_le_sum fun i _ => mul_le_of_le_one_left (hw i) (ha' i)
  obtain ⟨p, hp, hmax⟩ := sᶜ.exists_max_image w (by
    by_contra! h
    exact hall (by simpa using h))
  let t := w p
  calc
    _ ≤ ∑ i, (a i * t + if i ∈ s then w i - t else 0) := by
      refine sum_le_sum fun i _ => ?_
      by_cases hi : i ∈ s
      · rw [if_pos hi]
        have ht : t ≤ w i := htop i hi p (mem_univ p) (mem_compl.mp hp)
        linarith only [mul_le_of_le_one_left (sub_nonneg.mpr ht) (ha' i)]
      · rw [if_neg hi, add_zero]
        exact mul_le_mul_of_nonneg_left (hmax i (mem_compl.mpr hi)) (ha i)
    _ = _ := by
      rw [sum_add_distrib, ← sum_mul, haSum, sum_ite_mem, univ_inter, sum_sub_distrib,
        sum_const, nsmul_eq_mul, hcard]
      ring

end Noncomputability.Advances.Schmidt
end

/- Advances.Decay.Schmidt -/
section
/-!
# Schmidt truncation

Regard the coefficients of a bipartite vector as a rectangular matrix.
The Schmidt rank is the matrix rank, and the reduced state on the first
factor is the product of the matrix with its adjoint. The largest overlap
with a unit vector of rank at most `K` is attained by retaining the leading
Schmidt coefficients and normalizing.
-/

noncomputable section
namespace Noncomputability.Advances
open Nonadditivity.Entropy Finset
open scoped Matrix ComplexOrder

variable {E B : Type} [Fintype E] [Fintype B]

namespace Schmidt

lemma trace_as_sum (X Y : Matrix E B ℂ) :
    (X * Yᴴ).trace = ∑ p : E × B, X p.1 p.2 * star (Y p.1 p.2) := by
  simp only [Fintype.sum_prod_type, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply]

lemma gram_as_sum (X : Matrix E B ℂ) :
    (X * Xᴴ).trace.re = ∑ p : E × B, ‖X p.1 p.2‖ ^ 2 := by
  simp only [trace_as_sum, Complex.re_sum, Complex.star_def, Complex.mul_conj,
    Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- Cauchy–Schwarz for the coefficient matrices. -/
lemma overlap_le (X Y : Matrix E B ℂ) :
    Complex.normSq (X * Yᴴ).trace ≤ (X * Xᴴ).trace.re * (Y * Yᴴ).trace.re := by
  rw [Complex.normSq_eq_norm_sq, trace_as_sum, gram_as_sum, gram_as_sum]
  refine le_trans ?_ (sum_mul_sq_le_sq_mul_sq univ (fun p : E × B => ‖X p.1 p.2‖)
    (fun p => ‖Y p.1 p.2‖))
  apply pow_le_pow_left₀ (norm_nonneg _)
  simpa only [norm_mul, norm_star] using
    (norm_sum_le univ (fun p : E × B => X p.1 p.2 * star (Y p.1 p.2)))

lemma gram_proj (X : Matrix E B ℂ) (P : Matrix E E ℂ) (hP : P.IsHermitian)
    (hi : P * P = P) :
    (P * X * (P * X)ᴴ).trace = (P * (X * Xᴴ)).trace := by
  rw [Matrix.conjTranspose_mul, hP.eq, Matrix.mul_assoc, ← Matrix.mul_assoc X,
    ← Matrix.mul_assoc P, Matrix.trace_mul_cycle, hi]

lemma fixed_overlap (X Y : Matrix E B ℂ) (P : Matrix E E ℂ)
    (hP : P.IsHermitian) (hfix : P * Y = Y) :
    (P * X * Yᴴ).trace = (X * Yᴴ).trace := by
  have h : Yᴴ * P = Yᴴ := by
    simpa only [Matrix.conjTranspose_mul, hP.eq] using congrArg Matrix.conjTranspose hfix
  rw [Matrix.trace_mul_cycle, h, Matrix.trace_mul_comm]

variable [DecidableEq E]

private lemma diag_bounds (R : Matrix E E ℂ) (hR : R.IsHermitian) (h₂ : R * R = R) (i : E) :
    0 ≤ (R i i).re ∧ (R i i).re ≤ 1 := by
  have hpos (P : Matrix E E ℂ) (hP : P.IsHermitian) (hi : P * P = P) : 0 ≤ (P i i).re := by
    have h := Matrix.posSemidef_self_mul_conjTranspose P
    rw [hP.eq, hi] at h
    exact (Complex.nonneg_iff.mp h.diag_nonneg).1
  have hneg := hpos (1 - R) (Matrix.isHermitian_one.sub hR) (by
    rw [sub_mul, one_mul, mul_sub, mul_one, h₂, sub_self, sub_zero])
  exact ⟨hpos R hR h₂, sub_nonneg.mp (by simpa using hneg)⟩

/-- In the eigenbasis of `ρ` a projection defines a fractional selection of
eigenvectors. Its diagonal sums to its rank, so we may round it using `select`. -/
lemma projection_weight (ρ : DensityMatrix E) (P : Matrix E E ℂ)
    (hP : P.IsHermitian) (hi : P * P = P) (k : ℕ) (hk : k ≤ Fintype.card E)
    (ht : P.trace = k) :
    ∃ s : Finset E, s.card = k ∧ (P * ρ.matrix).trace.re ≤ ∑ i ∈ s, ρ.weights i := by
  let U := ρ.positive.isHermitian.eigenvectorUnitary
  let D := Matrix.diagonal fun i => (ρ.weights i : ℂ)
  let f := Unitary.conjStarAlgAut ℂ _ U
  let R := f.symm P
  have hρ : ρ.matrix = f D := ρ.positive.isHermitian.spectral_theorem
  have hf : f R = P := f.apply_symm_apply P
  have hR : R.IsHermitian := by
    change star (f.symm P) = _
    rw [← map_star, show star P = P from hP.eq]
  have hr : R * R = R := by rw [show R = f.symm P from rfl, ← map_mul, hi]
  have hb := diag_bounds R hR hr
  have hsum : ∑ i, (R i i).re = k := by
    have htR : R.trace = k := (trace_conj U R).symm.trans (hf ▸ ht : (f R).trace = k)
    simpa only [Matrix.trace, Matrix.diag_apply, Complex.re_sum, Complex.natCast_re]
      using congrArg Complex.re htR
  obtain ⟨s, hs, hle⟩ := select (fun i => (R i i).re) ρ.weights k hk
    (fun i => (hb i).1) (fun i => (hb i).2) ρ.weights_nonneg hsum
  refine ⟨s, hs, ?_⟩
  rw [← hf, hρ, ← map_mul, show f = Unitary.conjStarAlgAut ℂ _ U from rfl, trace_conj]
  simpa only [D, Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal,
    Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    using hle

end Schmidt
open Schmidt

variable [DecidableEq E]

/-- Any trial matrix of rank at most `K` has squared overlap bounded by the
mass of at most `K` Schmidt coefficients, times its own squared norm. -/
theorem schmidt_upper (X Y : Matrix E B ℂ) (ρ : DensityMatrix E)
    (hρ : ρ.matrix = X * Xᴴ) (K : ℕ) (hY : Y.rank ≤ K) :
    ∃ s : Finset E, s.card ≤ K ∧
      Complex.normSq (X * Yᴴ).trace ≤ (∑ i ∈ s, ρ.weights i) * (Y * Yᴴ).trace.re := by
  obtain ⟨P, hP, hi, ht, hfix⟩ := support Y
  obtain ⟨s, hs, hw⟩ := projection_weight ρ P hP hi Y.rank Y.rank_le_card_height ht
  refine ⟨s, hs.le.trans hY, ?_⟩
  have h := overlap_le (P * X) Y
  rw [fixed_overlap X Y P hP hfix, gram_proj X P hP hi, ← hρ] at h
  exact h.trans (mul_le_mul_of_nonneg_right hw
    (Complex.nonneg_iff.mp (Matrix.posSemidef_self_mul_conjTranspose Y).trace_nonneg).1)

/-- The normalized truncation to any positive-mass subset attains that mass. -/
theorem schmidt_lower (X : Matrix E B ℂ) (ρ : DensityMatrix E)
    (hρ : ρ.matrix = X * Xᴴ) (s : Finset E) (hs : 0 < ∑ i ∈ s, ρ.weights i) :
    ∃ Y : Matrix E B ℂ, Y.rank ≤ s.card ∧ (Y * Yᴴ).trace = 1 ∧
      Complex.normSq (X * Yᴴ).trace = ∑ i ∈ s, ρ.weights i := by
  obtain ⟨P, hP, hi, hr, hw⟩ := spectral_cut ρ s
  let t := Real.sqrt (∑ i ∈ s, ρ.weights i)
  have ht : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hs).ne'
  have ht₂ : t * t = ∑ i ∈ s, ρ.weights i := Real.mul_self_sqrt hs.le
  have hgram : (P * X * (P * X)ᴴ).trace = (t : ℂ) * t := by
    rw [gram_proj X P hP hi, ← hρ, hw, ← Complex.ofReal_mul, ht₂]
  have hcross : (X * (P * X)ᴴ).trace = (t : ℂ) * t := by
    rw [Matrix.conjTranspose_mul, hP.eq, ← Matrix.mul_assoc, Matrix.trace_mul_comm,
      ← hρ, hw, ← Complex.ofReal_mul, ht₂]
  refine ⟨P * ((t : ℂ)⁻¹ • X), (Matrix.rank_mul_le_left _ _).trans hr, ?_, ?_⟩
  · rw [Matrix.mul_smul, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.trace_smul, Matrix.trace_smul, hgram]
    simp only [smul_eq_mul, Complex.star_def, map_inv₀, Complex.conj_ofReal]
    field_simp
  · rw [Matrix.mul_smul, Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.trace_smul,
      hcross]
    simp only [smul_eq_mul, Complex.star_def, map_inv₀, Complex.conj_ofReal,
      inv_mul_cancel_left₀ ht, Complex.normSq_ofReal, ht₂]

end Noncomputability.Advances
end
end

/- Advances.Decay.IsometryBase -/
section
/-! The concrete Stinespring isometry. We use ordinary coordinate vectors,
so squared norms are sums of `Complex.normSq` and overlaps are traces of
products of coefficient matrices. -/

noncomputable section
namespace Noncomputability.Advances
open Nonadditivity Entropy Channels RegularizedHolevo Finset
open scoped Matrix

namespace Dilation

variable {I O B : Type} [Fintype I] [Fintype O] [Fintype B]

def energy (x : I → ℂ) : ℝ := ∑ i, Complex.normSq (x i)

lemma energy_nonneg (x : I → ℂ) : 0 ≤ energy x :=
  sum_nonneg fun _ _ => Complex.normSq_nonneg _

lemma self_dot (x : I → ℂ) : star x ⬝ᵥ x = (energy x : ℂ) := by
  simp only [energy, Complex.ofReal_sum, dotProduct, Pi.star_apply, Complex.star_def,
    Complex.normSq_eq_conj_mul_self]

lemma cross_dot (x y : O × B → ℂ) :
    (reshape x * (reshape y)ᴴ).trace = star y ⬝ᵥ x := by
  rw [Schmidt.trace_as_sum, dotProduct]
  exact sum_congr rfl fun p _ => mul_comm _ _

lemma norm_dot (x : O × B → ℂ) :
    (reshape x * (reshape x)ᴴ).trace = (energy x : ℂ) := by
  rw [cross_dot, self_dot]

lemma dot_bound (x y : I → ℂ) :
    Complex.normSq (star y ⬝ᵥ x) ≤ energy x * energy y := by
  rw [Complex.normSq_eq_norm_sq, dotProduct]
  unfold energy
  simp only [Complex.normSq_eq_norm_sq]
  refine le_trans ?_ (sum_mul_sq_le_sq_mul_sq univ (fun i => ‖x i‖) (fun i => ‖y i‖))
  apply pow_le_pow_left₀ (norm_nonneg _)
  simpa only [Pi.star_apply, norm_mul, norm_star, mul_comm] using
    (norm_sum_le univ (fun i => star y i * x i))

lemma normalize (x : I → ℂ) (hx : 0 < energy x) :
    ∃ v : I → ℂ, energy v = 1 ∧ x = (Real.sqrt (energy x) : ℂ) • v := by
  let t := Real.sqrt (energy x)
  have ht : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hx).ne'
  refine ⟨(t : ℂ)⁻¹ • x, ?_, (smul_inv_smul₀ ht x).symm⟩
  simp only [energy, Pi.smul_apply, smul_eq_mul, Complex.normSq_mul, ← mul_sum,
    map_inv₀, Complex.normSq_ofReal]
  rw [show t * t = energy x from Real.mul_self_sqrt hx.le]
  exact inv_mul_cancel₀ hx.ne'

variable [DecidableEq I] (N : KrausChannel I O B)

def iso : Matrix (O × B) I ℂ := Matrix.of fun p i => N.kraus p.2 p.1 i

def proj := iso N * (iso N)ᴴ

lemma isometry : (iso N)ᴴ * iso N = 1 := by
  rw [← N.complete]
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, iso, Matrix.of_apply,
    Fintype.sum_prod_type, Matrix.sum_apply]
  exact sum_comm

lemma energy_iso (v : I → ℂ) : energy (iso N *ᵥ v) = energy v := by
  apply Complex.ofReal_injective
  rw [← self_dot, ← self_dot, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, isometry, Matrix.one_mulVec]

lemma energy_proj (y : O × B → ℂ) : energy (proj N *ᵥ y) = energy ((iso N)ᴴ *ᵥ y) := by
  rw [proj, ← Matrix.mulVec_mulVec, energy_iso]

lemma pairing (v : I → ℂ) (y : O × B → ℂ) :
    (reshape (iso N *ᵥ v) * (reshape y)ᴴ).trace = star ((iso N)ᴴ *ᵥ y) ⬝ᵥ v := by
  rw [cross_dot, Matrix.dotProduct_mulVec, Matrix.star_mulVec,
    Matrix.conjTranspose_conjTranspose]

lemma gram [DecidableEq O] (v : I → ℂ) (hv : energy v = 1) :
    (N.output (pureState v hv)).matrix = reshape (iso N *ᵥ v) * (reshape (iso N *ᵥ v))ᴴ :=
  N.map_rankOne_eq_gram v

end Dilation

/-- Kraus index in the second output register. -/
def stinespring (T : Channel) : Matrix (Fin T.output × Fin T.env) (Fin T.input) ℂ :=
  Dilation.iso T.kraus

def rangeProj (T : Channel) := stinespring T * (stinespring T)ᴴ

theorem stinespring_isometry (T : Channel) : (stinespring T)ᴴ * stinespring T = 1 :=
  Dilation.isometry T.kraus

theorem rangeProj_hermitian (T : Channel) : (rangeProj T).IsHermitian := by
  rw [Matrix.IsHermitian, rangeProj, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

theorem rangeProj_idem (T : Channel) : rangeProj T * rangeProj T = rangeProj T := by
  rw [rangeProj, Matrix.mul_assoc, ← Matrix.mul_assoc (stinespring T)ᴴ,
    stinespring_isometry, Matrix.one_mul]

end Noncomputability.Advances
end
end

/- Advances.Decay.Mass -/
section
/-! # Bounds and extremal properties of leading spectral mass -/
noncomputable section
namespace Noncomputability.Advances
open Nonadditivity Entropy Channels RegularizedHolevo Finset

variable {I O K : Type} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    [Fintype K] (N : KrausChannel I O K) (d : ℕ)

theorem mass_le_one (ρ : DensityMatrix O) (s : Finset O) :
    ∑ i ∈ s, ρ.weights i ≤ 1 :=
  (sum_le_sum_of_subset_of_nonneg (subset_univ s)
    (fun i _ _ => ρ.weights_nonneg i)).trans_eq ρ.weights_sum

theorem mass_le_maxMass (v : I → ℂ) (hv : ∑ i, Complex.normSq (v i) = 1)
    (s : Finset O) (hs : s.card ≤ d) :
    ∑ i ∈ s, (N.output (pureState v hv)).weights i ≤ maxMass N d := by
  refine le_csSup ?_ ⟨v,hv,s,hs,rfl⟩
  refine ⟨1, ?_⟩
  rintro _ ⟨v,hv,s,_,rfl⟩
  exact mass_le_one _ s

theorem basis_unit (j : I) : ∑ i, Complex.normSq (if i = j then 1 else 0) = 1 := by
  simp [apply_ite Complex.normSq]

variable [Nonempty I]

theorem maxMass_le {w : ℝ} (h : ∀ (v : I → ℂ) (hv : ∑ i, Complex.normSq (v i) = 1)
    (s : Finset O), s.card ≤ d → ∑ i ∈ s, (N.output (pureState v hv)).weights i ≤ w) :
    maxMass N d ≤ w := by
  obtain ⟨j⟩ := ‹Nonempty I›
  refine csSup_le ⟨0,_,basis_unit j,∅,by simp,by simp⟩ ?_
  rintro _ ⟨v,hv,s,hs,rfl⟩
  exact h v hv s hs

theorem maxMass_pos (hd : 0 < d) : 0 < maxMass N d := by
  obtain ⟨j⟩ := ‹Nonempty I›
  let ρ := N.output (pureState _ (basis_unit j))
  obtain ⟨i,hi⟩ : ∃ i, 0 < ρ.weights i := by
    by_contra! h
    have hn : ∑ i, ρ.weights i ≤ 0 := sum_nonpos (fun i _ => h i)
    rw [ρ.weights_sum] at hn
    exact one_pos.not_ge hn
  have h := mass_le_maxMass N d _ (basis_unit j) {i} (by rw [card_singleton]; omega)
  rw [sum_singleton] at h
  exact hi.trans_le h

theorem maxMass_le_one : maxMass N d ≤ 1 :=
  maxMass_le N d fun _ _ s _ => mass_le_one _ s

theorem rankBudget_pos (R : ℝ) (n : ℕ) : 0 < rankBudget R n := by
  unfold rankBudget
  positivity

theorem overlap_pos (T : Channel) (R : ℝ) (n : ℕ) : 0 < overlap T R n := by
  let _ : NeZero T.input := ⟨T.input_pos.ne'⟩
  exact maxMass_pos _ _ (rankBudget_pos R n)

theorem overlap_le_one (T : Channel) (R : ℝ) (n : ℕ) : overlap T R n ≤ 1 := by
  let _ : NeZero T.input := ⟨T.input_pos.ne'⟩
  exact maxMass_le_one _ _

end Noncomputability.Advances
end
end

/- Advances.Decay.IsometryMass -/
section
/-! The overlap identity and error estimate for a single Kraus channel.
The error estimate uses the unnormalized projected vector. This way the
squared error is compared directly to the mass missed by a Schmidt cut. -/

noncomputable section
namespace Noncomputability.Advances.Dilation
open Nonadditivity Entropy Channels RegularizedHolevo Finset
open scoped Matrix

variable {I O B : Type} [Fintype I] [Fintype O] [Fintype B]

private lemma distance (x z : I → ℂ) :
    energy (z - x) = energy z + energy x - 2 * (star z ⬝ᵥ x).re := by
  unfold energy
  rw [dotProduct, Complex.re_sum, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [Pi.sub_apply, ← Complex.normSq_neg, neg_sub, Complex.normSq_sub,
    Pi.star_apply, Complex.star_def, mul_comm (x i), add_comm]

private lemma twice_re {c : ℂ} {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : Complex.normSq c ≤ x * y) : 2 * c.re ≤ x + y := by
  rw [Complex.normSq_apply] at h
  by_contra! hn
  have hs := mul_pos (sub_pos.mpr hn) (show 0 < 2 * c.re + (x+y) by linarith)
  nlinarith [sq_nonneg (x-y), sq_nonneg c.im]

variable [DecidableEq I] [DecidableEq O] (N : KrausChannel I O B)

/-- If a low-rank vector approximates the isometric image of an arbitrary
nonzero input, truncating the normalized output loses at most the relative
squared error. The approximating vector may itself vanish. -/
lemma mass_of_close (u : I → ℂ) (z : O × B → ℂ) (hu : 0 < energy u) :
    ∃ (v : I → ℂ) (hv : energy v = 1) (s : Finset O), s.card ≤ (reshape z).rank ∧
      (1 - ∑ i ∈ s, (N.output (pureState v hv)).weights i) * energy u ≤
        energy (z - iso N *ᵥ u) := by
  obtain ⟨v,hv,he⟩ := normalize u hu
  let ρ := N.output (pureState v hv)
  obtain ⟨s, hs, h⟩ := schmidt_upper _ (reshape z) ρ (gram N v hv) _ le_rfl
  rw [norm_dot, Complex.ofReal_re, cross_dot] at h
  let m := ∑ i ∈ s, ρ.weights i
  have hm : 0 ≤ m := sum_nonneg fun i _ => ρ.weights_nonneg i
  have hbound : Complex.normSq (star z ⬝ᵥ iso N *ᵥ u) ≤ (energy u * m) * energy z := by
    conv_lhs => rw [he, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul,
      Complex.normSq_mul, Complex.normSq_ofReal, Real.mul_self_sqrt hu.le]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h hu.le
  refine ⟨v, hv, s, hs, ?_⟩
  change (1 - m) * energy u ≤ _
  rw [distance, energy_iso]
  linarith only [twice_re (mul_nonneg hu.le hm) (energy_nonneg z) hbound]

/-- Convert the spectral supremum into a bound on projected trial vectors,
and conversely. -/
lemma maxMass_le_iff [Nonempty I] (d : ℕ) (w : ℝ) (hw : 0 ≤ w) :
    maxMass N d ≤ w ↔ ∀ y : O × B → ℂ, energy y = 1 → (reshape y).rank ≤ d →
      energy (proj N *ᵥ y) ≤ w := by
  constructor
  · intro hw' y hy hr
    rw [energy_proj]
    let u := (iso N)ᴴ *ᵥ y
    change energy u ≤ w
    by_cases hu : 0 < energy u
    · obtain ⟨v,hv,he⟩ := normalize u hu
      obtain ⟨s, hs, h⟩ := schmidt_upper _ (reshape y) _ (gram N v hv) d hr
      rw [norm_dot, hy, Complex.ofReal_re, mul_one, pairing] at h
      have hid : Complex.normSq (star u ⬝ᵥ v) = energy u := by
        conv_lhs => rw [he, star_smul, smul_dotProduct, self_dot, hv]
        simp [Complex.normSq_ofReal, Real.mul_self_sqrt hu.le]
      rw [← hid]
      exact h.trans ((mass_le_maxMass N d v hv s hs).trans hw')
    · exact (le_of_not_gt hu).trans hw
  · intro hw'
    refine maxMass_le N d fun v hv s hs => ?_
    by_cases hp : 0 < ∑ i ∈ s, (N.output (pureState v hv)).weights i
    · obtain ⟨Y, hr, hn, ht⟩ := schmidt_lower _ _ (gram N v hv) s hp
      let y : O × B → ℂ := fun p => Y p.1 p.2
      have hy : reshape y = Y := rfl
      have hy₁ : energy y = 1 := by
        apply Complex.ofReal_injective
        rw [← norm_dot, hy, hn, Complex.ofReal_one]
      have hwY := hw' y hy₁ (by rw [hy]; exact hr.trans hs)
      rw [energy_proj] at hwY
      rw [← ht, ← hy, pairing]
      have hb := dot_bound v ((iso N)ᴴ *ᵥ y)
      rw [show energy v = 1 from hv, one_mul] at hb
      exact hb.trans hwY
    · exact (le_of_not_gt hp).trans hw

end Noncomputability.Advances.Dilation
end
end

/- Advances.Decay.IsometryCoordinates -/
section
/-!
# Coordinate change for block vectors

The block input and the two grouped outputs are strings in the same order
as the left-associated Kraus tensor power. The change of coordinates is
a bijection on the entire space of vectors.
-/

noncomputable section
namespace Noncomputability.Advances.Dilation
open Nonadditivity Entropy Channels RegularizedHolevo Finset
open scoped Matrix

def coords (A : Type) : (n : ℕ) → (Fin (n+1) → A) ≃ PositiveTensorIndex A n
  | 0 => ⟨fun x => x 0, fun x _ => x, fun x => funext fun i =>
      congrArg x (by omega : 0 = i), fun _ => rfl⟩
  | n+1 =>
    ((Fin.snocEquiv (fun _ : Fin (n+1+1) => A)).symm.trans (Equiv.prodComm _ _)).trans
      ((coords A n).prodCongr (Equiv.refl _))

variable {I O B : Type} {n : ℕ}

def pairCoords (O B : Type) (n : ℕ) :
    PairWords O B (n+1) ≃ PositiveTensorIndex O n × PositiveTensorIndex B n :=
  (coords O n).prodCongr (coords B n)

def asBlock (O B : Type) (n : ℕ) :
    (PairWords O B (n+1) → ℂ) ≃ (PositiveTensorIndex O n × PositiveTensorIndex B n → ℂ) :=
  (pairCoords O B n).arrowCongr (Equiv.refl _)

variable [Fintype I] [Fintype O] [Fintype B]

lemma energy_block (x : PairWords O B (n+1) → ℂ) :
    energy (asBlock O B n x) = energy x :=
  (pairCoords O B n).symm.sum_comp (fun i => Complex.normSq (x i))

omit [Fintype O] in
lemma rank_block (x : PairWords O B (n+1) → ℂ) :
    (reshape (asBlock O B n x)).rank = (reshape x).rank :=
  Matrix.rank_submatrix (reshape x) (coords O n).symm (coords B n).symm

variable [DecidableEq I] [DecidableEq O] (N : KrausChannel I O B)

lemma kraus_power (x : Fin (n+1) → O) (b : Fin (n+1) → B) (v : Fin (n+1) → I) :
    (positiveTensorPower N n).kraus (coords B n b) (coords O n x) (coords I n v) =
      ∏ i, N.kraus (b i) (x i) (v i) := by
  induction n with
  | zero => rw [Fin.prod_univ_one]; rfl
  | succ n ih =>
    change (positiveTensorPower N n).kraus (coords B n fun i => b i.castSucc)
      (coords O n fun i => x i.castSucc) (coords I n fun i => v i.castSucc) *
      N.kraus (b (Fin.last _)) (x (Fin.last _)) (v (Fin.last _)) = _
    rw [Fin.prod_univ_castSucc, ih]

lemma proj_power (x y : PairWords O B (n+1)) :
    proj (positiveTensorPower N n) (pairCoords O B n x) (pairCoords O B n y) =
      wordMatrix (fun _ => proj N) x y := by
  rcases x with ⟨x,b⟩
  rcases y with ⟨y,c⟩
  simp only [proj, wordMatrix, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    iso, pairCoords, Equiv.prodCongr_apply]
  rw [← (coords I n).sum_comp]
  change (∑ v, (positiveTensorPower N n).kraus (coords B n b) (coords O n x) (coords I n v) *
      star ((positiveTensorPower N n).kraus (coords B n c) (coords O n y) (coords I n v))) =
    ∏ i, ∑ k, N.kraus (b i) (x i) k * star (N.kraus (c i) (y i) k)
  simp only [kraus_power, star_prod]
  rw [Fintype.prod_sum]
  exact sum_congr rfl fun v _ => (prod_mul_distrib).symm

lemma proj_block (y : PairWords O B (n+1) → ℂ) :
    asBlock O B n (wordMatrix (fun _ => proj N) *ᵥ y) =
      proj (positiveTensorPower N n) *ᵥ asBlock O B n y := by
  funext z
  obtain ⟨x, rfl⟩ := (pairCoords O B n).surjective z
  change (wordMatrix (fun _ => proj N) *ᵥ y) ((pairCoords O B n).symm (pairCoords O B n x)) = _
  rw [Equiv.symm_apply_apply, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
  conv_rhs => rw [← (pairCoords O B n).sum_comp]
  refine sum_congr rfl fun b _ => ?_
  rw [proj_power]
  change _ = _ * y ((pairCoords O B n).symm (pairCoords O B n b))
  rw [Equiv.symm_apply_apply]

end Noncomputability.Advances.Dilation
end
end

/- Advances.Decay.Isometry -/
section
/-!
# Variational form of the block overlap

At every positive blocklength, taking the largest Schmidt mass over
channel inputs and the largest squared projection norm over low-rank
trial vectors give the same supremum.
-/

noncomputable section
namespace Noncomputability.Advances
open Nonadditivity Entropy Channels RegularizedHolevo Finset Noncomputability.Advances.Dilation
open scoped Matrix

/-- A bound on leading spectral mass is equivalent to the same bound on
the squared projection norm of every normalized trial vector within the
Schmidt rank budget. -/
theorem overlap_le_iff (T : Channel) (R : ℝ) (n : ℕ) (w : ℝ) (hw : 0 ≤ w) :
    overlap T R n ≤ w ↔ ∀ y : PairWords (Fin T.output) (Fin T.env) (n+1) → ℂ,
      ∑ i, Complex.normSq (y i) = 1 → (reshape y).rank ≤ rankBudget R n →
      ∑ i, Complex.normSq ((wordMatrix (fun _ => rangeProj T) *ᵥ y) i) ≤ w := by
  let _ : NeZero T.input := ⟨T.input_pos.ne'⟩
  rw [overlap, Dilation.maxMass_le_iff _ _ w hw]
  constructor
  · intro h y hy hr
    change energy (wordMatrix (fun _ => proj T.kraus) *ᵥ y) ≤ w
    rw [← energy_block, proj_block]
    exact h _ (by rw [energy_block]; exact hy) (by rw [rank_block]; exact hr)
  · intro h x hx hr
    obtain ⟨y,rfl⟩ := (asBlock (Fin T.output) (Fin T.env) n).surjective x
    rw [energy_block] at hx
    rw [rank_block] at hr
    rw [← proj_block, energy_block]
    exact h y hx hr

/-- A close low-rank approximation to a nonzero projected vector yields
a pure input whose block output has almost all its mass on a small subset.
The input is a vector on the entire block. -/
theorem projected_mass (T : Channel) (n : ℕ)
    (y z : PairWords (Fin T.output) (Fin T.env) (n+1) → ℂ) (a error : ℝ)
    (ha : a = ∑ i, Complex.normSq ((wordMatrix (fun _ => rangeProj T) *ᵥ y) i))
    (ha₀ : 0 < a)
    (he : ∑ i, Complex.normSq (z i - (wordMatrix (fun _ => rangeProj T) *ᵥ y) i) ≤ error) :
    ∃ (v : PositiveTensorIndex (Fin T.input) n → ℂ) (hv : ∑ i, Complex.normSq (v i) = 1)
      (s : Finset (PositiveTensorIndex (Fin T.output) n)),
      s.card ≤ (reshape z).rank ∧
      (1 - ∑ i ∈ s, ((positiveTensorPower T.kraus n).output (pureState v hv)).weights i) *
        a ≤ error := by
  let N := positiveTensorPower T.kraus n
  let f := asBlock (Fin T.output) (Fin T.env) n
  let u := (iso N)ᴴ *ᵥ f y
  let x := wordMatrix (fun _ => proj T.kraus) *ᵥ y
  have hx : iso N *ᵥ u = f x := by
    rw [show u = (iso N)ᴴ *ᵥ f y from rfl, Matrix.mulVec_mulVec]
    exact (proj_block T.kraus y).symm
  have hu : energy u = a := by
    rw [← energy_iso N, hx]
    exact (energy_block x).trans ha.symm
  obtain ⟨v,hv,s,hs,hm⟩ := mass_of_close N u (f z) (hu.symm ▸ ha₀)
  rw [hu, hx, show f z - f x = f (z - x) from rfl] at hm
  refine ⟨v,hv,s,hs.trans_eq (rank_block z),hm.trans ?_⟩
  exact (energy_block (z-x)).le.trans he

end Noncomputability.Advances
end
end

/- Advances.Decay.Base -/
section
/-! # The least exponential base of the overlap sequence -/
noncomputable section
namespace Noncomputability.Advances

def rootOverlap (T : Channel) (R : ℝ) (n : ℕ) : ℝ :=
  (overlap T R n) ^ ((↑(n+1:ℕ):ℝ)⁻¹)

def Lambda (T : Channel) (R : ℝ) : ℝ :=
  sSup (Set.range (rootOverlap T R))

def RationalDecay (T : Channel) (R : ℝ) : Prop :=
  ∃ b : ℚ, 0 < b ∧ b < 1 ∧ ∀ n : ℕ, overlap T R n ≤ (b : ℝ)^(n+1)

end Noncomputability.Advances
end
end


