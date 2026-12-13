-- Prove2me | Definitions.hex_3d.hex_92.Def_DVEntropy
-- name    : DVEntropy
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-13T02:39:48.248738+00:00
-- url     : https://prove2.me/theorems/3d9210aa-218c-5d9d-8384-f47e4d68fedc
-- title:
--   Rényi output tests and entropy endpoints
-- statement:
--   Spectral power sums multiply under tensor products and are unchanged by isometric padding. Jensen inequalities and rank bounds extend the output tests from the two endpoints to every Rényi order in the specified interval.
-- source:
--   Jinzhao Wang, Arbitrarily delayed violations of additivity of classical capacity, manuscript (12 December 2026), Theorem 1, p. 2. Lean support for the proof. Source modules include Delayed.Proof.PowerSums, Delayed.Proof.RankTensor, Delayed.Proof.RenyiReindex, Delayed.Proof.RenyiState.

import Definitions.hex_5d.hex_4c.Def_DVChannels
import Definitions.hex_56.hex_db.Def_DVCounting
import Definitions.hex_1e.hex_83.Def_DVQuantum
import Definitions.hex_95.hex_6e.Def_DVStrip
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.TensorProduct.Matrix
import Mathlib.RingTheory.Flat.Basic

section

/- Delayed.Proof.PowerSums -/
/-!
# Spectral power sums of finite quantum states

Transfer trace identities from QIT to the eigenvalues of the physical states
used in the channel model. Isometric embeddings include padding by zeros.
-/

set_option autoImplicit false
open Nonadditivity Nonadditivity.Entropy
open scoped ComplexOrder

namespace Delayed.Proof

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem state_power_sum_pos (ρ : DensityMatrix ι) (a : ℝ) :
    0 < ∑ i, ρ.weights i ^ a := by
  have hn : ρ.matrix ≠ 0 := by
    intro hz
    have ht := ρ.normalized
    rw [hz, Matrix.trace_zero] at ht
    exact zero_ne_one ht
  simpa only [QIT.psdTracePower_eq_sum_eigenvalues_rpow] using!
    QIT.psdTracePower_pos_of_ne_zero ρ.matrix ρ.positive (p := a) hn

theorem state_power_sum_tensor (ρ : DensityMatrix ι) (σ : DensityMatrix κ)
    {a : ℝ} (ha : 0 ≤ a) :
    (∑ z, (ρ.tensor σ).weights z ^ a) =
      (∑ i, ρ.weights i ^ a) * (∑ j, σ.weights j ^ a) := by
  exact (QIT.psdTracePower_eq_sum_eigenvalues_rpow _ (ρ.positive.kronecker σ.positive) a).symm.trans
    ((QIT.psdTracePower_kronecker ρ.positive σ.positive ha).trans
      (congrArg₂ (· * ·) (QIT.psdTracePower_eq_sum_eigenvalues_rpow _ ρ.positive a)
        (QIT.psdTracePower_eq_sum_eigenvalues_rpow _ σ.positive a)))

theorem state_power_sum_isometry (ρ : DensityMatrix ι) (σ : DensityMatrix κ)
    (V : Matrix κ ι ℂ) (hV : V.conjTranspose * V = 1)
    (hσ : σ.matrix = V * ρ.matrix * V.conjTranspose) {a : ℝ} (ha : 0 < a) :
    (∑ j, σ.weights j ^ a) = ∑ i, ρ.weights i ^ a := by
  obtain ⟨A, hA, ht⟩ := σ
  change A = _ at hσ
  subst A
  simpa only [QIT.psdTracePower_eq_sum_eigenvalues_rpow] using!
    QIT.psdTracePower_isometry_conj V ρ.positive hV ha

theorem log_power_sum_tensor (ρ : DensityMatrix ι) (σ : DensityMatrix κ)
    {a : ℝ} (ha : 0 ≤ a) :
    Scalar.log2 (∑ z, (ρ.tensor σ).weights z ^ a) =
      Scalar.log2 (∑ i, ρ.weights i ^ a) + Scalar.log2 (∑ j, σ.weights j ^ a) := by
  rw [state_power_sum_tensor ρ σ ha]
  unfold Scalar.log2
  rw [Real.log_mul (state_power_sum_pos ρ a).ne' (state_power_sum_pos σ a).ne', add_div]

end Delayed.Proof

end

section

/- Delayed.Proof.RankTensor -/
/-!
# Order-zero entropy on tensor products

In tensor product bases, a Kronecker product acts by the tensor product
of the two linear maps. Its image is the tensor product of their images.
-/

namespace Delayed.Proof

open Nonadditivity Nonadditivity.Entropy
open scoped Kronecker

/-- The image of a tensor product of linear maps over a field has the product dimension. -/
theorem finrank_range_tensor_map {K M N P Q : Type*} [Field K]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup P] [AddCommGroup Q]
    [Module K M] [Module K N] [Module K P] [Module K Q]
    (f : M →ₗ[K] P) (g : N →ₗ[K] Q) :
    Module.finrank K (TensorProduct.map f g).range =
      Module.finrank K f.range * Module.finrank K g.range := by
  rw [TensorProduct.range_map, ← TensorProduct.range_mapIncl,
    LinearMap.finrank_range_of_inj
      (Module.Flat.tensorProduct_mapIncl_injective_of_right f.range g.range),
    Module.finrank_tensorProduct]

/-- Rank is multiplicative for rectangular Kronecker products over a field. -/
theorem rank_kronecker {K m n p q : Type*} [Field K]
    [Fintype m] [Fintype n] [Fintype p] [Fintype q]
    (A : Matrix m n K) (B : Matrix p q K) :
    (A ⊗ₖ B).rank = A.rank * B.rank := by
  classical
  let bm := Pi.basisFun K m
  let bn := Pi.basisFun K n
  let bp := Pi.basisFun K p
  let bq := Pi.basisFun K q
  rw [Matrix.rank_eq_finrank_range_toLin _ (bm.tensorProduct bp) (bn.tensorProduct bq),
    Matrix.toLin_kronecker, finrank_range_tensor_map,
    A.rank_eq_finrank_range_toLin bm bn, B.rank_eq_finrank_range_toLin bp bq]

/-- Trace one excludes rank zero, even without an explicit nonempty index hypothesis. -/
theorem density_rank_pos {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : DensityMatrix ι) :
    0 < ρ.matrix.rank := by
  let b := Pi.basisFun ℂ ι
  apply Nat.pos_of_ne_zero
  intro h
  rw [Matrix.rank_eq_finrank_range_toLin _ b b, Submodule.finrank_eq_zero,
    LinearMap.range_eq_bot] at h
  have hz : ρ.matrix = 0 := (Matrix.toLin b b).injective (h.trans (map_zero _).symm)
  have ht := ρ.normalized
  rw [hz, Matrix.trace_zero] at ht
  exact zero_ne_one ht

/-- Order-zero Rényi entropy in bits is additive on actual tensor product states. -/
theorem log2_rank_tensor {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (ρ : DensityMatrix ι) (σ : DensityMatrix κ) :
    Scalar.log2 ((ρ.tensor σ).matrix.rank : ℝ) =
      Scalar.log2 (ρ.matrix.rank : ℝ) + Scalar.log2 (σ.matrix.rank : ℝ) := by
  have hρ : (0 : ℝ) < ρ.matrix.rank := Nat.cast_pos.mpr (density_rank_pos ρ)
  have hσ : (0 : ℝ) < σ.matrix.rank := Nat.cast_pos.mpr (density_rank_pos σ)
  rw [DensityMatrix.tensor_matrix, rank_kronecker, Nat.cast_mul]
  unfold Scalar.log2
  rw [Real.log_mul hρ.ne' hσ.ne', add_div]

end Delayed.Proof

end

section

/- Delayed.Proof.RenyiReindex -/
/-!
# Rényi entropy under a relabeling of basis indices

The characteristic polynomial retains eigenvalue multiplicities, so the
power sum is unchanged even when the two index types order the roots differently.
-/

set_option autoImplicit false
open Nonadditivity.Entropy
open scoped NNReal ComplexOrder

namespace Delayed.Proof

/-- Reindexing preserves every Rényi order, including rank and von Neumann entropy. -/
theorem renyiBits_reindex {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (α : ℝ≥0) (ρ : DensityMatrix ι) (e : ι ≃ κ) :
    renyiBits α (ρ.reindex e) = renyiBits α ρ := by
  have hr : (ρ.reindex e).matrix.rank = ρ.matrix.rank :=
    Matrix.rank_reindex e e ρ.matrix
  have hp : (∑ i, (ρ.reindex e).weights i ^ (α : ℝ)) = ∑ i, ρ.weights i ^ (α : ℝ) := by
    have hc : (ρ.reindex e).matrix.charpoly = ρ.matrix.charpoly :=
      Matrix.charpoly_reindex e ρ.matrix
    have he := (ρ.reindex e).positive.isHermitian.roots_charpoly_eq_eigenvalues
    rw [hc, ρ.positive.isHermitian.roots_charpoly_eq_eigenvalues] at he
    have hs := congrArg (fun s : Multiset ℂ => (s.map fun z => z.re ^ (α : ℝ)).sum) he
    simp only [Multiset.map_map, Function.comp_def] at hs
    exact hs.symm
  unfold renyiBits
  rw [hr, ρ.reindex_entropy, hp]

end Delayed.Proof

end

section

/- Delayed.Proof.RenyiState -/
/-!
# Rényi entropy on the entire order interval

These identities apply also to singular states and to products with unequal
factor dimensions. In particular the order-zero bound can be applied to a
single low-rank witness for all positive orders at once.
-/

set_option autoImplicit false
open Nonadditivity Nonadditivity.Entropy
open scoped NNReal ComplexOrder

namespace Delayed.Proof

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

@[simp] theorem renyiBits_zero (ρ : DensityMatrix ι) :
    renyiBits 0 ρ = Scalar.log2 (ρ.matrix.rank : ℝ) := if_pos rfl

@[simp] theorem renyiBits_one (ρ : DensityMatrix ι) :
    renyiBits 1 ρ = ρ.vonNeumann / Real.log 2 := by
  simp only [renyiBits, one_ne_zero, if_false, if_true]

theorem renyiBits_tensor (α : ℝ≥0) (ρ : DensityMatrix ι) (σ : DensityMatrix κ) :
    renyiBits α (ρ.tensor σ) = renyiBits α ρ + renyiBits α σ := by
  by_cases h₀ : α = 0
  · subst α
    simpa only [renyiBits_zero] using log2_rank_tensor ρ σ
  by_cases h₁ : α = 1
  · subst α
    rw [renyiBits_one, renyiBits_one, renyiBits_one, DensityMatrix.tensor_entropy, add_div]
  simp only [renyiBits, if_neg h₀, if_neg h₁, log_power_sum_tensor ρ σ α.coe_nonneg, add_div]

theorem renyiBits_le_zero_order (α : ℝ≥0) (ρ : DensityMatrix ι) :
    renyiBits α ρ ≤ renyiBits 0 ρ := by
  by_cases h₀ : α = 0
  · exact h₀ ▸ le_rfl
  rw [renyiBits_zero, ρ.positive.isHermitian.rank_eq_card_non_zero_eigs]
  by_cases h₁ : α = 1
  · rw [h₁, renyiBits_one]
    exact div_le_div_of_nonneg_right
      (neg_sum_mul_log_le_log_support_card ρ.weights ρ.weights_nonneg ρ.weights_sum)
      Scalar.log_two_pos.le
  have ha : 0 < (α : ℝ) := lt_of_le_of_ne α.coe_nonneg (Ne.symm (by exact_mod_cast h₀))
  have hb : (α : ℝ) ≠ 1 := by exact_mod_cast h₁
  simp only [renyiBits, if_neg h₀, if_neg h₁, Scalar.log2]
  rw [div_right_comm]
  exact div_le_div_of_nonneg_right
    (log_sum_rpow_div_le_log_support_card ρ.weights ρ.weights_nonneg ρ.weights_sum ha hb)
    Scalar.log_two_pos.le

end Delayed.Proof

end

section

/- Delayed.Proof.PowerOutput -/
/-!
# Concatenating outputs of tensor powers

Each input may be entangled within its own block. Their tensor product is
reindexed to the left-associated tensor chain of the channel model.
-/

set_option autoImplicit false
open Nonadditivity.Entropy Nonadditivity.Channels Nonadditivity.RegularizedHolevo
open scoped NNReal

namespace Delayed.Proof

variable {ι ο κ : Type} [Fintype ι] [DecidableEq ι] [Fintype ο] [DecidableEq ο] [Fintype κ]

/-- One concatenated input gives the sum of the two output entropies
simultaneously for every order. -/
theorem power_output_concat (T : KrausChannel ι ο κ) (i j : ℕ)
    (ρ : DensityMatrix (PositiveTensorIndex ι i))
    (σ : DensityMatrix (PositiveTensorIndex ι j)) :
    ∃ τ, ∀ α : ℝ≥0, renyiBits α ((positiveTensorPower T (i + j + 1)).output τ) =
      renyiBits α ((positiveTensorPower T i).output ρ) +
      renyiBits α ((positiveTensorPower T j).output σ) := by
  let ei := positiveTensorSplit ι i j
  let eo := positiveTensorSplit ο i j
  let τ := (ρ.tensor σ).reindex ei.symm
  have hi : Matrix.reindex ei ei τ.matrix = (ρ.tensor σ).matrix := by
    ext a b
    simp [τ, DensityMatrix.reindex, Matrix.reindex_apply]
  have he : ((positiveTensorPower T (i + j + 1)).output τ).reindex eo =
      ((positiveTensorPower T i).output ρ).tensor ((positiveTensorPower T j).output σ) := by
    rw [← KrausChannel.tensor_output, ← positiveTensorPower_split]
    apply DensityMatrix.ext
    change Matrix.reindex eo eo ((positiveTensorPower T (i + j + 1)).map τ.matrix) = _
    rw [KrausChannel.output_matrix, KrausChannel.reindexKraus_map,
      ← KrausChannel.reindex_map _ ei eo, hi]
  refine ⟨τ, fun α => ?_⟩
  rw [← renyiBits_reindex α _ eo, he, renyiBits_tensor]

/-- Addition of achievable values uses no existence assumption about minimizers. -/
theorem power_achievable_add (T : KrausChannel ι ο κ) (α : ℝ≥0) (i j : ℕ)
    (x : ℝ) (hx : x ∈ renyiBits α '' (positiveTensorPower T i).outputs)
    (y : ℝ) (hy : y ∈ renyiBits α '' (positiveTensorPower T j).outputs) :
    x + y ∈ renyiBits α '' (positiveTensorPower T (i + j + 1)).outputs := by
  rcases hx with ⟨_, ⟨ρ, rfl⟩, rfl⟩
  rcases hy with ⟨_, ⟨σ, rfl⟩, rfl⟩
  obtain ⟨τ, hτ⟩ := power_output_concat T i j ρ σ
  exact ⟨_, ⟨τ, rfl⟩, hτ α⟩

end Delayed.Proof

end

section

/- Delayed.Proof.EntropyWindow -/
/-!
# From two output bounds to all short and long blocks

The statements concern actual tensor-power channels. The short bound ranges
over every input, and a single long-block rank witness suffices.
-/

set_option autoImplicit false
open Nonadditivity.Entropy Nonadditivity.Channels Nonadditivity.RegularizedHolevo
open scoped NNReal

namespace Delayed.Proof

variable {ι ο κ : Type} [Fintype ι] [DecidableEq ι] [Fintype ο] [DecidableEq ο] [Fintype κ]

theorem entropy_window_at_order (T : KrausChannel ι ο κ) (α : ℝ≥0)
    {N n : ℕ} {t g : ℝ} (hN : 0 < N) (hn : 0 < n) (hg : 0 < g)
    (ht : ∃ ρ, renyiBits α (T.output ρ) = t)
    (hs : ∀ ρ, (N : ℝ) * t ≤ renyiBits α ((positiveTensorPower T (N - 1)).output ρ))
    (hl : ∃ ρ, renyiBits 0 ((positiveTensorPower T (n - 1)).output ρ) ≤
      (n : ℝ) * t - 2 * g * n) :
    (∀ j : ℕ, j + 1 ≤ N →
      IsLeast (renyiBits α '' (positiveTensorPower T j).outputs) (((j + 1 : ℕ) : ℝ) * t)) ∧
    (∀ j : ℕ, n ≤ j + 1 → ∃ ρ, renyiBits α ((positiveTensorPower T j).output ρ) <
      ((j + 1 : ℕ) : ℝ) * (t - g)) := by
  let A := fun j => renyiBits α '' (positiveTensorPower T j).outputs
  obtain ⟨ρ, hρ⟩ := ht
  obtain ⟨σ, hσ⟩ := hl
  have ht' : t ∈ A 0 := ⟨_, ⟨ρ, rfl⟩, hρ⟩
  have hs' : ∀ x ∈ A (N - 1), (N : ℝ) * t ≤ x := by
    rintro _ ⟨_, ⟨τ, rfl⟩, rfl⟩
    exact hs τ
  have hl' : ∃ x ∈ A (n - 1), x ≤ (n : ℝ) * t - 2 * g * n :=
    ⟨_, ⟨_, ⟨σ, rfl⟩, rfl⟩, (renyiBits_le_zero_order α _).trans hσ⟩
  obtain ⟨short, long⟩ := achievable_two_lengths A hN hn hg
    (power_achievable_add T α) ht' hs' hl'
  refine ⟨short, ?_⟩
  intro j hj
  obtain ⟨_, ⟨_, ⟨τ, rfl⟩, rfl⟩, hτ⟩ := long j hj
  exact ⟨τ, hτ⟩

end Delayed.Proof

end

section

/- Delayed.Proof.OrderComparison -/
/-!
# Comparing Rényi orders with an order above one

For orders on opposite sides of one, compare both with Shannon entropy.
For two orders above one, apply a concave power to the larger moment.
Both arguments use the eigenvalues themselves as the Jensen weights.
-/

set_option autoImplicit false
open Nonadditivity Nonadditivity.Entropy
open scoped NNReal

namespace Delayed.Proof

section Scalar

variable {ι : Type*} [Fintype ι] (p : ι → ℝ)

private theorem mul_rpow_pred {x a : ℝ} (hx : 0 ≤ x) (ha : 0 < a) :
    x * x ^ (a - 1) = x ^ a := by
  rcases hx.eq_or_lt with h | h
  · rw [← h, zero_mul, Real.zero_rpow ha.ne']
  · rw [Real.rpow_sub_one h.ne', mul_div_cancel₀ _ h.ne']

/-- The tangent to the log power sum at order one is a lower bound. -/
private theorem log_sum_rpow_lower (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    {a : ℝ} (ha : 0 < a) :
    -(∑ i, p i * Real.log (p i)) * (1 - a) ≤ Real.log (∑ i, p i ^ a) := by
  have he (i : ι) : p i * Real.exp (Real.log (p i) * (a - 1)) = p i ^ a := by
    rcases (hp i).eq_or_lt with h | h
    · rw [← h, zero_mul, Real.zero_rpow ha.ne']
    · rw [← Real.rpow_def_of_pos h, mul_rpow_pred h.le ha]
  have hj := convexOn_exp.map_sum_le (w := p) (p := fun i => Real.log (p i) * (a - 1))
    (fun i _ => hp i) hs (fun _ _ => Set.mem_univ _)
  rw [neg_mul_comm, neg_sub, Real.le_log_iff_exp_le (sum_rpow_pos p hp hs a)]
  simpa only [smul_eq_mul, he, ← mul_assoc, ← Finset.sum_mul] using hj

private theorem log_sum_rpow_div_antitone_above_one
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    Real.log (∑ i, p i ^ b) / (1 - b) ≤ Real.log (∑ i, p i ^ a) / (1 - a) := by
  have hb := ha.trans_le hab
  let c := (1 - a) / (1 - b)
  have hc₀ : 0 ≤ c := div_nonneg_of_nonpos (sub_nonpos.mpr ha.le) (sub_nonpos.mpr hb.le)
  have hc₁ : c ≤ 1 := (div_le_iff_of_neg (sub_neg.mpr hb)).mpr
    (by rw [one_mul]; exact sub_le_sub_left hab 1)
  have hc : (b - 1) * c = a - 1 := by
    unfold c
    rw [← neg_sub 1 b, neg_mul, mul_div_cancel₀ _ (sub_neg.mpr hb).ne, neg_sub]
  have hpow (i : ι) : (p i ^ (b - 1)) ^ c = p i ^ (a - 1) := by
    rw [← Real.rpow_mul (hp i), hc]
  have hm {x : ℝ} (hx : 1 < x) (i : ι) : p i * p i ^ (x - 1) = p i ^ x :=
    mul_rpow_pred (hp i) (zero_lt_one.trans hx)
  have hj := (Real.concaveOn_rpow hc₀ hc₁).le_map_sum (w := p) (p := fun i => p i ^ (b - 1))
    (fun i _ => hp i) hs (fun i _ => Real.rpow_nonneg (hp i) _)
  simp only [smul_eq_mul, hpow, hm ha, hm hb] at hj
  have hl := Real.log_le_log (sum_rpow_pos p hp hs a) hj
  rw [Real.log_rpow (sum_rpow_pos p hp hs b)] at hl
  rw [le_div_iff_of_neg (sub_neg.mpr ha), div_mul_eq_mul_div, mul_comm (Real.log _),
    ← div_mul_eq_mul_div]
  exact hl

end Scalar

variable {ι : Type} [Fintype ι] [DecidableEq ι]

private theorem renyiBits_of_pos_ne_one (ρ : DensityMatrix ι) {a : ℝ≥0}
    (ha : 0 < a) (ha₁ : a ≠ 1) :
    renyiBits a ρ = Real.log (∑ i, ρ.weights i ^ (a : ℝ)) / (1 - (a : ℝ)) / Real.log 2 := by
  simp only [renyiBits, if_neg ha.ne', if_neg ha₁, Scalar.log2]
  rw [div_right_comm]

/-- A lower bound at an order above one applies at every smaller nonnegative order. -/
theorem renyiBits_ge_of_le (ρ : DensityMatrix ι) {a b : ℝ≥0} (hb : 1 < b) (hab : a ≤ b) :
    renyiBits b ρ ≤ renyiBits a ρ := by
  rcases eq_or_lt_of_le (zero_le : 0 ≤ a) with ha | ha
  · rw [← ha]
    exact renyiBits_le_zero_order b ρ
  have hb' := NNReal.one_lt_coe.mpr hb
  have h₁ : renyiBits b ρ ≤ renyiBits 1 ρ := by
    rw [renyiBits_of_pos_ne_one ρ (zero_lt_one.trans hb) hb.ne', renyiBits_one]
    apply div_le_div_of_nonneg_right _ Scalar.log_two_pos.le
    rw [div_le_iff_of_neg (sub_neg.mpr hb')]
    exact log_sum_rpow_lower ρ.weights ρ.weights_nonneg ρ.weights_sum (zero_lt_one.trans hb')
  rcases lt_trichotomy a 1 with h | h | h
  · apply h₁.trans
    rw [renyiBits_one, renyiBits_of_pos_ne_one ρ ha h.ne]
    apply div_le_div_of_nonneg_right _ Scalar.log_two_pos.le
    rw [le_div_iff₀ (sub_pos.mpr (NNReal.coe_lt_one.mpr h))]
    exact log_sum_rpow_lower ρ.weights ρ.weights_nonneg ρ.weights_sum (NNReal.coe_pos.mpr ha)
  · rw [h]
    exact h₁
  · rw [renyiBits_of_pos_ne_one ρ (zero_lt_one.trans hb) hb.ne', renyiBits_of_pos_ne_one ρ ha h.ne']
    exact div_le_div_of_nonneg_right
      (log_sum_rpow_div_antitone_above_one ρ.weights ρ.weights_nonneg ρ.weights_sum
        (NNReal.one_lt_coe.mpr h) (NNReal.coe_le_coe.mpr hab)) Scalar.log_two_pos.le

end Delayed.Proof

end

section

/- Delayed.Proof.Endpoints -/
/-!
# Two endpoint inequalities for an actual channel

A low-rank single-use output is enough. The high-order inequality forces
this output to have exactly the reference entropy at all smaller orders.
No flatness hypothesis on its spectrum is needed.
-/

set_option autoImplicit false
open Nonadditivity.Entropy Nonadditivity.Channels Nonadditivity.RegularizedHolevo
open scoped NNReal

namespace Delayed.Proof

variable {ι ο κ : Type} [Fintype ι] [DecidableEq ι] [Fintype ο] [DecidableEq ο] [Fintype κ]

theorem power_repeat_entropy (T : KrausChannel ι ο κ) (ρ : DensityMatrix ι) (j : ℕ) :
    ∃ τ, ∀ α : ℝ≥0, renyiBits α ((positiveTensorPower T j).output τ) =
      ((j + 1 : ℕ) : ℝ) * renyiBits α (T.output ρ) := by
  induction j with
  | zero =>
    refine ⟨ρ, fun α => ?_⟩
    rw [Nat.zero_add, Nat.cast_one, one_mul]
    rfl
  | succ j ih =>
    obtain ⟨σ, hσ⟩ := ih
    obtain ⟨τ, hτ⟩ := power_output_concat T j 0 σ ρ
    refine ⟨τ, fun α => ?_⟩
    rw [hτ, hσ, Nat.cast_succ (j + 1), add_mul, one_mul]
    rfl

theorem entropy_endpoints (T : KrausChannel ι ο κ) {N n : ℕ} {t g : ℝ} {b : ℝ≥0}
    (hN : 0 < N) (hn : 0 < n) (hg : 0 < g) (hb : 1 < b)
    (ht : ∃ ρ, renyiBits 0 (T.output ρ) ≤ t)
    (hs : ∀ ρ, (N : ℝ) * t ≤ renyiBits b ((positiveTensorPower T (N - 1)).output ρ))
    (hl : ∃ ρ, renyiBits 0 ((positiveTensorPower T (n - 1)).output ρ) ≤
      (n : ℝ) * t - 2 * g * n) :
    ∀ α : ℝ≥0, α ≤ b →
      (∀ j : ℕ, j + 1 ≤ N →
        IsLeast (renyiBits α '' (positiveTensorPower T j).outputs) (((j + 1 : ℕ) : ℝ) * t)) ∧
      (∀ j : ℕ, n ≤ j + 1 → ∃ ρ, renyiBits α ((positiveTensorPower T j).output ρ) <
        ((j + 1 : ℕ) : ℝ) * (t - g)) := by
  obtain ⟨ρ, hρ⟩ := ht
  obtain ⟨τ, hτ⟩ := power_repeat_entropy T ρ (N - 1)
  have h := hs τ
  rw [hτ, Nat.sub_add_cancel hN] at h
  have lower : t ≤ renyiBits b (T.output ρ) :=
    le_of_mul_le_mul_left h (Nat.cast_pos.mpr hN)
  intro α hα
  refine entropy_window_at_order T α hN hn hg ⟨ρ, ?_⟩ (fun σ => ?_) hl
  · exact le_antisymm ((renyiBits_le_zero_order α _).trans hρ)
      (lower.trans (renyiBits_ge_of_le _ hb hα))
  · exact (hs σ).trans (renyiBits_ge_of_le _ hb hα)

end Delayed.Proof

end

section

/- Delayed.Proof.AtOne -/
/-!
# The closed endpoint at order one

At order one the same Jensen argument as in OrderComparison controls
every order below one. This lets us test the entire capacity construction
independently of the interpolation above one.
-/

set_option autoImplicit false
open Nonadditivity Nonadditivity.Entropy Nonadditivity.Channels Nonadditivity.RegularizedHolevo
open scoped NNReal

namespace Delayed.Proof

theorem renyiBits_ge_one_order {d : Type} [Fintype d] [DecidableEq d]
    (ρ : DensityMatrix d) {a : ℝ≥0} (ha : a ≤ 1) : renyiBits 1 ρ ≤ renyiBits a ρ := by
  rcases eq_or_lt_of_le (zero_le : 0 ≤ a) with hz | hz
  · rw [← hz]
    exact renyiBits_le_zero_order 1 ρ
  rcases ha.eq_or_lt with h | h
  · rw [h]
  let p := ρ.weights
  have hp := ρ.weights_nonneg
  have hs := ρ.weights_sum
  have he (i : d) : p i * Real.exp (Real.log (p i) * ((a:ℝ) - 1)) = p i ^ (a:ℝ) := by
    rcases (hp i).eq_or_lt with hx | hx
    · change 0 = p i at hx
      rw [← hx, zero_mul, Real.zero_rpow (NNReal.coe_pos.mpr hz).ne']
    · rw [← Real.rpow_def_of_pos (show 0 < p i from hx), Real.rpow_sub_one hx.ne',
        mul_div_cancel₀ _ hx.ne']
  have hj := convexOn_exp.map_sum_le (w := p) (p := fun i => Real.log (p i) * ((a:ℝ)-1))
    (fun i _ => hp i) hs (fun _ _ => Set.mem_univ _)
  rw [renyiBits_one]
  simp only [renyiBits, if_neg hz.ne', if_neg h.ne, Scalar.log2]
  rw [div_right_comm (Real.log _) (Real.log 2)]
  apply div_le_div_of_nonneg_right _ Scalar.log_two_pos.le
  rw [le_div_iff₀ (sub_pos.mpr (NNReal.coe_lt_one.mpr h))]
  unfold DensityMatrix.vonNeumann shannon
  rw [neg_mul_comm, neg_sub, Real.le_log_iff_exp_le (sum_rpow_pos p hp hs _)]
  simpa only [smul_eq_mul, he, ← mul_assoc, ← Finset.sum_mul, p] using hj

theorem entropy_endpoints_one {ι ο κ : Type} [Fintype ι] [DecidableEq ι]
    [Fintype ο] [DecidableEq ο] [Fintype κ] (T : KrausChannel ι ο κ) {N n : ℕ} {t g : ℝ}
    (hN : 0 < N) (hn : 0 < n) (hg : 0 < g)
    (ht : ∃ ρ, renyiBits 0 (T.output ρ) ≤ t)
    (hs : ∀ ρ, (N : ℝ) * t ≤ renyiBits 1 ((positiveTensorPower T (N - 1)).output ρ))
    (hl : ∃ ρ, renyiBits 0 ((positiveTensorPower T (n - 1)).output ρ) ≤
      (n : ℝ) * t - 2 * g * n) :
    ∀ α : ℝ≥0, α ≤ 1 →
      (∀ j : ℕ, j + 1 ≤ N →
        IsLeast (renyiBits α '' (positiveTensorPower T j).outputs) (((j + 1 : ℕ) : ℝ) * t)) ∧
      (∀ j : ℕ, n ≤ j + 1 → ∃ ρ, renyiBits α ((positiveTensorPower T j).output ρ) <
        ((j + 1 : ℕ) : ℝ) * (t - g)) := by
  obtain ⟨ρ, hρ⟩ := ht
  obtain ⟨τ, hτ⟩ := power_repeat_entropy T ρ (N - 1)
  have h := hs τ
  rw [hτ, Nat.sub_add_cancel hN] at h
  have lower := le_of_mul_le_mul_left h (Nat.cast_pos.mpr hN)
  intro α hα
  refine entropy_window_at_order T α hN hn hg ⟨ρ, ?_⟩ (fun σ => ?_) hl
  · exact le_antisymm ((renyiBits_le_zero_order α _).trans hρ)
      (lower.trans (renyiBits_ge_one_order _ hα))
  · exact (hs σ).trans (renyiBits_ge_one_order _ hα)

end Delayed.Proof

end

section

/- Delayed.Proof.Dimension -/
/-!
# Upper and lower dimension bounds for Rényi entropy

The eigenvalue cap is used for the complementary output in the mixed-unitary
extension. The uniform state attains the dimension bound at every order.
-/

set_option autoImplicit false
open Nonadditivity Nonadditivity.Entropy
open scoped NNReal

namespace Delayed.Proof

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem renyiBits_le_dimension (α : ℝ≥0) (ρ : DensityMatrix ι) :
    renyiBits α ρ ≤ Scalar.log2 (Fintype.card ι) := by
  refine (renyiBits_le_zero_order α ρ).trans ?_
  rw [renyiBits_zero]
  exact div_le_div_of_nonneg_right (Real.log_le_log (Nat.cast_pos.mpr (density_rank_pos ρ))
    (Nat.cast_le.mpr ρ.matrix.rank_le_card_width)) Scalar.log_two_pos.le

theorem log_le_renyiBits_of_cap (α : ℝ≥0) (ρ : DensityMatrix ι)
    {d : ℝ} (hd : 0 < d) (hcap : ∀ i, ρ.weights i ≤ 1 / d) :
    Scalar.log2 d ≤ renyiBits α ρ := by
  -- Compare with an order strictly above both one and α.
  let b := α + 2
  have hb : 1 < b := by
    exact lt_of_lt_of_le (by norm_num : (1 : ℝ≥0) < 2) (le_add_self)
  have hb' : 1 < (b : ℝ) := NNReal.one_lt_coe.mpr hb
  refine le_trans ?_ (renyiBits_ge_of_le ρ hb (show α ≤ b from le_self_add))
  have hsum : (∑ i, ρ.weights i ^ (b : ℝ)) ≤ (1 / d) ^ ((b : ℝ) - 1) := by
    calc
      _ = ∑ i, ρ.weights i * ρ.weights i ^ ((b : ℝ) - 1) := by
        apply Finset.sum_congr rfl
        intro i _
        rcases (ρ.weights_nonneg i).eq_or_lt with h | h
        · rw [← h, Real.zero_rpow (zero_lt_one.trans hb').ne', zero_mul]
        · rw [Real.rpow_sub_one h.ne', mul_div_cancel₀ _ h.ne']
      _ ≤ ∑ i, ρ.weights i * (1 / d) ^ ((b : ℝ) - 1) := by
        exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (ρ.weights_nonneg i) (hcap i) (sub_nonneg.mpr hb'.le))
          (ρ.weights_nonneg i)
      _ = _ := by rw [← Finset.sum_mul, ρ.weights_sum, one_mul]
  have h := Real.log_le_log (state_power_sum_pos ρ _) hsum
  rw [Real.log_rpow (by positivity), one_div, Real.log_inv] at h
  simp only [renyiBits, if_neg (zero_lt_one.trans hb).ne', if_neg hb.ne', Scalar.log2]
  rw [div_right_comm (Real.log (∑ i, ρ.weights i ^ (b : ℝ))) (Real.log 2)]
  apply div_le_div_of_nonneg_right _ Scalar.log_two_pos.le
  rw [le_div_iff_of_neg (sub_neg.mpr hb')]
  linarith only [h]

theorem uniform_weights (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] (i : ι) :
    (maximallyMixed ι).weights i = 1 / (Fintype.card ι : ℝ) := by
  let p := (maximallyMixed ι).weights
  let u := 1 / (Fintype.card ι : ℝ)
  have hp : ∑ j, p j = 1 := (maximallyMixed ι).weights_sum
  have hq : ∑ j, (p j) ^ 2 = u := maximallyMixed_purity
  have hs : ∑ j, (p j - u) ^ 2 = 0 := by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, hp, hq]
    have hd : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    dsimp [u]
    field_simp
    ring
  have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (p j - u))).mp hs
    i (Finset.mem_univ _)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hi)

@[simp] theorem renyiBits_uniform (α : ℝ≥0) (ι : Type) [Fintype ι] [DecidableEq ι]
    [Nonempty ι] : renyiBits α (maximallyMixed ι) = Scalar.log2 (Fintype.card ι) :=
  le_antisymm (renyiBits_le_dimension _ _)
    (log_le_renyiBits_of_cap _ _ (Nat.cast_pos.mpr Fintype.card_pos) fun i =>
      (uniform_weights ι i).le)

/-- The reference output on t qubits, including t = 0. -/
theorem renyiBits_uniform_qubits (α : ℝ≥0) (t : ℕ) :
    renyiBits α (maximallyMixed (Fin (2 ^ t))) = (t : ℝ) := by
  rw [renyiBits_uniform, Fintype.card_fin, Scalar.log2, Nat.cast_pow, Nat.cast_ofNat,
    Real.log_pow, mul_div_cancel_right₀ _ Scalar.log_two_pos.ne']

end Delayed.Proof

end

section

/- Delayed.Proof.Embedding -/
/-!
# Padding and basis changes

Embed an arbitrary state into a larger data space by an isometry.
The rank proof uses compression back along the same isometry.
-/

set_option autoImplicit false
open Nonadditivity.Entropy
open scoped NNReal ComplexOrder

namespace Delayed.Proof

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem rank_of_embedding (ρ : DensityMatrix ι) (σ : DensityMatrix κ)
    (V : Matrix κ ι ℂ) (hV : V.conjTranspose * V = 1)
    (hσ : σ.matrix = V * ρ.matrix * V.conjTranspose) :
    σ.matrix.rank = ρ.matrix.rank := by
  have he : V.conjTranspose * σ.matrix * V = ρ.matrix := by
    rw [hσ, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hV, Matrix.one_mul,
      Matrix.mul_assoc, hV, Matrix.mul_one]
  apply le_antisymm
  · rw [hσ]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  · rw [← he]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

theorem renyiBits_embedding (α : ℝ≥0) (ρ : DensityMatrix ι) (σ : DensityMatrix κ)
    (V : Matrix κ ι ℂ) (hV : V.conjTranspose * V = 1)
    (hσ : σ.matrix = V * ρ.matrix * V.conjTranspose) :
    renyiBits α σ = renyiBits α ρ := by
  by_cases h₀ : α = 0
  · rw [h₀, renyiBits_zero, renyiBits_zero, rank_of_embedding ρ σ V hV hσ]
  by_cases h₁ : α = 1
  · rw [h₁, renyiBits_one, renyiBits_one]
    apply congrArg (· / Real.log 2)
    apply σ.entropy_eq_of_padded_charpoly ρ (Fintype.card ι) (Fintype.card κ)
    rw [hσ]
    exact QIT.Matrix.charpoly_isometry_conj V ρ.matrix hV
  have ha : 0 < (α : ℝ) := lt_of_le_of_ne α.coe_nonneg (Ne.symm (by exact_mod_cast h₀))
  simp only [renyiBits, if_neg h₀, if_neg h₁, state_power_sum_isometry ρ σ V hV hσ ha]

@[simp] theorem renyiBits_unitary (α : ℝ≥0) (ρ : DensityMatrix ι)
    (U : unitary (Matrix ι ι ℂ)) :
    renyiBits α (ρ.unitaryConjugate U) = renyiBits α ρ :=
  renyiBits_embedding α ρ _ (U : Matrix ι ι ℂ) (Unitary.coe_star_mul_self U) rfl

end Delayed.Proof

end

section

/- Delayed.Proof.KrausSupport -/
/-!
# Output rank from a finite family of Kraus vectors

For a pure input, the output is the Gram product of the matrix with
columns `T.kraus k *ᵥ v`. Counting representatives up to scalar multiples
therefore gives a rank bound even if some columns vanish or coincide.
-/

open Nonadditivity Nonadditivity.Channels Nonadditivity.Entropy
open scoped Matrix

namespace Delayed.Proof

variable {ι ο κ Z : Type} [Fintype ι] [DecidableEq ι] [Fintype ο] [DecidableEq ο]
  [Fintype κ] [Fintype Z]

/-- The output rank is at most the number of possible vector labels. -/
theorem rank_le_of_kraus_support (T : KrausChannel ι ο κ) (ρ : DensityMatrix ι)
    (v : ι → ℂ) (f : Z → ο → ℂ) (hρ : ρ.matrix = Matrix.vecMulVec v (star v))
    (h : ∀ k : κ, ∃ z : Z, ∃ c : ℂ, T.kraus k *ᵥ v = c • f z) :
    (T.output ρ).matrix.rank ≤ Fintype.card Z := by
  have hspan : Submodule.span ℂ (Set.range (T.pureCoefficients v).col) ≤
      Submodule.span ℂ (Set.range f) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    change T.kraus k *ᵥ v ∈ Submodule.span ℂ (Set.range f)
    obtain ⟨z, c, hc⟩ := h k
    rw [hc]
    exact Submodule.smul_mem _ c (Submodule.subset_span ⟨z, rfl⟩)
  rw [KrausChannel.output_matrix, hρ, T.map_rankOne_eq_gram]
  refine (Matrix.rank_mul_le_left _ _).trans ?_
  rw [Matrix.rank_eq_finrank_span_cols]
  exact (Submodule.finrank_mono hspan).trans (finrank_range_le_card f)

/-- The corresponding order-zero entropy bound is in bits. -/
theorem renyi_zero_le_of_kraus_support (T : KrausChannel ι ο κ) (ρ : DensityMatrix ι)
    (v : ι → ℂ) (f : Z → ο → ℂ) (hρ : ρ.matrix = Matrix.vecMulVec v (star v))
    (h : ∀ k : κ, ∃ z : Z, ∃ c : ℂ, T.kraus k *ᵥ v = c • f z) :
    renyiBits 0 (T.output ρ) ≤ Scalar.log2 (Fintype.card Z) := by
  rw [renyiBits_zero]
  exact div_le_div_of_nonneg_right (Real.log_le_log (Nat.cast_pos.mpr (density_rank_pos _))
    (Nat.cast_le.mpr (rank_le_of_kraus_support T ρ v f hρ h))) Scalar.log_two_pos.le

end Delayed.Proof

end

section

/- Delayed.Proof.Mixture -/
/-!
# Common entropy bounds under mixing

Following the eigenbasis argument in
`Nonadditivity.EntropyMixtures.densityMatrix_entropy_concave`, express the
eigenvalues of the mixture as averages of diagonal entries. Scalar Jensen
and the diagonal power bounds then compare spectral power sums.
-/

set_option autoImplicit false
open Nonadditivity Nonadditivity.Entropy
open scoped NNReal ComplexOrder

namespace Delayed.Proof

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]

private theorem mixture_diagonals (ρ : DensityMatrix ι) (σ : κ → DensityMatrix ι)
    (p : κ → ℝ) (hmix : ρ.matrix = ∑ j, (p j : ℂ) • (σ j).matrix) :
    ∃ τ : κ → DensityMatrix ι, (∀ j, (τ j).weights = (σ j).weights) ∧
      ∀ i, ρ.weights i = ∑ j, p j * ((τ j).matrix i i).re := by
  let U := star ρ.positive.isHermitian.eigenvectorUnitary
  let C := Unitary.conjStarAlgAut ℂ _ U
  have hd : C ρ.matrix = Matrix.diagonal (fun i => (ρ.weights i : ℂ)) :=
    ρ.positive.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  have h : Matrix.diagonal (fun i => (ρ.weights i : ℂ)) = ∑ j, (p j : ℂ) • C (σ j).matrix := by
    rw [← hd, hmix, map_sum]
    simp only [map_smul]
  refine ⟨fun j => (σ j).unitaryConjugate U, fun j => (σ j).unitaryConjugate_weights U, ?_⟩
  intro i
  have hi := congrArg (fun M : Matrix ι ι ℂ => (M i i).re) h
  simpa [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Complex.mul_re] using! hi

/-- Convexity of the spectral power sum for exponents at least one. -/
theorem state_power_sum_mixture_le (ρ : DensityMatrix ι) (σ : κ → DensityMatrix ι)
    (p : κ → ℝ) (hp : ∀ j, 0 ≤ p j) (hsum : ∑ j, p j = 1)
    (hmix : ρ.matrix = ∑ j, (p j : ℂ) • (σ j).matrix) {a : ℝ} (ha : 1 ≤ a) :
    ∑ i, ρ.weights i ^ a ≤ ∑ j, p j * ∑ i, (σ j).weights i ^ a := by
  obtain ⟨τ, hw, hd⟩ := mixture_diagonals ρ σ p hmix
  have hj (i : ι) : ρ.weights i ^ a ≤ ∑ j, p j * ((τ j).matrix i i).re ^ a := by
    rw [hd i]
    simpa only [smul_eq_mul] using (convexOn_rpow ha).map_sum_le
      (w := p) (p := fun j => ((τ j).matrix i i).re) (fun j _ => hp j) hsum
      (fun j _ => (Complex.nonneg_iff.mp (τ j).positive.diag_nonneg).1)
  have h := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hj i)
  rw [Finset.sum_comm] at h
  refine h.trans (Finset.sum_le_sum fun j _ => ?_)
  rw [← Finset.mul_sum, ← hw j]
  apply mul_le_mul_of_nonneg_left _ (hp j)
  simpa only [QIT.psdTracePower_eq_sum_eigenvalues_rpow] using!
    QIT.posSemidef_sum_diagonal_re_rpow_le_psdTracePower (τ j).positive ha

/-- Concavity of the spectral power sum for positive exponents at most one. -/
theorem le_state_power_sum_mixture (ρ : DensityMatrix ι) (σ : κ → DensityMatrix ι)
    (p : κ → ℝ) (hp : ∀ j, 0 ≤ p j) (hsum : ∑ j, p j = 1)
    (hmix : ρ.matrix = ∑ j, (p j : ℂ) • (σ j).matrix) {a : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1) :
    (∑ j, p j * ∑ i, (σ j).weights i ^ a) ≤ ∑ i, ρ.weights i ^ a := by
  obtain ⟨τ, hw, hd⟩ := mixture_diagonals ρ σ p hmix
  have hj (i : ι) : (∑ j, p j * ((τ j).matrix i i).re ^ a) ≤ ρ.weights i ^ a := by
    rw [hd i]
    simpa only [smul_eq_mul] using (Real.concaveOn_rpow ha.le ha₁).le_map_sum
      (w := p) (p := fun j => ((τ j).matrix i i).re) (fun j _ => hp j) hsum
      (fun j _ => (Complex.nonneg_iff.mp (τ j).positive.diag_nonneg).1)
  have h := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hj i)
  rw [Finset.sum_comm] at h
  refine le_trans (Finset.sum_le_sum fun j _ => ?_) h
  rw [← Finset.mul_sum, ← hw j]
  apply mul_le_mul_of_nonneg_left _ (hp j)
  simpa only [QIT.psdTracePower_eq_sum_eigenvalues_rpow] using!
    QIT.psdTracePower_le_posSemidef_sum_diagonal_re_rpow (τ j).positive ha.le ha₁

/-- A lower bound shared by the components holds for their mixture at every positive order. -/
theorem le_renyiBits_mixture (ρ : DensityMatrix ι) (σ : κ → DensityMatrix ι)
    (p : κ → ℝ) (hp : ∀ j, 0 ≤ p j) (hsum : ∑ j, p j = 1)
    (hmix : ρ.matrix = ∑ j, (p j : ℂ) • (σ j).matrix) {α : ℝ≥0} {t : ℝ}
    (ha : 0 < α) (ht : ∀ j, t ≤ renyiBits α (σ j)) : t ≤ renyiBits α ρ := by
  have havg (x : ℝ) : ∑ j, p j * x = x := by rw [← Finset.sum_mul, hsum, one_mul]
  rcases lt_trichotomy α 1 with h | h | h
  · have he (ω : DensityMatrix ι) : t ≤ renyiBits α ω ↔
        Real.exp (t * (1 - (α : ℝ)) * Real.log 2) ≤ ∑ i, ω.weights i ^ (α : ℝ) := by
      rw [renyiBits, if_neg ha.ne', if_neg h.ne, Scalar.log2,
        le_div_iff₀ (sub_pos.mpr (NNReal.coe_lt_one.mpr h)), le_div_iff₀ Scalar.log_two_pos,
        Real.le_log_iff_exp_le (state_power_sum_pos ω _)]
    apply (he ρ).mpr
    refine le_trans ?_ (le_state_power_sum_mixture ρ σ p hp hsum hmix
      (NNReal.coe_pos.mpr ha) (NNReal.coe_lt_one.mpr h).le)
    exact (havg _).symm.le.trans (Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left ((he _).mp (ht j)) (hp j))
  · subst α
    simp only [renyiBits_one, le_div_iff₀ Scalar.log_two_pos] at ht ⊢
    refine le_trans ?_ (EntropyMixtures.densityMatrix_entropy_concave ρ σ p hp hsum hmix)
    exact (havg _).symm.le.trans (Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (ht j) (hp j))
  · have he (ω : DensityMatrix ι) : t ≤ renyiBits α ω ↔
        (∑ i, ω.weights i ^ (α : ℝ)) ≤ Real.exp (t * (1 - (α : ℝ)) * Real.log 2) := by
      rw [renyiBits, if_neg ha.ne', if_neg h.ne', Scalar.log2,
        le_div_iff_of_neg (sub_neg.mpr (NNReal.one_lt_coe.mpr h)), div_le_iff₀ Scalar.log_two_pos,
        Real.log_le_iff_le_exp (state_power_sum_pos ω _)]
    apply (he ρ).mpr
    refine (state_power_sum_mixture_le ρ σ p hp hsum hmix (NNReal.one_lt_coe.mpr h).le).trans ?_
    exact (Finset.sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left ((he _).mp (ht j)) (hp j)).trans (havg _).le

end Delayed.Proof

end

section

/- Delayed.Proof.OrderZero -/
/-!
# The right limit at Rényi order zero

For positive orders the zero eigenvalues contribute nothing. On the remaining
finite support each summand tends to one, so the power sum tends to the rank.
-/

open Filter Nonadditivity Nonadditivity.Entropy
open scoped NNReal Topology ComplexOrder

namespace Delayed.Proof

private theorem tendsto_coe_zero_right :
    Tendsto (fun a : ℝ≥0 => (a : ℝ)) (𝓝[>] 0) (𝓝 0) :=
  (NNReal.continuous_coe.tendsto 0).mono_left nhdsWithin_le_nhds

private theorem tendsto_power_sum_zero {ι : Type} [Fintype ι] (p : ι → ℝ) :
    Tendsto (fun a : ℝ≥0 => ∑ i, p i ^ (a : ℝ)) (𝓝[>] 0)
      (𝓝 (Fintype.card {i // p i ≠ 0} : ℝ)) := by
  rw [Fintype.card_subtype]
  have hlim : Tendsto (fun a : ℝ≥0 => ∑ i with p i ≠ 0, p i ^ (a : ℝ))
      (𝓝[>] 0) (𝓝 (∑ i with p i ≠ 0, p i ^ (0 : ℝ))) := by
    refine tendsto_finsetSum _ fun i hi => ?_
    have hi' : p i ≠ 0 := (Finset.mem_filter.mp hi).2
    exact (Real.continuousAt_const_rpow hi').tendsto.comp tendsto_coe_zero_right
  simp only [Real.rpow_zero, Finset.sum_const, nsmul_eq_mul, mul_one] at hlim
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with a ha
  have ha' : (a : ℝ) ≠ 0 := (NNReal.coe_pos.mpr ha).ne'
  exact Finset.sum_filter_of_ne fun i _ h hi => h (by rw [hi, Real.zero_rpow ha'])

/-- The right limit of Rényi entropy is log rank, including for singular states. -/
theorem tendsto_renyiBits_zero {ι : Type} [Fintype ι] [DecidableEq ι] (ρ : DensityMatrix ι) :
    Tendsto (fun a : ℝ≥0 => renyiBits a ρ) (𝓝[>] 0) (𝓝 (renyiBits 0 ρ)) := by
  have hs : Tendsto (fun a : ℝ≥0 => ∑ i, ρ.weights i ^ (a : ℝ)) (𝓝[>] 0)
      (𝓝 (ρ.matrix.rank : ℝ)) := by
    rw [ρ.positive.isHermitian.rank_eq_card_non_zero_eigs]
    exact tendsto_power_sum_zero ρ.weights
  have hr : (0 : ℝ) < ρ.matrix.rank := Nat.cast_pos.mpr (density_rank_pos ρ)
  have hlog := (hs.log hr.ne').div_const (Real.log 2)
  have hden : Tendsto (fun a : ℝ≥0 => 1 - (a : ℝ)) (𝓝[>] 0) (𝓝 (1 : ℝ)) := by
    simpa only [sub_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_coe_zero_right
  have hlim := hlog.div hden one_ne_zero
  rw [div_one] at hlim
  rw [renyiBits_zero]
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0 : ℝ≥0) < 1 from zero_lt_one))] with a ha hb
  have ha' : 0 < a := ha
  have hb' : a < 1 := hb
  simp only [Pi.div_apply, renyiBits, if_neg ha'.ne', if_neg hb'.ne, Scalar.log2]

end Delayed.Proof

end

section

/- Delayed.Proof.MixtureAll -/
/-!
# The entropy bound for a mixture, including rank

Pass to order zero separately for this finite family of states. No
continuity in the state at order zero is needed.
-/

set_option autoImplicit false
open Filter Topology Nonadditivity.Entropy
open scoped NNReal

namespace Delayed.Proof

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]

theorem mixture_lower_bound (ρ : DensityMatrix ι) (σ : κ → DensityMatrix ι)
    (p : κ → ℝ) (hp : ∀ j, 0 ≤ p j) (hsum : ∑ j, p j = 1)
    (hmix : ρ.matrix = ∑ j, (p j : ℂ) • (σ j).matrix) {α : ℝ≥0} {t : ℝ}
    (ht : ∀ j, t ≤ renyiBits α (σ j)) : t ≤ renyiBits α ρ := by
  rcases eq_or_lt_of_le (show 0 ≤ α from bot_le) with ha | ha
  · subst α
    by_contra! h
    obtain ⟨s, hρ, hs⟩ := exists_between h
    have he : ∀ᶠ a in 𝓝[>] (0 : ℝ≥0), ∀ j, s < renyiBits a (σ j) :=
      eventually_all.mpr fun j =>
        (tendsto_renyiBits_zero (σ j)).eventually (eventually_gt_nhds (hs.trans_le (ht j)))
    have hpos : ∀ᶠ a in 𝓝[>] (0 : ℝ≥0), 0 < a := self_mem_nhdsWithin
    obtain ⟨a, ha, hall⟩ := (hpos.and he).exists
    have hlo := le_renyiBits_mixture ρ σ p hp hsum hmix ha (fun j => (hall j).le)
    exact hρ.not_ge (hlo.trans (renyiBits_le_zero_order a ρ))
  · exact le_renyiBits_mixture ρ σ p hp hsum hmix ha ht

/-- The state used for a branch of probability zero is immaterial. -/
theorem mixture_lower_bound_of_active (ρ : DensityMatrix ι) (σ : κ → DensityMatrix ι)
    (p : κ → ℝ) (hp : ∀ j, 0 ≤ p j) (hsum : ∑ j, p j = 1)
    (hmix : ρ.matrix = ∑ j, (p j : ℂ) • (σ j).matrix) {α : ℝ≥0} {t : ℝ}
    (ht : ∀ j, 0 < p j → t ≤ renyiBits α (σ j)) : t ≤ renyiBits α ρ := by
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hsum.trans_ne one_ne_zero)
  let τ (j : κ) := if p j = 0 then σ i else σ j
  apply mixture_lower_bound ρ τ p hp hsum
  · rw [hmix]
    apply Finset.sum_congr rfl
    intro j _
    by_cases h : p j = 0 <;> simp [τ, h]
  · intro j
    by_cases h : p j = 0
    · rw [show τ j = σ i from if_pos h]
      exact ht i (lt_of_le_of_ne (hp i) (Ne.symm hi))
    · rw [show τ j = σ j from if_neg h]
      exact ht j (lt_of_le_of_ne (hp j) (Ne.symm h))

end Delayed.Proof

end


