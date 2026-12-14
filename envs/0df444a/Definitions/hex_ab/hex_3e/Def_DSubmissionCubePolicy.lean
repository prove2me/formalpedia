-- Prove2me | Definitions.hex_ab.hex_3e.Def_DSubmissionCubePolicy
-- name    : DSubmissionCubePolicy
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T14:11:12.450912+00:00
-- url     : https://prove2.me/theorems/ab3e5f96-56c0-5c94-87fc-9b4716989347
-- title:
--   D module Submission.Cube.Policy
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_6d.hex_9c.Def_DSubmissionMultiscalePolicy
import Definitions.hex_4b.hex_86.Def_DSubmissionAdaptiveNativeAdaptiveWalshRecurrence

set_option autoImplicit false

/-! # The width policy of the full-cube step and its asymptotic margins

Cube analogue of `Multiscale/Policy.lean` (same label alphabet construction; the
helper lemmas are copies of its private ones). All parameters are natural-number
functions of the Walsh width `k`.

* `u = ⌊log₂(k+1)⌋`, `z = ⌊u/2⌋ - D0·⌊√u⌋` with the fixed `D0 = 16`, and
  `m = 2^z + 1` real queries (odd once `z ≥ 1`). So `log m = x/2 - D0'·√x + O(1)`
  with `x = log(k+1)` (`X = x/2 - D0√x` of the note, up to the constant `√log 2`).
* The alphabet is the multiscale one (`Multiscale.Policy.oddL`, `blocks`,
  `blockSize`, `prefixSize`, `bitsAt`, `blockBits`, `capacity`), re-optimized with
  the capacity test of the cube: `β` is the least exponent for which every
  `r_i ≥ 1` and `∑ n_i r_i ≥ 2L + z + 2`. This gives `W = 2^labelBits ≥ 4^L·2^(z+2)
  ≥ 2·4^L·m` (`capacity_test`), i.e. `labelBits ≥ 2L + log₂ m + O(1)`.

The local weight is `2^β = exp(√(X/(2F_∞)) + o(√x))`, i.e. the axis coefficient
is `axisLimit = √(1/(4F_∞))` (the constant of `Cube.Numerics.cube_margins_of_gt`).
The margins:
* `weight_margin`: `poly^(c(d+1)) · 2^β ≤ env(a)` for every `a > axisLimit`;
* `width_margin`: children of width `≤ c·Q·⌊k/m⌋` have
  `logWidth ≤ ρ·logWidth k` for every `ρ > 1/2`;
* `ordinary_margin`: `K·m·2^(D0·L)·poly^(c(d+1)) ≤ √(k+1)` (so the ordinary
  bill `2^k·m·exp(O(L))` is at most `scale k`, `ordinary_scale`). -/

namespace Cube.Policy
open Finset Filter
open AdaptiveDFT.AdaptiveWalshRecurrence (logWidth squareRootEnvelope)
open Multiscale.Policy (oddL blocks blockSize prefixSize bitsAt blockBits capacity Finf Finf_pos)

/-- The fixed constant of `log m = x/2 - D0·√x`. -/
def D0 : ℕ := 16

def u (k : ℕ) : ℕ := Nat.log 2 (k + 1)
def z (k : ℕ) : ℕ := u k / 2 - D0 * Nat.sqrt (u k)
def m (k : ℕ) : ℕ := 2 ^ z k + 1

/-- The cube capacity test: `∑ n_i r_i ≥ 2L + z + 2`. -/
def Feasible (k β : ℕ) : Prop :=
  1 ≤ oddL β ∧ (∀ i < blocks (oddL β), 1 ≤ blockBits β i) ∧
    2 * oddL β + z k + 2 ≤ capacity β

instance (k β : ℕ) : Decidable (Feasible k β) := by unfold Feasible; infer_instance

/-! ## Helper lemmas (combinatorics of the policy) -/

lemma sum_ite_lt (r d : ℕ) (h : r ≤ d) : ∑ i ∈ range d, (if i < r then 1 else 0) = r := by
  induction d generalizing r with
  | zero => simp at h; simp [h]
  | succ d ih =>
    rw [Finset.sum_range_succ]
    rcases Nat.lt_or_ge r (d + 1) with h' | h'
    · rw [ih r (by omega)]; simp; omega
    · have hr : r = d + 1 := by omega
      subst hr
      have : ∑ i ∈ range d, (if i < d + 1 then 1 else 0) = ∑ i ∈ range d, (if i < d then 1 else 0) := by
        apply Finset.sum_congr rfl; intro i hi; simp at hi; simp [hi, show i < d + 1 by omega]
      rw [this, ih d le_rfl]; simp

lemma sum_blockSize (L d : ℕ) (hd : 0 < d) : ∑ i ∈ range d, blockSize L d i = L := by
  unfold blockSize
  rw [Finset.sum_add_distrib, sum_ite_lt _ _ (Nat.mod_lt _ hd).le]
  simp [Nat.div_add_mod]

lemma blockSize_le (L d i : ℕ) : blockSize L d i ≤ L / d + 1 := by
  unfold blockSize; split_ifs <;> omega

lemma prefixSize_le (L d i : ℕ) (hi : i < d) : prefixSize L d i ≤ L := by
  unfold prefixSize
  calc ∑ j ∈ range (i + 1), blockSize L d j ≤ ∑ j ∈ range d, blockSize L d j :=
        Finset.sum_le_sum_of_subset (Finset.range_subset_range.2 (by omega))
    _ = L := sum_blockSize L d (by omega)

lemma two_mul_sum_prefix (f : ℕ → ℕ) (d : ℕ) :
    2 * ∑ i ∈ range d, f i * ∑ j ∈ range (i + 1), f j =
      (∑ i ∈ range d, f i) ^ 2 + ∑ i ∈ range d, f i ^ 2 := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, mul_add, ih, Finset.sum_range_succ, Finset.sum_range_succ]
    ring


lemma oddL_le_log (β : ℕ) : oddL β ≤ Nat.log 3 (2 ^ β) := by
  unfold oddL; dsimp only; split_ifs <;> omega

lemma log_le_oddL_add (β : ℕ) : Nat.log 3 (2 ^ β) ≤ oddL β + 1 := by
  unfold oddL; dsimp only; split_ifs <;> omega

lemma three_pow_oddL_le (β : ℕ) : 3 ^ oddL β ≤ 2 ^ β :=
  (Nat.pow_le_pow_right (by norm_num) (oddL_le_log β)).trans
    (Nat.pow_log_le_self 3 (by positivity))

lemma two_pow_lt_three_pow (β : ℕ) : 2 ^ β < 3 ^ (oddL β + 2) :=
  (Nat.lt_pow_succ_log_self (by norm_num) _).trans_le
    (Nat.pow_le_pow_right (by norm_num) (by have := log_le_oddL_add β; omega))

lemma oddL_le (β : ℕ) : oddL β ≤ β := by
  have h1 := three_pow_oddL_le β
  have h2 : 2 ^ oddL β ≤ 3 ^ oddL β := Nat.pow_le_pow_left (by norm_num) _
  exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).1 (h2.trans h1)

lemma oddL_odd (β : ℕ) (h : 1 ≤ oddL β) : Odd (oddL β) := by
  revert h; unfold oddL; dsimp only; split_ifs with h
  · intro _; exact Nat.odd_iff.2 h
  · intro h'; rw [Nat.odd_iff]; omega

lemma one_le_oddL (β : ℕ) (h : 2 ≤ β) : 1 ≤ oddL β := by
  have h3 : 3 ^ 1 ≤ 2 ^ β := by
    calc 3 ^ 1 ≤ 2 ^ 2 := by norm_num
      _ ≤ 2 ^ β := Nat.pow_le_pow_right (by norm_num) h
  have : 1 ≤ Nat.log 3 (2 ^ β) := Nat.le_log_of_pow_le (by norm_num) h3
  unfold oddL; dsimp only; split_ifs <;> omega

lemma oddL_mul_log_le (β : ℕ) : (oddL β : ℝ) * Real.log 3 ≤ β * Real.log 2 := by
  have h : ((3 : ℝ)) ^ oddL β ≤ (2 : ℝ) ^ β := by exact_mod_cast three_pow_oddL_le β
  have := Real.log_le_log (by positivity) h
  rwa [Real.log_pow, Real.log_pow] at this

lemma lt_oddL_mul_log (β : ℕ) : (β : ℝ) * Real.log 2 < (oddL β + 2) * Real.log 3 := by
  have h : ((2 : ℝ)) ^ β < (3 : ℝ) ^ (oddL β + 2) := by exact_mod_cast two_pow_lt_three_pow β
  have := Real.log_lt_log (by positivity) h
  rw [Real.log_pow, Real.log_pow] at this; push_cast at this; exact this

lemma bitsAt_le (β S : ℕ) : bitsAt β S ≤ 2 * β := by
  unfold bitsAt
  have h : 2 ^ (2 * β) * 8 ^ (2 * S) / 17 ^ (2 * S) ≤ 2 ^ (2 * β) := by
    apply Nat.div_le_of_le_mul
    rw [mul_comm (17 ^ (2 * S))]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by norm_num) _)
  calc Nat.log 2 _ ≤ Nat.log 2 (2 ^ (2 * β)) := Nat.log_mono_right h
    _ = 2 * β := Nat.log_pow (by norm_num) _

lemma bitsAt_lower (β S : ℕ) :
    ((2 : ℝ) * β - 1) * Real.log 2 - 2 * S * Real.log (17 / 8) < bitsAt β S * Real.log 2 := by
  set q := 2 ^ (2 * β) * 8 ^ (2 * S) / 17 ^ (2 * S)
  have h1 : q < 2 ^ (bitsAt β S + 1) := Nat.lt_pow_succ_log_self (by norm_num) q
  have h2 : 2 ^ (2 * β) * 8 ^ (2 * S) < 17 ^ (2 * S) * (q + 1) :=
    Nat.lt_mul_div_succ _ (by positivity)
  have h3 : 2 ^ (2 * β) * 8 ^ (2 * S) < 17 ^ (2 * S) * 2 ^ (bitsAt β S + 1) :=
    h2.trans_le (Nat.mul_le_mul_left _ h1)
  have h4 : ((2 : ℝ) ^ (2 * β) * 8 ^ (2 * S)) < (17 : ℝ) ^ (2 * S) * 2 ^ (bitsAt β S + 1) := by
    exact_mod_cast h3
  have h5 := Real.log_lt_log (by positivity) h4
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow] at h5
  have h8 : Real.log 8 = 3 * Real.log 2 := by
    rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
  rw [Real.log_div (by norm_num) (by norm_num), h8]
  rw [h8] at h5
  push_cast at h5
  nlinarith

lemma blocks_pos (L : ℕ) : 0 < blocks L := by unfold blocks; omega

lemma div_blocks_le (L : ℕ) : L / blocks L ≤ blocks L + 2 := by
  apply Nat.div_le_of_le_mul
  have h1 := Nat.lt_succ_sqrt L
  have h2 : Nat.sqrt L ≤ blocks L := le_max_right _ _
  have h3 : L ≤ Nat.sqrt L * (Nat.sqrt L + 2) := by nlinarith
  calc L ≤ Nat.sqrt L * (Nat.sqrt L + 2) := h3
    _ ≤ blocks L * (blocks L + 2) := Nat.mul_le_mul h2 (by omega)

lemma blocks_sq_le (L : ℕ) (h : 1 ≤ L) : blocks L ^ 2 ≤ L := by
  have h1 : 1 ≤ Nat.sqrt L := Nat.le_sqrt.2 (by simpa using h)
  have h2 : blocks L = Nat.sqrt L := by unfold blocks; omega
  rw [h2, sq]; exact Nat.sqrt_le L

lemma sum_sq_blockSize (L : ℕ) :
    ∑ i ∈ range (blocks L), blockSize L (blocks L) i ^ 2 ≤ L * (blocks L + 3) := by
  calc ∑ i ∈ range (blocks L), blockSize L (blocks L) i ^ 2
      ≤ ∑ i ∈ range (blocks L), blockSize L (blocks L) i * (blocks L + 3) := by
        apply Finset.sum_le_sum; intro i _
        rw [sq]; apply Nat.mul_le_mul_left
        have := blockSize_le L (blocks L) i; have := div_blocks_le L; omega
    _ = L * (blocks L + 3) := by rw [← Finset.sum_mul, sum_blockSize L _ (blocks_pos L)]

lemma two_sum_prefix_le (L : ℕ) :
    2 * ∑ i ∈ range (blocks L), blockSize L (blocks L) i * prefixSize L (blocks L) i ≤
      L ^ 2 + L * (blocks L + 3) := by
  have h := two_mul_sum_prefix (blockSize L (blocks L)) (blocks L)
  unfold prefixSize
  rw [h, sum_blockSize L _ (blocks_pos L)]
  have := sum_sq_blockSize L; omega

lemma capacity_lower (β : ℕ) :
    ((2 : ℝ) * β - 1) * Real.log 2 * oddL β -
        Real.log (17 / 8) * ((oddL β : ℝ) ^ 2 + oddL β * (blocks (oddL β) + 3)) ≤
      capacity β * Real.log 2 := by
  set L := oddL β with hLdef
  set D := blocks L with hD
  have hM : 0 ≤ Real.log (17 / 8) := Real.log_nonneg (by norm_num)
  have hsum : (∑ i ∈ range D, (blockSize L D i : ℝ)) = L := by
    exact_mod_cast sum_blockSize L D (blocks_pos L)
  have hpre : 2 * (∑ i ∈ range D, (blockSize L D i : ℝ) * prefixSize L D i) ≤
      (L : ℝ) ^ 2 + L * (D + 3) := by
    exact_mod_cast two_sum_prefix_le L
  have hcap : (capacity β : ℝ) * Real.log 2 =
      ∑ i ∈ range D, (blockSize L D i : ℝ) * (blockBits β i * Real.log 2) := by
    unfold capacity; push_cast; rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro i _; ring
  have hterm : ∀ i ∈ range D, (blockSize L D i : ℝ) *
      (((2 : ℝ) * β - 1) * Real.log 2 - 2 * prefixSize L D i * Real.log (17 / 8)) ≤
      (blockSize L D i : ℝ) * (blockBits β i * Real.log 2) := by
    intro i _
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    exact (bitsAt_lower β _).le
  have hexp : ∑ i ∈ range D, (blockSize L D i : ℝ) *
      (((2 : ℝ) * β - 1) * Real.log 2 - 2 * prefixSize L D i * Real.log (17 / 8)) =
      ((2 : ℝ) * β - 1) * Real.log 2 * (∑ i ∈ range D, (blockSize L D i : ℝ)) -
        Real.log (17 / 8) * (2 * (∑ i ∈ range D, (blockSize L D i : ℝ) * prefixSize L D i)) := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro i _; ring
  rw [hcap]
  calc ((2 : ℝ) * β - 1) * Real.log 2 * L - Real.log (17 / 8) * ((L : ℝ) ^ 2 + L * (D + 3))
      ≤ ((2 : ℝ) * β - 1) * Real.log 2 * (∑ i ∈ range D, (blockSize L D i : ℝ)) -
        Real.log (17 / 8) * (2 * (∑ i ∈ range D, (blockSize L D i : ℝ) * prefixSize L D i)) := by
        rw [hsum]; nlinarith
    _ = _ := hexp.symm
    _ ≤ _ := Finset.sum_le_sum hterm

/-! ## Helper lemmas (the logarithmic constants) -/

lemma log2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
lemma log3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
lemma logM_pos : 0 < Real.log (17 / 8) := Real.log_pos (by norm_num)

lemma log2_lt_log3 : Real.log 2 < Real.log 3 := Real.log_lt_log (by norm_num) (by norm_num)

lemma eight_logM_le : 8 * Real.log (17 / 8) ≤ 7 * Real.log 3 := by
  have h := Real.log_le_log (by norm_num) (show ((17 : ℝ) / 8) ^ 8 ≤ (3 : ℝ) ^ 7 by norm_num)
  rwa [Real.log_pow, Real.log_pow] at h

lemma logM_le_log3 : Real.log (17 / 8) ≤ Real.log 3 := by
  have := eight_logM_le; have := log3_pos; linarith

lemma two_log2_add_logM_le : 2 * Real.log 2 + Real.log (17 / 8) ≤ 2 * Real.log 3 := by
  have h := Real.log_le_log (by norm_num) (show (2 : ℝ) ^ 2 * (17 / 8) ≤ (3 : ℝ) ^ 2 by norm_num)
  rwa [Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow] at h

/-- `K = 2 F_∞ log 2`, the quadratic coefficient of the capacity in bits. -/
private noncomputable def Kc : ℝ :=
  2 * (1 / Real.log 3 - Real.log (17 / 8) / (2 * Real.log 3 ^ 2)) * Real.log 2

lemma Kc_eq : Kc = (2 * Real.log 3 - Real.log (17 / 8)) * Real.log 2 / Real.log 3 ^ 2 := by
  have := log3_pos.ne'
  unfold Kc; field_simp

lemma Kc_pos : 0 < Kc := by
  rw [Kc_eq]
  have := logM_le_log3; have := log3_pos; have := log2_pos
  apply div_pos (mul_pos (by linarith) log2_pos) (by positivity)

lemma cap_algebra {N M ℓ β L D s z cap K : ℝ} (hN : 0 < N) (hM : 0 < M) (hℓ : 0 < ℓ)
    (hMN : M ≤ N) (hK : K = (2 * N - M) * ℓ / N ^ 2) (hL0 : 0 ≤ L) (hLb : L ≤ β)
    (hLN : L * N ≤ β * ℓ) (hLN2 : β * ℓ < (L + 2) * N) (hD0 : 0 ≤ D) (hD : D ≤ s) (hs : 0 ≤ s) (hβ : 0 ≤ β)
    (hcap : (2 * β - 1) * ℓ * L - M * (L ^ 2 + L * (D + 3)) ≤ cap * ℓ)
    (h : z + 13 * β + 2 * β * s + 2 ≤ K * β ^ 2) :
    2 * L + z + 2 ≤ cap := by
  set A := β * ℓ with hA
  have hA0 : 0 ≤ A := by positivity
  have hq : N ^ 2 * (2 * A * L - M * L ^ 2) ≥ (2 * N - M) * A ^ 2 - 4 * A * N ^ 2 := by
    have e1 : 2 * A * N * (L * N) ≥ 2 * A * N * (A - 2 * N) := by
      apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have e2 : M * (L * N) ^ 2 ≤ M * A ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ hM.le
      exact pow_le_pow_left₀ (by positivity) hLN 2
    nlinarith
  have hN2 : 0 < N ^ 2 := by positivity
  have hKA : K * β ^ 2 * ℓ = (2 * N - M) * A ^ 2 / N ^ 2 := by
    rw [hK, hA]; field_simp
  have hq' : K * β ^ 2 * ℓ - 4 * A ≤ 2 * A * L - M * L ^ 2 := by
    rw [hKA, div_sub' hN2.ne', div_le_iff₀ hN2]
    linarith
  have hr1 : ℓ * L ≤ A := by rw [hA]; nlinarith
  have hr2 : M * L * (D + 3) ≤ A * (s + 3) := by
    have : M * L ≤ A := by nlinarith
    exact mul_le_mul this (by linarith) (by linarith) hA0
  have hfin : (K * β ^ 2 - 8 * β - β * s) * ℓ ≤ cap * ℓ := by
    have e : (K * β ^ 2 - 8 * β - β * s) * ℓ =
        K * β ^ 2 * ℓ - 4 * A - A - A * (s + 3) := by rw [hA]; ring
    have e' : (2 * β - 1) * ℓ * L - M * (L ^ 2 + L * (D + 3)) =
        (2 * A * L - M * L ^ 2) - ℓ * L - M * L * (D + 3) := by rw [hA]; ring
    rw [e]; linarith
  have hfin' := le_of_mul_le_mul_right hfin hℓ
  have : 0 ≤ β * s := by positivity
  linarith

lemma feasible_of_bound (k β : ℕ) (h4 : 4 ≤ β)
    (h : (z k : ℝ) + 13 * β + 2 * β * Real.sqrt β + 2 ≤ Kc * (β : ℝ) ^ 2) :
    Feasible k β := by
  have hL1 : 1 ≤ oddL β := one_le_oddL β (by omega)
  set L := oddL β with hLdef
  set N := Real.log 3
  set M := Real.log (17 / 8)
  set ℓ := Real.log 2
  have hN := log3_pos; have hM := logM_pos; have hℓ := log2_pos
  have h87 := eight_logM_le; have hMN := logM_le_log3
  have hLN : (L : ℝ) * N ≤ β * ℓ := oddL_mul_log_le β
  have hLN2 : (β : ℝ) * ℓ < (L + 2) * N := lt_oddL_mul_log β
  have hLb : (L : ℝ) ≤ β := by exact_mod_cast oddL_le β
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  have hβ4 : (4 : ℝ) ≤ β := by exact_mod_cast h4
  refine ⟨hL1, ?_, ?_⟩
  · intro i hi
    have hS : prefixSize L (blocks L) i ≤ L := prefixSize_le L _ i hi
    have hS' : (prefixSize L (blocks L) i : ℝ) ≤ L := by exact_mod_cast hS
    have hb := bitsAt_lower β (prefixSize L (blocks L) i)
    have h1 : 2 * (prefixSize L (blocks L) i : ℝ) * M ≤ 2 * L * M := by
      have := mul_le_mul_of_nonneg_right hS' hM.le; linarith
    have h2 : 8 * ((L : ℝ) * M) ≤ 7 * (β * ℓ) := by nlinarith
    have h3 : (0 : ℝ) < blockBits β i * ℓ := by
      unfold blockBits; nlinarith
    have : (0 : ℝ) < blockBits β i := by
      by_contra hc; push Not at hc; nlinarith
    exact_mod_cast this
  · have hcap := capacity_lower β
    rw [← hLdef] at hcap
    have hD : (blocks L : ℝ) ≤ Real.sqrt β := by
      apply Real.le_sqrt_of_sq_le
      have : blocks L ^ 2 ≤ β := (blocks_sq_le L hL1).trans (oddL_le β)
      exact_mod_cast this
    have : (2 * L + z k + 2 : ℝ) ≤ capacity β :=
      cap_algebra hN hM hℓ hMN Kc_eq hL0 hLb hLN hLN2 (Nat.cast_nonneg _) hD (Real.sqrt_nonneg _)
        (by positivity) hcap h
    exact_mod_cast this
lemma exists_large {θ : ℝ} (hθ : 0 < θ) :
    ∃ B : ℝ, ∀ β : ℝ, B ≤ β → 13 * β + 2 * β * Real.sqrt β + 2 ≤ θ * β ^ 2 := by
  refine ⟨(17 / θ + 1) ^ 2, fun β hβ => ?_⟩
  set n := 17 / θ + 1 with hn
  have hn1 : 1 ≤ n := by have : 0 < 17 / θ := by positivity
                         linarith
  have hθn : 17 ≤ θ * n := by
    rw [hn, mul_add, mul_div_cancel₀ _ hθ.ne']; linarith
  have hβ1 : 1 ≤ β := le_trans (by nlinarith) hβ
  have hsq : n ≤ Real.sqrt β := Real.le_sqrt_of_sq_le hβ
  have hss : Real.sqrt β * Real.sqrt β = β := Real.mul_self_sqrt (by linarith)
  have hβn : n ≤ β := by nlinarith
  have e1 : n * (β * Real.sqrt β) ≤ β ^ 2 := by
    have := mul_le_mul_of_nonneg_left hsq (show 0 ≤ β * Real.sqrt β by positivity)
    nlinarith
  have e2 : n * β ≤ β ^ 2 := by nlinarith
  have e3 : n * 1 ≤ β ^ 2 := by nlinarith
  have : n * (13 * β + 2 * β * Real.sqrt β + 2) ≤ n * (θ * β ^ 2) := by nlinarith
  exact le_of_mul_le_mul_left this (by linarith)


/-- Feasibility holds for every width at some budget. -/
theorem feasible_exists (k : ℕ) : ∃ β, Feasible k β := by
  obtain ⟨B, hB⟩ := exists_large (half_pos Kc_pos)
  have hK := Kc_pos
  set x : ℝ := max B (max 4 (4 * z k / Kc)) with hx
  refine ⟨⌈x⌉₊, ?_⟩
  have hβx : x ≤ (⌈x⌉₊ : ℝ) := Nat.le_ceil x
  set β := ⌈x⌉₊
  have h1 : B ≤ (β : ℝ) := le_trans (le_max_left _ _) hβx
  have h2 : (4 : ℝ) ≤ β := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hβx
  have h3 : 4 * (z k : ℝ) / Kc ≤ β :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hβx
  have h3' : 4 * (z k : ℝ) ≤ Kc * β := by rw [div_le_iff₀ hK] at h3; linarith
  apply feasible_of_bound k β (by exact_mod_cast h2)
  have := hB β h1
  have hz : (0 : ℝ) ≤ z k := Nat.cast_nonneg _
  nlinarith

def beta (k : ℕ) : ℕ := Nat.find (feasible_exists k)
def L (k : ℕ) : ℕ := oddL (beta k)
def d (k : ℕ) : ℕ := blocks (L k)
def bits (k i : ℕ) : ℕ := blockBits (beta k) i
/-- Ambient dimension `Q = ∑ n_i 2^(r_i)`. -/
def Q (k : ℕ) : ℕ := ∑ i ∈ range (d k), blockSize (L k) (d k) i * 2 ^ bits k i
/-- The polynomial base of the ledger bounds (as in `Multiscale.TopLevel.poly`). -/
def poly (k : ℕ) : ℕ := L k + 2 * beta k + 4

theorem beta_feasible (k : ℕ) : Feasible k (beta k) := Nat.find_spec (feasible_exists k)

theorem capacity_ge (k : ℕ) : 2 * L k + z k + 2 ≤ capacity (beta k) := (beta_feasible k).2.2

/-- The capacity test in multiplicative form: `2 · 4^L · m ≤ 2^capacity`. -/
theorem capacity_test (k : ℕ) : 2 * (4 ^ L k * m k) ≤ 2 ^ capacity (beta k) := by
  have hm : m k ≤ 2 ^ (z k + 1) := by
    unfold m; rw [pow_succ]; have := Nat.one_le_two_pow (n := z k); omega
  have h4 : 4 ^ L k = 2 ^ (2 * L k) := by rw [pow_mul]; norm_num
  calc 2 * (4 ^ L k * m k) ≤ 2 * (2 ^ (2 * L k) * 2 ^ (z k + 1)) := by
        rw [h4]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hm)
    _ = 2 ^ (2 * L k + z k + 2) := by rw [← pow_add]; ring
    _ ≤ 2 ^ capacity (beta k) := Nat.pow_le_pow_right (by norm_num) (capacity_ge k)

/-! ## Limiting constants -/

/-- The local axis coefficient of the cube: `√(1/(4F_∞))`. -/
noncomputable def axisLimit : ℝ := Real.sqrt (1 / (4 * Finf))

lemma Kc_eq_Finf : Kc = 2 * Finf * Real.log 2 := rfl

lemma axisLimit_pos : 0 < axisLimit := by
  have := Finf_pos; unfold axisLimit; positivity

lemma axisLimit_sq : axisLimit ^ 2 = 1 / (4 * Finf) := by
  have := Finf_pos
  unfold axisLimit
  rw [Real.sq_sqrt (by positivity)]

lemma Finf_mul : Finf * Real.log 3 ^ 2 = Real.log 3 - Real.log (17 / 8) / 2 := by
  have := log3_pos.ne'
  unfold Finf; field_simp

lemma one_lt_log3 : 1 < Real.log 3 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have := Real.exp_one_lt_d9; linarith

/-- `axisLimit < log 3`, so `L ≤ θ·√x` with `θ < 1` (used by the ordinary margin). -/
lemma axisLimit_lt_log3 : axisLimit < Real.log 3 := by
  have hF := Finf_pos
  have h1 := Finf_mul
  have h2 := eight_logM_le
  have h3 := one_lt_log3
  have hsq : axisLimit ^ 2 < Real.log 3 ^ 2 := by
    rw [axisLimit_sq, div_lt_iff₀ (by positivity)]
    nlinarith
  exact lt_of_pow_lt_pow_left₀ 2 log3_pos.le hsq

/-! ## Helper lemmas (asymptotics) -/

lemma logWidth_nonneg (k : ℕ) : 0 ≤ logWidth k := by
  unfold logWidth; exact Real.log_nonneg (by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith)

lemma u_mul_log2_le (k : ℕ) : (u k : ℝ) * Real.log 2 ≤ logWidth k := by
  have h1 : 2 ^ u k ≤ k + 1 := Nat.pow_log_le_self 2 (by omega)
  have h2 : ((2 : ℝ)) ^ u k ≤ (k : ℝ) + 1 := by exact_mod_cast h1
  have := Real.log_le_log (by positivity) h2
  rw [Real.log_pow] at this; unfold logWidth; exact this

lemma logWidth_lt (k : ℕ) : logWidth k < ((u k : ℝ) + 1) * Real.log 2 := by
  have h1 : k + 1 < 2 ^ (u k + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have h2 : (k : ℝ) + 1 < (2 : ℝ) ^ (u k + 1) := by exact_mod_cast h1
  have := Real.log_lt_log (by positivity) h2
  rw [Real.log_pow] at this; unfold logWidth; push_cast at this; linarith

theorem two_z_le (k : ℕ) : 2 * z k ≤ u k := by unfold z; omega

lemma z_mul_log2_le (k : ℕ) : 2 * (z k : ℝ) * Real.log 2 ≤ logWidth k := by
  have h : ((2 * z k : ℕ) : ℝ) ≤ u k := by exact_mod_cast two_z_le k
  have := u_mul_log2_le k
  push_cast at h
  nlinarith [log2_pos]

lemma eventually_ge_sqrt (T : ℝ) : ∀ᶠ k : ℕ in atTop, T ≤ Real.sqrt (logWidth k) := by
  rw [Filter.eventually_atTop]
  refine ⟨⌈Real.exp (T ^ 2)⌉₊, fun k hk => ?_⟩
  rcases le_or_gt T 0 with hT | hT
  · exact hT.trans (Real.sqrt_nonneg _)
  apply Real.le_sqrt_of_sq_le
  unfold logWidth
  rw [Real.le_log_iff_exp_le (by positivity)]
  have : Real.exp (T ^ 2) ≤ (k : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hk)
  linarith

/-- `⌊√u⌋·log 2 ≤ √x`. -/
lemma sqrtu_mul_log2_le (k : ℕ) :
    (Nat.sqrt (u k) : ℝ) * Real.log 2 ≤ Real.sqrt (logWidth k) := by
  have hℓ := log2_pos
  have hℓ1 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  apply Real.le_sqrt_of_sq_le
  have h1 : ((Nat.sqrt (u k) * Nat.sqrt (u k) : ℕ) : ℝ) ≤ u k := by
    exact_mod_cast Nat.sqrt_le (u k)
  push_cast at h1
  have h2 := u_mul_log2_le k
  have h0 : (0 : ℝ) ≤ Nat.sqrt (u k) := Nat.cast_nonneg _
  calc ((Nat.sqrt (u k) : ℝ) * Real.log 2) ^ 2
      = (Nat.sqrt (u k) : ℝ) * Nat.sqrt (u k) * Real.log 2 * Real.log 2 := by ring
    _ ≤ (u k : ℝ) * Real.log 2 * 1 := by
        apply mul_le_mul (mul_le_mul_of_nonneg_right h1 hℓ.le) hℓ1.le hℓ.le
        have : (0 : ℝ) ≤ u k := Nat.cast_nonneg _
        positivity
    _ ≤ logWidth k := by linarith

/-- `√x < ⌊√u⌋ + 1`. -/
lemma sqrt_lt_sqrtu (k : ℕ) : Real.sqrt (logWidth k) < (Nat.sqrt (u k) : ℝ) + 1 := by
  have hℓ := log2_pos
  have hℓ1 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have h1 : u k + 1 ≤ (Nat.sqrt (u k) + 1) * (Nat.sqrt (u k) + 1) := Nat.lt_succ_sqrt (u k)
  have h1' : ((u k : ℝ) + 1) ≤ ((Nat.sqrt (u k) : ℝ) + 1) ^ 2 := by
    have : ((u k + 1 : ℕ) : ℝ) ≤ (((Nat.sqrt (u k) + 1) * (Nat.sqrt (u k) + 1) : ℕ) : ℝ) := by
      exact_mod_cast h1
    push_cast at this; nlinarith
  have h2 := logWidth_lt k
  have h3 : logWidth k < (u k : ℝ) + 1 := by
    have : (0 : ℝ) ≤ u k := Nat.cast_nonneg _
    nlinarith
  rw [Real.sqrt_lt' (by positivity)]
  linarith

lemma beta_bound {a' : ℝ} (ha : axisLimit < a') :
    ∀ᶠ k : ℕ in atTop, (beta k : ℝ) * Real.log 2 ≤ a' * Real.sqrt (logWidth k) := by
  have hℓ := log2_pos
  have hK := Kc_pos
  have hax := axisLimit_pos
  set a'' := (axisLimit + a') / 2 with ha''
  have ha''1 : axisLimit < a'' := by linarith
  have ha''2 : a'' < a' := by linarith
  set b := a'' / Real.log 2 with hb
  have hb0 : 0 < b := div_pos (by linarith) hℓ
  have hbl : b * Real.log 2 = a'' := by rw [hb]; field_simp
  set c0 := 1 / (2 * Real.log 2 * b ^ 2) with hc0
  have hc0pos : 0 < c0 := by positivity
  have hkey : c0 < Kc := by
    have hsq : axisLimit ^ 2 < a'' ^ 2 := pow_lt_pow_left₀ ha''1 hax.le (by norm_num)
    rw [axisLimit_sq] at hsq
    have hF := Finf_pos
    have h1 : 1 < 4 * Finf * a'' ^ 2 := by
      rw [div_lt_iff₀ (by positivity)] at hsq; linarith
    rw [hc0, Kc_eq_Finf, div_lt_iff₀ (by positivity)]
    have : 2 * Finf * Real.log 2 * (2 * Real.log 2 * b ^ 2) = 4 * Finf * (b * Real.log 2) ^ 2 := by
      ring
    rw [this, hbl]; exact h1
  obtain ⟨B, hB⟩ := exists_large (sub_pos.2 hkey)
  filter_upwards [eventually_ge_sqrt (max (max (B / b) (4 / b)) (Real.log 2 / (a' - a'')))]
    with k hk
  set t := Real.sqrt (logWidth k) with ht
  have ht2 : t ^ 2 = logWidth k := Real.sq_sqrt (logWidth_nonneg k)
  have hbB : B ≤ b * t := by
    have := (le_max_left _ _).trans ((le_max_left _ _).trans hk)
    rwa [div_le_iff₀ hb0, mul_comm] at this
  have hb4 : 4 ≤ b * t := by
    have := (le_max_right _ _).trans ((le_max_left _ _).trans hk)
    rwa [div_le_iff₀ hb0, mul_comm] at this
  have hlt : Real.log 2 ≤ (a' - a'') * t := by
    have := (le_max_right _ _).trans hk
    rwa [div_le_iff₀ (by linarith), mul_comm] at this
  set β₁ := ⌈b * t⌉₊ with hβ₁
  have hβ₁ge : b * t ≤ (β₁ : ℝ) := Nat.le_ceil _
  have hβ₁lt : (β₁ : ℝ) < b * t + 1 := Nat.ceil_lt_add_one (by linarith)
  have hfeas : Feasible k β₁ := by
    apply feasible_of_bound k β₁ (by exact_mod_cast hb4.trans hβ₁ge)
    have h1 := hB β₁ (hbB.trans hβ₁ge)
    have hz := z_mul_log2_le k
    have h2 : (z k : ℝ) ≤ c0 * (β₁ : ℝ) ^ 2 := by
      have e1 : (b * t) ^ 2 ≤ (β₁ : ℝ) ^ 2 := pow_le_pow_left₀ (by linarith) hβ₁ge 2
      have e2 : c0 * (b * t) ^ 2 = logWidth k / (2 * Real.log 2) := by
        rw [hc0, mul_pow, ht2]; field_simp
      have e3 : (z k : ℝ) ≤ logWidth k / (2 * Real.log 2) := by
        rw [le_div_iff₀ (by positivity)]; linarith
      nlinarith
    nlinarith
  have hle : beta k ≤ β₁ := Nat.find_min' (feasible_exists k) hfeas
  have hle' : (beta k : ℝ) ≤ β₁ := by exact_mod_cast hle
  nlinarith

lemma sqrt_mul_log_le {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℝ, ∀ y : ℝ, 0 ≤ y → (Real.sqrt y + 1) * Real.log (3 * y + 4) ≤ ε * y + B := by
  set P := 24 / ε with hP
  have hP0 : 0 < P := by positivity
  refine ⟨8 * P ^ 3 + 32 / P, fun y hy => ?_⟩
  set p := Real.sqrt (Real.sqrt (3 * y + 4)) with hp
  have hp0 : 0 ≤ p := Real.sqrt_nonneg _
  have hp2 : p ^ 2 = Real.sqrt (3 * y + 4) := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hp4 : p ^ 4 = 3 * y + 4 := by
    rw [show p ^ 4 = (p ^ 2) ^ 2 by ring, hp2, Real.sq_sqrt (by linarith)]
  have hp1 : 1 ≤ p ^ 2 := by
    rw [hp2]; exact Real.le_sqrt_of_sq_le (by nlinarith)
  have hppos : 0 < p := by
    rcases hp0.lt_or_eq with h | h
    · exact h
    · rw [← h] at hp1; norm_num at hp1
  have hlog : Real.log (3 * y + 4) ≤ 4 * p := by
    rw [← hp4, Real.log_pow]
    have := Real.log_le_sub_one_of_pos hppos
    push_cast; linarith
  have hlog0 : 0 ≤ Real.log (3 * y + 4) := Real.log_nonneg (by linarith)
  have hsy : Real.sqrt y + 1 ≤ 2 * p ^ 2 := by
    have : Real.sqrt y ≤ Real.sqrt (3 * y + 4) := Real.sqrt_le_sqrt (by linarith)
    rw [← hp2] at this; linarith
  have hmain : (Real.sqrt y + 1) * Real.log (3 * y + 4) ≤ 8 * p ^ 3 := by
    calc (Real.sqrt y + 1) * Real.log (3 * y + 4) ≤ (2 * p ^ 2) * (4 * p) :=
          mul_le_mul hsy hlog hlog0 (by positivity)
      _ = 8 * p ^ 3 := by ring
  refine hmain.trans ?_
  have hPd : 0 < 32 / P := by positivity
  rcases le_or_gt p P with h | h
  · have : p ^ 3 ≤ P ^ 3 := pow_le_pow_left₀ hp0 h 3
    nlinarith
  · have e : 8 * p ^ 3 * P ≤ 8 * p ^ 4 := by
      have : p ^ 3 * P ≤ p ^ 3 * p := mul_le_mul_of_nonneg_left h.le (by positivity)
      nlinarith
    rw [hp4] at e
    have e2 : 8 * p ^ 3 ≤ (8 * (3 * y + 4)) / P := by rw [le_div_iff₀ hP0]; exact e
    have e3 : (8 * (3 * y + 4)) / P = ε * y + 32 / P := by
      rw [hP]; field_simp; ring
    have : 0 ≤ 8 * P ^ 3 := by positivity
    linarith

lemma poly_small (c : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ k : ℕ in atTop,
      ((c * (d k + 1) : ℕ) : ℝ) * Real.log ((poly k : ℕ) : ℝ) ≤
        δ * Real.sqrt (logWidth k) := by
  have hℓ := log2_pos
  set b1 := (axisLimit + 1) / Real.log 2 with hb1
  have hb10 : 0 < b1 := by have := axisLimit_pos; positivity
  set ε := δ / (2 * (c + 1) * b1) with hε
  have hε0 : 0 < ε := by positivity
  obtain ⟨B, hB⟩ := sqrt_mul_log_le hε0
  have hB0 : 0 ≤ B := by
    have := hB 0 le_rfl
    have h4 : 0 ≤ Real.log (3 * 0 + 4) := Real.log_nonneg (by norm_num)
    simp at this; nlinarith [Real.log_nonneg (show (1 : ℝ) ≤ 4 by norm_num)]
  filter_upwards [beta_bound (show axisLimit < axisLimit + 1 by linarith),
    eventually_ge_sqrt (2 * c * B / δ)] with k hk1 hk2
  set t := Real.sqrt (logWidth k)
  set β := beta k with hβ
  have hβ0 : (0 : ℝ) ≤ β := Nat.cast_nonneg _
  have hβt : (β : ℝ) ≤ b1 * t := by
    rw [hb1, div_mul_eq_mul_div, le_div_iff₀ hℓ]; linarith
  have hL1 : 1 ≤ L k := (beta_feasible k).1
  have hLb : L k ≤ β := oddL_le _
  have hd : (d k : ℝ) ≤ Real.sqrt β := by
    apply Real.le_sqrt_of_sq_le
    have : d k ^ 2 ≤ β := (blocks_sq_le _ hL1).trans hLb
    exact_mod_cast this
  have hlog : Real.log ((poly k : ℕ) : ℝ) ≤ Real.log (3 * β + 4) := by
    apply Real.log_le_log (by unfold poly; positivity)
    have : ((L k : ℕ) : ℝ) ≤ β := by exact_mod_cast hLb
    unfold poly; push_cast; linarith
  have hlog0 : 0 ≤ Real.log ((poly k : ℕ) : ℝ) :=
    Real.log_nonneg (by unfold poly; push_cast; have : (0 : ℝ) ≤ L k := Nat.cast_nonneg _; linarith)
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg _
  have h1 : ((c * (d k + 1) : ℕ) : ℝ) * Real.log ((poly k : ℕ) : ℝ) ≤
      c * ((Real.sqrt β + 1) * Real.log (3 * β + 4)) := by
    rw [Nat.cast_mul, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hc0
    rw [Nat.cast_add, Nat.cast_one]
    exact mul_le_mul (by linarith) hlog hlog0 (by positivity)
  have h2 := hB β hβ0
  have hcB : c * B ≤ δ / 2 * t := by
    have := hk2; rw [div_le_iff₀ hδ] at this; linarith
  have hεb : c * ε * b1 ≤ δ / 2 := by
    rw [hε]; field_simp
    nlinarith
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  calc _ ≤ c * ((Real.sqrt β + 1) * Real.log (3 * β + 4)) := h1
    _ ≤ c * (ε * β + B) := mul_le_mul_of_nonneg_left h2 hc0
    _ ≤ c * (ε * (b1 * t) + B) := by
        apply mul_le_mul_of_nonneg_left _ hc0
        nlinarith
    _ = (c * ε * b1) * t + c * B := by ring
    _ ≤ δ / 2 * t + δ / 2 * t := by nlinarith
    _ = δ * t := by ring

lemma natpow_eq_exp (n e : ℕ) (hn : 0 < n) :
    ((n : ℕ) : ℝ) ^ e = Real.exp ((e : ℝ) * Real.log n) := by
  rw [Real.exp_nat_mul, Real.exp_log (by exact_mod_cast hn)]

lemma poly_pos (k : ℕ) : 0 < poly k := by unfold poly; omega

/-! ## Asymptotic margins used by the ledger -/

/-- The local weight bound: the budget `2^β` times a polynomial in `L, β` of
degree proportional to the number of blocks, for any axis coefficient above
`axisLimit = √(1/(4F_∞))`. -/
theorem weight_margin (c : ℕ) {a : ℝ} (ha : axisLimit < a) :
    ∀ᶠ k : ℕ in atTop,
      ((poly k : ℕ) : ℝ) ^ (c * (d k + 1)) * (2 : ℝ) ^ beta k ≤ squareRootEnvelope a k := by
  set a' := (axisLimit + a) / 2 with ha'
  filter_upwards [beta_bound (show axisLimit < a' by linarith),
    poly_small c (show 0 < a - a' by linarith)] with k h1 h2
  unfold squareRootEnvelope
  rw [natpow_eq_exp _ _ (poly_pos k)]
  have h2' : (2 : ℝ) ^ beta k = Real.exp ((beta k : ℝ) * Real.log 2) := by
    rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  rw [h2', ← Real.exp_add, Real.exp_le_exp]
  linarith

/-- The ambient dimension is at most `8^β`. -/
theorem Q_le (k : ℕ) : Q k ≤ 8 ^ beta k := by
  have h1 : Q k ≤ L k * 4 ^ beta k := by
    unfold Q
    calc ∑ i ∈ range (d k), blockSize (L k) (d k) i * 2 ^ bits k i
        ≤ ∑ i ∈ range (d k), blockSize (L k) (d k) i * 4 ^ beta k := by
          apply Finset.sum_le_sum; intro i _
          apply Nat.mul_le_mul_left
          calc 2 ^ bits k i ≤ 2 ^ (2 * beta k) := Nat.pow_le_pow_right (by norm_num) (bitsAt_le _ _)
            _ = 4 ^ beta k := by rw [pow_mul]; norm_num
      _ = L k * 4 ^ beta k := by rw [← Finset.sum_mul, d, sum_blockSize _ _ (blocks_pos _)]
  have h2 : L k < 2 ^ beta k := (oddL_le _).trans_lt (Nat.lt_two_pow_self)
  calc Q k ≤ L k * 4 ^ beta k := h1
    _ ≤ 2 ^ beta k * 4 ^ beta k := Nat.mul_le_mul_right _ h2.le
    _ = 8 ^ beta k := by rw [← mul_pow]; norm_num

/-- The lower bound `z·log 2 ≥ x/2 - log 2 - D0·√x`. -/
lemma z_lower (k : ℕ) :
    logWidth k / 2 - Real.log 2 - D0 * Real.sqrt (logWidth k) ≤ z k * Real.log 2 := by
  have hℓ := log2_pos
  have hN : u k ≤ 2 * z k + 2 * (D0 * Nat.sqrt (u k)) + 1 := by unfold z; omega
  have hR : (u k : ℝ) ≤ 2 * z k + 2 * (D0 * Nat.sqrt (u k)) + 1 := by exact_mod_cast hN
  have h1 := logWidth_lt k
  have h2 := sqrtu_mul_log2_le k
  have hD : (0 : ℝ) ≤ D0 := Nat.cast_nonneg _
  have h3 : (D0 : ℝ) * (Nat.sqrt (u k) * Real.log 2) ≤ D0 * Real.sqrt (logWidth k) :=
    mul_le_mul_of_nonneg_left h2 hD
  have h4 : ((u k : ℝ) + 1) * Real.log 2 ≤
      (2 * z k + 2 * (D0 * Nat.sqrt (u k)) + 2) * Real.log 2 :=
    mul_le_mul_of_nonneg_right (by linarith) hℓ.le
  nlinarith

set_option maxHeartbeats 1000000 in
/-- Every child of width at most `c·Q·⌊k/m⌋` contracts the logarithmic width
below any `ρ > 1/2`. -/
theorem width_margin (c : ℕ) {ρ : ℝ} (hρ : 1 / 2 < ρ) :
    ∀ᶠ k : ℕ in atTop, ∀ w : ℕ, w ≤ c * Q k * (k / m k) →
      logWidth w ≤ ρ * logWidth k := by
  have hℓ := log2_pos
  set g := ρ - 1 / 2 with hg
  have hg0 : 0 < g := by linarith
  set a1 := axisLimit + 1 with ha1
  have ha10 : 0 < a1 := by have := axisLimit_pos; linarith
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hlc : 0 ≤ Real.log ((c : ℝ) + 1) := Real.log_nonneg (by linarith)
  have hD : (0 : ℝ) ≤ D0 := Nat.cast_nonneg _
  filter_upwards [beta_bound (show axisLimit < a1 by linarith),
    eventually_ge_sqrt (max 1 ((3 * a1 + D0 + Real.log ((c : ℝ) + 1) + 2 * Real.log 2) / g))]
    with k hk1 hk2 w hw
  set t := Real.sqrt (logWidth k) with ht
  have ht2 : t ^ 2 = logWidth k := Real.sq_sqrt (logWidth_nonneg k)
  have ht1 : 1 ≤ t := (le_max_left _ _).trans hk2
  have htg : 3 * a1 + D0 + Real.log ((c : ℝ) + 1) + 2 * Real.log 2 ≤ g * t := by
    have := (le_max_right _ _).trans hk2; rw [div_le_iff₀ hg0] at this; linarith
  set β := beta k with hβ
  have hQr : (Q k : ℝ) ≤ (8 : ℝ) ^ β := by exact_mod_cast Q_le k
  have hzk : 2 ^ z k ≤ k + 1 :=
    (Nat.pow_le_pow_right (by norm_num) (by have := two_z_le k; omega : z k ≤ u k)).trans
      (Nat.pow_log_le_self 2 (by omega))
  have hzr : (2 : ℝ) ^ z k ≤ (k : ℝ) + 1 := by exact_mod_cast hzk
  have hz0 : (0 : ℝ) < 2 ^ z k := by positivity
  have hdiv : ((k / m k : ℕ) : ℝ) ≤ ((k : ℝ) + 1) / 2 ^ z k := by
    refine Nat.cast_div_le.trans ?_
    apply div_le_div₀ (by positivity) (by linarith) hz0
    unfold m; push_cast; linarith
  have h8 : (1 : ℝ) ≤ 8 ^ β := one_le_pow₀ (by norm_num)
  have hE1 : (1 : ℝ) ≤ ((k : ℝ) + 1) / 2 ^ z k := by rw [le_div_iff₀ hz0]; linarith
  have hw' : (w : ℝ) + 1 ≤ ((c : ℝ) + 1) * ((8 : ℝ) ^ β * (((k : ℝ) + 1) / 2 ^ z k)) := by
    have : (w : ℝ) ≤ c * Q k * ((k / m k : ℕ) : ℝ) := by exact_mod_cast hw
    have e1 : (c : ℝ) * Q k * ((k / m k : ℕ) : ℝ) ≤ c * ((8 : ℝ) ^ β * (((k : ℝ) + 1) / 2 ^ z k)) := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hc0
      exact mul_le_mul hQr hdiv (Nat.cast_nonneg _) (by positivity)
    have e2 : (1 : ℝ) ≤ (8 : ℝ) ^ β * (((k : ℝ) + 1) / 2 ^ z k) := by nlinarith
    nlinarith
  have hlog : logWidth w ≤ Real.log ((c : ℝ) + 1) + β * (3 * Real.log 2) + logWidth k -
      z k * Real.log 2 := by
    unfold logWidth
    refine (Real.log_le_log (by positivity) hw').trans (le_of_eq ?_)
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
    push_cast; ring
  have hzl := z_lower k
  rw [← ht] at hzl
  have hgt : (3 * a1 + D0) * t + Real.log ((c : ℝ) + 1) + Real.log 2 ≤ g * t ^ 2 := by
    have e1 := mul_le_mul_of_nonneg_right htg (show (0 : ℝ) ≤ t by linarith)
    have e2 : Real.log ((c : ℝ) + 1) + Real.log 2 ≤ (Real.log ((c : ℝ) + 1) + Real.log 2) * t := by
      have : 0 ≤ Real.log ((c : ℝ) + 1) + Real.log 2 := by linarith
      nlinarith
    have e3 : t ^ 2 = t * t := by ring
    have e4 : 0 ≤ Real.log 2 * t := mul_nonneg hℓ.le (by linarith)
    rw [e3]
    linarith
  have hb3 : (β : ℝ) * (3 * Real.log 2) ≤ 3 * (a1 * t) := by linarith
  rw [← ht2] at hlog hzl ⊢
  rw [hg] at hgt
  linarith

/-- Eventually `D0·⌊√u⌋ ≤ ⌊u/2⌋`, so `2z + 2·D0·⌊√u⌋ ≤ u`. -/
lemma z_upper : ∀ᶠ k : ℕ in atTop, 2 * z k + 2 * (D0 * Nat.sqrt (u k)) ≤ u k := by
  filter_upwards [eventually_ge_atTop (2 ^ ((2 * D0) * (2 * D0)))] with k hk
  have hu : (2 * D0) * (2 * D0) ≤ u k := Nat.le_log_of_pow_le (by norm_num) (by omega)
  have hs : 2 * D0 ≤ Nat.sqrt (u k) := Nat.le_sqrt.2 hu
  have hss : Nat.sqrt (u k) * Nat.sqrt (u k) ≤ u k := Nat.sqrt_le (u k)
  have h1 : Nat.sqrt (u k) * (2 * D0) ≤ Nat.sqrt (u k) * Nat.sqrt (u k) := Nat.mul_le_mul_left _ hs
  have h2 : 2 * (D0 * Nat.sqrt (u k)) ≤ u k := by
    have : 2 * (D0 * Nat.sqrt (u k)) = Nat.sqrt (u k) * (2 * D0) := by ring
    omega
  unfold z
  omega

/-- The ordinary bill: `K · m · 2^(D0·L) · poly^(c(d+1)) ≤ √(k+1)` eventually,
for every constant `K` and degree `c`. Since `⌊√u⌋ ≈ √(x/log 2)` while
`L ≤ θ·√x` with `θ = (axisLimit + log 3)/(2 log 3) < 1`, the factor
`2^(-D0·⌊√u⌋)` inside `m` pays `2^(D0·L)` with room to spare. -/
theorem ordinary_margin (K c : ℕ) :
    ∀ᶠ k : ℕ in atTop,
      (K : ℝ) * m k * (2 : ℝ) ^ (D0 * L k) * ((poly k : ℕ) : ℝ) ^ (c * (d k + 1)) ≤
        Real.sqrt ((k : ℝ) + 1) := by
  have hℓ := log2_pos
  have hN := log3_pos
  have hlt := axisLimit_lt_log3
  set a' := (axisLimit + Real.log 3) / 2 with ha'
  have ha'1 : axisLimit < a' := by linarith
  have ha'2 : a' < Real.log 3 := by linarith
  set η := 1 - a' / Real.log 3 with hη
  have hη0 : 0 < η := by
    have : a' / Real.log 3 < 1 := by rw [div_lt_one hN]; exact ha'2
    linarith
  have hD : (0 : ℝ) < D0 := by norm_num [D0]
  set δ := D0 * η * Real.log 2 / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  have hK0 : 0 ≤ Real.log ((K : ℝ) + 1) := Real.log_nonneg (by have : (0:ℝ) ≤ K := Nat.cast_nonneg _; linarith)
  filter_upwards [beta_bound ha'1, poly_small c hδ0, z_upper,
    eventually_ge_sqrt ((2 * Real.log ((K : ℝ) + 1) + (2 * D0 + 2) * Real.log 2) / (D0 * η * Real.log 2))]
    with k h1 h2 h3 h4
  set t := Real.sqrt (logWidth k) with ht
  have ht2 : t ^ 2 = logWidth k := Real.sq_sqrt (logWidth_nonneg k)
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have h4' : 2 * Real.log ((K : ℝ) + 1) + (2 * D0 + 2) * Real.log 2 ≤ D0 * η * Real.log 2 * t := by
    have := (div_le_iff₀ (by positivity)).1 h4
    linarith
  -- `L ≤ (1 - η) t`
  have hLN : (L k : ℝ) * Real.log 3 ≤ beta k * Real.log 2 := oddL_mul_log_le _
  have hLt : (L k : ℝ) ≤ (1 - η) * t := by
    rw [hη, sub_sub_cancel, div_mul_eq_mul_div, le_div_iff₀ hN]; linarith
  -- `z ≤ u/2 - D0·⌊√u⌋` and `t < ⌊√u⌋ + 1`
  have hz : 2 * (z k : ℝ) + 2 * (D0 * Nat.sqrt (u k)) ≤ u k := by exact_mod_cast h3
  have hs := sqrt_lt_sqrtu k
  rw [← ht] at hs
  have hu := u_mul_log2_le k
  have hzl : 2 * (z k : ℝ) * Real.log 2 ≤ logWidth k - 2 * D0 * (t - 1) * Real.log 2 := by
    have e : 2 * (z k : ℝ) * Real.log 2 ≤ ((u k : ℝ) - 2 * (D0 * Nat.sqrt (u k))) * Real.log 2 :=
      mul_le_mul_of_nonneg_right (by linarith) hℓ.le
    have e2 : (D0 : ℝ) * (t - 1) ≤ D0 * Nat.sqrt (u k) :=
      mul_le_mul_of_nonneg_left (by linarith) hD.le
    nlinarith
  -- the exponential form
  set n := c * (d k + 1)
  set P : ℝ := ((poly k : ℕ) : ℝ)
  have hP0 : 0 < P := by have := poly_pos k; positivity
  have hm : (m k : ℝ) ≤ (2 : ℝ) ^ (z k + 1) := by
    have : m k ≤ 2 ^ (z k + 1) := by
      unfold m; rw [pow_succ]; have := Nat.one_le_two_pow (n := z k); omega
    exact_mod_cast this
  have e2 : (2 : ℝ) ^ (z k + 1) = Real.exp (((z k : ℝ) + 1) * Real.log 2) := by
    rw [show ((z k : ℝ) + 1) * Real.log 2 = ((z k + 1 : ℕ) : ℝ) * Real.log 2 by push_cast; ring,
      Real.exp_nat_mul, Real.exp_log (by norm_num)]
  have e3 : (2 : ℝ) ^ (D0 * L k) = Real.exp (((D0 : ℝ) * L k) * Real.log 2) := by
    rw [show ((D0 : ℝ) * L k) * Real.log 2 = ((D0 * L k : ℕ) : ℝ) * Real.log 2 by push_cast; ring,
      Real.exp_nat_mul, Real.exp_log (by norm_num)]
  have e4 : P ^ n = Real.exp ((n : ℝ) * Real.log P) := natpow_eq_exp _ _ (poly_pos k)
  have e1 : (K : ℝ) + 1 = Real.exp (Real.log ((K : ℝ) + 1)) := (Real.exp_log (by positivity)).symm
  have esq : Real.sqrt ((k : ℝ) + 1) = Real.exp (logWidth k / 2) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by positivity)]
    unfold logWidth; ring_nf
  have hKle : (K : ℝ) ≤ (K : ℝ) + 1 := by linarith
  calc (K : ℝ) * m k * (2 : ℝ) ^ (D0 * L k) * P ^ n
      ≤ ((K : ℝ) + 1) * (2 : ℝ) ^ (z k + 1) * (2 : ℝ) ^ (D0 * L k) * P ^ n := by
        gcongr
    _ = Real.exp (Real.log ((K : ℝ) + 1) + ((z k : ℝ) + 1) * Real.log 2 +
          ((D0 : ℝ) * L k) * Real.log 2 + (n : ℝ) * Real.log P) := by
        rw [e2, e3, e4, Real.exp_add, Real.exp_add, Real.exp_add, ← e1]
    _ ≤ Real.exp (logWidth k / 2) := by
        rw [Real.exp_le_exp]
        have hDL : ((D0 : ℝ) * L k) * Real.log 2 ≤ D0 * ((1 - η) * t) * Real.log 2 := by
          apply mul_le_mul_of_nonneg_right _ hℓ.le
          exact mul_le_mul_of_nonneg_left hLt hD.le
        have h2' : (n : ℝ) * Real.log P ≤ δ * t := by simpa [n, P] using h2
        rw [hδ] at h2'
        nlinarith
    _ = Real.sqrt ((k : ℝ) + 1) := esq.symm

/-- The ordinary margin against the envelope: any `s ≥ 0`. -/
theorem ordinary_margin_env (K c : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    ∀ᶠ k : ℕ in atTop,
      (K : ℝ) * m k * (2 : ℝ) ^ (D0 * L k) * ((poly k : ℕ) : ℝ) ^ (c * (d k + 1)) ≤
        Real.sqrt ((k : ℝ) + 1) * squareRootEnvelope s k := by
  filter_upwards [ordinary_margin K c] with k hk
  have h1 : 1 ≤ squareRootEnvelope s k := by
    unfold squareRootEnvelope
    exact Real.one_le_exp (mul_nonneg hs (Real.sqrt_nonneg _))
  have h0 : 0 ≤ Real.sqrt ((k : ℝ) + 1) := Real.sqrt_nonneg _
  nlinarith

/-! ## Size facts -/

theorem eight_pow_le (k : ℕ) : 8 ^ beta k ≤ 729 * 64 ^ L k := by
  have h1 : 2 ^ beta k < 3 ^ (L k + 2) := two_pow_lt_three_pow (beta k)
  have h3 : (2 ^ beta k) ^ 3 ≤ (3 ^ (L k + 2)) ^ 3 := Nat.pow_le_pow_left h1.le 3
  have e1 : (2 ^ beta k) ^ 3 = 8 ^ beta k := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have e2 : (3 ^ (L k + 2)) ^ 3 = 27 ^ L k * 729 := by
    rw [← pow_mul, show (L k + 2) * 3 = 3 * L k + 6 by ring, pow_add, pow_mul]; norm_num
  have h27 : 27 ^ L k ≤ 64 ^ L k := Nat.pow_le_pow_left (by norm_num) _
  rw [e1, e2] at h3
  omega

theorem two_pow_z_sq_le (k : ℕ) : 2 ^ z k * 2 ^ z k ≤ k + 1 := by
  rw [← pow_add]
  exact (Nat.pow_le_pow_right (by norm_num) (show z k + z k ≤ u k by have := two_z_le k; omega)).trans
    (Nat.pow_log_le_self 2 (by omega))

/-- `m ≤ 2√(k+1)`. -/
theorem m_le_sqrt (k : ℕ) : (m k : ℝ) ≤ 2 * Real.sqrt ((k : ℝ) + 1) := by
  have h1 : ((2 ^ z k * 2 ^ z k : ℕ) : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast two_pow_z_sq_le k
  have h2 : (2 : ℝ) ^ z k ≤ Real.sqrt ((k : ℝ) + 1) := by
    apply Real.le_sqrt_of_sq_le; push_cast at h1; nlinarith
  have h3 : (1 : ℝ) ≤ 2 ^ z k := one_le_pow₀ (by norm_num)
  unfold m; push_cast; linarith

theorem L_odd_eventually : ∀ᶠ k : ℕ in atTop, Odd (L k) ∧ 1 ≤ L k :=
  Filter.Eventually.of_forall fun k => ⟨oddL_odd _ (beta_feasible k).1, (beta_feasible k).1⟩

theorem m_odd (k : ℕ) (hz : 1 ≤ z k) : Odd (m k) := by
  unfold m
  have : Even (2 ^ z k) := (Nat.even_pow' (by omega)).2 even_two
  exact this.add_one

theorem z_tendsto : Tendsto z atTop atTop := by
  rw [Filter.tendsto_atTop_atTop]
  intro b
  set n := 2 * D0 + 2 * b + 2 with hn
  refine ⟨2 ^ (n * n), fun k hk => ?_⟩
  have hu : n * n ≤ u k := Nat.le_log_of_pow_le (by norm_num) (by omega)
  set s := Nat.sqrt (u k) with hs
  have h1 : n ≤ s := Nat.le_sqrt.2 hu
  have hss : s * s ≤ u k := Nat.sqrt_le (u k)
  have h2 : s * n ≤ s * s := Nat.mul_le_mul_left _ h1
  have h3 : b ≤ b * s := Nat.le_mul_of_pos_right b (by omega)
  have e : s * n = 2 * (D0 * s) + 2 * (b * s) + 2 * s := by rw [hn]; ring
  unfold z
  rw [← hs]
  omega

theorem eventually_z (n : ℕ) : ∀ᶠ k : ℕ in atTop, n ≤ z k :=
  z_tendsto.eventually_ge_atTop n

end Cube.Policy


