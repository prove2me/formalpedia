-- Prove2me | Definitions.hex_56.hex_db.Def_DVCounting
-- name    : DVCounting
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-13T02:32:34.868565+00:00
-- url     : https://prove2.me/theorems/56db0ecb-95b9-5117-9af1-08fd1333960e
-- title:
--   Branch counts and disjoint minors
-- statement:
--   A measured choice increments either of two counts or leaves them fixed. The possible counts after a block are exactly the pairs whose sum is at most its length. The accompanying rank estimates count configurations with two disjoint minors and bound their contribution to moments.
-- source:
--   Jinzhao Wang, Arbitrarily delayed violations of additivity of classical capacity, manuscript (12 December 2026), Theorem 1, p. 2. Lean support for the proof. Source modules include Delayed.Proof.Achievable, Delayed.Proof.BranchBounds, Delayed.Proof.BranchCounts, Delayed.Proof.BranchSize.

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Ring.Parity
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Real.Archimedean
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

section

/- Delayed.Proof.Achievable -/
/-!
# Achievable values at two block lengths

The set `A j` contains the values realized with `j + 1` uses. Concatenating
blocks adds their values. The proof constructs witnesses at every required
length without assuming compactness or attainment of infima.
-/

namespace Delayed.Proof

/-- A one-use value that is optimal at length `N` is optimal through `N`.
A saving of `2 * g` per use at length `n` gives a strict saving of more
than `g` per use at every length from `n` onward. -/
theorem achievable_two_lengths (A : ℕ → Set ℝ) {N n : ℕ} {t g : ℝ}
    (hN : 0 < N) (hn : 0 < n) (hg : 0 < g)
    (hadd : ∀ i j : ℕ, ∀ x ∈ A i, ∀ y ∈ A j, x + y ∈ A (i + j + 1))
    (ht : t ∈ A 0)
    (hs : ∀ x ∈ A (N - 1), (N : ℝ) * t ≤ x)
    (hl : ∃ x ∈ A (n - 1), x ≤ (n : ℝ) * t - 2 * g * n) :
    (∀ j : ℕ, j + 1 ≤ N → IsLeast (A j) (((j + 1 : ℕ) : ℝ) * t)) ∧
    (∀ j : ℕ, n ≤ j + 1 → ∃ x ∈ A j, x < ((j + 1 : ℕ) : ℝ) * (t - g)) := by
  have pad (j : ℕ) (x : ℝ) (hx : x ∈ A j) (d : ℕ) :
      x + (d : ℝ) * t ∈ A (j + d) := by
    induction d with
    | zero => simpa only [Nat.cast_zero, zero_mul, add_zero, Nat.add_zero] using hx
    | succ d ih =>
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc x]
      exact hadd (j + d) 0 _ ih _ ht
  constructor
  · intro j hj
    constructor
    · rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
      simpa only [Nat.zero_add] using pad 0 t ht j
    · intro x hx
      have hj' : j ≤ N - 1 := by omega
      have h := pad j x hx (N - 1 - j)
      rw [Nat.add_sub_of_le hj'] at h
      have hbound := hs _ h
      rw [Nat.cast_sub hj', Nat.cast_sub hN, Nat.cast_one] at hbound
      rw [Nat.cast_add, Nat.cast_one]
      linarith only [hbound]
  · obtain ⟨x, hx, hsave⟩ := hl
    intro j hj
    induction j using Nat.strong_induction_on with
    | h j ih =>
      by_cases hsmall : j + 1 < 2 * n
      · -- One good block suffices even after padding the remainder.
        have h := pad (n - 1) x hx (j + 1 - n)
        rw [show n - 1 + (j + 1 - n) = j by omega] at h
        refine ⟨_, h, ?_⟩
        rw [Nat.cast_sub hj]
        have hk : ((j + 1 : ℕ) : ℝ) < 2 * n := by exact_mod_cast hsmall
        linarith only [hsave, mul_lt_mul_of_pos_left hk hg]
      · obtain ⟨y, hy, hrest⟩ := ih (j - n) (by omega) (by omega)
        have h := hadd (n - 1) (j - n) x hx y hy
        rw [show n - 1 + (j - n) + 1 = j by omega] at h
        refine ⟨_, h, ?_⟩
        have hsplit : ((j + 1 : ℕ) : ℝ) = (n : ℝ) + ((j - n + 1 : ℕ) : ℝ) := by
          exact_mod_cast (show j + 1 = n + (j - n + 1) by omega)
        rw [hsplit]
        linarith only [hsave, hrest, mul_pos hg (Nat.cast_pos.mpr hn)]

end Delayed.Proof

end

section

/- Delayed.Proof.BranchBounds -/
/-!
# Integer entropy targets for the delayed branches

Write the long block length as `L + 1`. A short string with `i` uses of the second
branch and `j` of the third then satisfies `i + j + Δ ≤ L + 1`. The entropy targets
are signed integers since either branch can need more padding than the first.
-/

namespace Delayed.Proof

/-- Entropy target for one copy of the second branch. -/
noncomputable def branchX (U m p : ℝ) : ℤ := ⌊U + m / (2 * p)⌋

/-- Entropy target for the third branch, which uses `L` copies at a time. -/
noncomputable def branchY (U V : ℝ) (L g : ℕ) (x : ℤ) : ℤ :=
  ⌈(L : ℝ) * (U + V)⌉ - (L : ℤ) * x + 2 * (g : ℤ) * (L + 1)

/-- A string without a third branch cannot save any entropy under the pure bound. -/
theorem branch_pure_bound (U m p : ℝ) (i : ℕ) :
    i * (branchX U m p : ℝ) ≤ i * (U + m / (2 * p)) :=
  mul_le_mul_of_nonneg_left (Int.floor_le _) (Nat.cast_nonneg i)

/-- The long string saves at least the required amount, with less than one bit of
rounding error. The cancellation works for every choice of the first target `x`. -/
theorem branch_long_bounds (U V : ℝ) (L g : ℕ) (x : ℤ) :
    let saving := L * (x : ℝ) + branchY U V L g x - L * (U + V)
    2 * (g : ℝ) * (L + 1) ≤ saving ∧ saving < 2 * (g : ℝ) * (L + 1) + 1 := by
  dsimp only [branchY]
  push_cast
  constructor
  · linarith only [Int.le_ceil ((L : ℝ) * (U + V))]
  · linarith only [Int.ceil_lt_add_one ((L : ℝ) * (U + V))]

/-- Rounding down consumes at most half the available surplus. -/
theorem branchX_sub_ge (U : ℝ) {m p : ℝ} (hm : 1 ≤ m / (4 * p)) :
    m / (4 * p) ≤ (branchX U m p : ℝ) - U := by
  have h : m / (2 * p) = 2 * (m / (4 * p)) := by
    rw [show 4 * p = 2 * p * 2 by ring, ← div_div]
    ring
  unfold branchX
  linarith only [hm, h, Int.lt_floor_add_one (U + m / (2 * p))]

/-- If the third branch occurs in a short string, the mixed entropy lower bound
strictly exceeds the sum of its targets. The width condition alone suffices here. -/
theorem branch_mixed_bound (U V : ℝ) {m p e : ℝ} {L g Δ i j : ℕ}
    (hp : 0 < p) (he : 0 ≤ e) (hg : 0 < g) (hΔ : 0 < Δ)
    (hm : 16 * p * (g + e) * (L + 1) / Δ ≤ m)
    (hj : 0 < j) (hlen : i + j + Δ ≤ L + 1) :
    let x := branchX U m p
    let y := branchY U V L g x
    i * (x : ℝ) + j * (y : ℝ) < i * U + j * L * V - (i + j * L) * e := by
  intro x y
  have hΔ' : (0 : ℝ) < Δ := Nat.cast_pos.mpr hΔ
  have hg' : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  have hwidth : 4 * (g + e) * (L + 1) ≤ m / (4 * p) * Δ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith only [hp] : 0 < 4 * p)]
    linarith only [(div_le_iff₀ hΔ').mp hm]
  have hi : (i : ℝ) + Δ ≤ L := by exact_mod_cast (show i + Δ ≤ L by omega)
  have hround : 1 ≤ m / (4 * p) := by
    apply le_of_mul_le_mul_right _ hΔ'
    refine le_trans ?_ hwidth
    have h := le_mul_of_one_le_left (show 0 ≤ (L : ℝ) + 1 by linarith only [hL])
      (show 1 ≤ 4 * (g + e) by linarith only [hg', he])
    linarith only [h, hi, Nat.cast_nonneg (α := ℝ) i]
  have hj' : (0 : ℝ) < j := Nat.cast_pos.mpr hj
  have hj₁ : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hcount : (j : ℝ) * Δ ≤ j * L - i := by
    linarith only [mul_le_mul_of_nonneg_left hi hj'.le,
      le_mul_of_one_le_left (Nat.cast_nonneg (α := ℝ) i) hj₁]
  have hsurplus := mul_le_mul hcount (branchX_sub_ge U hround)
    (zero_le_one.trans hround) ((mul_pos hj' hΔ').le.trans hcount)
  have hcost := mul_le_mul_of_nonneg_right
    (show (i : ℝ) + j * L ≤ 2 * j * L by linarith only [hcount, mul_pos hj' hΔ']) he
  have hy := mul_le_mul_of_nonneg_left (branch_long_bounds U V L g x).2.le hj'.le
  suffices h : i * (x : ℝ) + j * (y : ℝ) - (i * U + j * L * V - (i + j * L) * e) < 0 from
    sub_neg.mp h
  calc
    _ ≤ j * (2 * g * ((L : ℝ) + 1) + 1 + 2 * L * e - m / (4 * p) * Δ) := by
      linarith only [hy, hsurplus, hcost]
    _ < 0 := by
      apply mul_neg_of_pos_of_neg hj'
      linarith only [hwidth, mul_nonneg (zero_le_one.trans hg') hL, hg', he,
        mul_nonneg hL he]

end Delayed.Proof

end

section

/- Delayed.Proof.BranchCounts -/
/-!
# Counting measured choices

At each step a branch can leave the counts unchanged or increase
one of them. The first possibility includes the entire slack in the
length constraint.
-/

set_option autoImplicit false
namespace Delayed.Proof

theorem branch_counts (B : ℕ → ℕ → ℕ → Prop)
    (h : ∀ k i j, B (k + 1) i j ↔ B k i j ∧ B k (i + 1) j ∧ B k i (j + 1))
    (N : ℕ) : B N 0 0 ↔ ∀ i j, i + j ≤ N → B 0 i j := by
  have aux (n i j : ℕ) :
      B n i j ↔ ∀ a b, i ≤ a → j ≤ b → a + b ≤ n + i + j → B 0 a b := by
    induction n generalizing i j with
    | zero =>
      constructor
      · intro hb a b ha hb' hab
        obtain rfl : i = a := by omega
        obtain rfl : j = b := by omega
        exact hb
      · exact fun hall => hall i j le_rfl le_rfl (by omega)
    | succ n ih =>
      rw [h, ih i j, ih (i+1) j, ih i (j+1)]
      constructor
      · rintro ⟨h₀, h₁, h₂⟩ a b ha hb hab
        by_cases hi : i < a
        · exact h₁ a b hi hb (by omega)
        by_cases hj : j < b
        · exact h₂ a b ha hj (by omega)
        exact h₀ a b ha hb (by omega)
      · intro hall
        exact ⟨fun a b ha hb hab => hall a b ha hb (by omega),
          fun a b ha hb hab => hall a b (by omega) hb (by omega),
          fun a b ha hb hab => hall a b ha (by omega) (by omega)⟩
  simpa using aux N 0 0

end Delayed.Proof

end

section

/- Delayed.Proof.BranchSize -/
/-!
# Register sizes for the three branches

The input is a direct sum. On the output side the three padded spaces
need only fit separately into the common register.
-/

namespace Delayed.Proof

/-- A single qubit count bounds the input sum and all three output dimensions. -/
theorem branch_size (n L t a b B₁ B₂ D₁ D₂ : ℕ) (hL : 0 < L)
    (hB₁ : B₁ ≤ 2 ^ n) (hB₂ : B₂ ≤ 2 ^ n) (hD₁ : D₁ ≤ 2 ^ n) (hD₂ : D₂ ≤ 2 ^ n) :
    let u := n * L + max t (max a b) + 2
    1 + (B₁ + B₂ ^ L) ≤ 2 ^ u ∧ 2 ^ t ≤ 2 ^ u ∧
      2 ^ a * D₁ ≤ 2 ^ u ∧ 2 ^ b * D₂ ^ L ≤ 2 ^ u := by
  intro u
  have single {d : ℕ} (hd : d ≤ 2 ^ n) : d ≤ 2 ^ (n * L) :=
    hd.trans (Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right n hL))
  have block {d : ℕ} (hd : d ≤ 2 ^ n) : d ^ L ≤ 2 ^ (n * L) := by
    rw [Nat.pow_mul]
    exact Nat.pow_le_pow_left hd L
  have padded {p d : ℕ} (hp : p ≤ max t (max a b)) (hd : d ≤ 2 ^ (n * L)) :
      2 ^ p * d ≤ 2 ^ u := by
    refine (Nat.mul_le_mul_left _ hd).trans ?_
    rw [← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) (by unfold u; omega)
  refine ⟨?_, Nat.pow_le_pow_right (by decide) (by unfold u; omega),
    padded (by omega) (single hD₁), padded (by omega) (block hD₂)⟩
  have h₁ := single hB₁
  have h₂ := block hB₂
  have hpos : 0 < (2 : ℕ) ^ (n * L) := Nat.pow_pos (by decide)
  refine le_trans (b := 2 ^ (n * L + 2)) ?_ (Nat.pow_le_pow_right (by decide) (by unfold u; omega))
  rw [Nat.pow_add]
  change 1 + (B₁ + B₂ ^ L) ≤ 2 ^ (n * L) * 4
  omega

/-- Convert signed entropy targets into nonnegative padding lengths. -/
theorem branch_padding (x y : ℤ) :
    let t := (max x y).toNat
    let a := ((t : ℤ) - x).toNat
    let b := ((t : ℤ) - y).toNat
    (t : ℝ) - a = x ∧ (t : ℝ) - b = y ∧ max t (max a b) ≤ x.natAbs + y.natAbs := by
  intro t a b
  have hx : (t : ℤ) - a = x := by unfold a t; omega
  have hy : (t : ℤ) - b = y := by unfold b t; omega
  refine ⟨by exact_mod_cast hx, by exact_mod_cast hy, ?_⟩
  unfold t at *
  omega

end Delayed.Proof

end

section

/- Delayed.Proof.TargetSize -/
/-!
# Size of the signed entropy targets

The first target differs from `U` by at most one width. This same
error controls the second target because its leading term is
`L * (U + V - x)`.
-/

namespace Delayed.Proof

theorem target_size (U V : ℝ) (L g m p C : ℕ)
    (hp : 0 < p) (hm : 0 < m) (hg : g ≤ m)
    (hU : |U| ≤ (C : ℝ) * m) (hV : |V| ≤ (C : ℝ) * m) :
    let x := branchX U m p
    let y := branchY U V L g x
    x.natAbs + y.natAbs ≤ (4 * C + 8) * m * (L + 1) := by
  intro x y
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hL : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  have hδ : |(x : ℝ) - U| ≤ m := by
    have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
    have hd : 1 ≤ 2 * (p : ℝ) := by linarith only [hp']
    have h₀ := div_nonneg (Nat.cast_nonneg (α := ℝ) m) (zero_le_one.trans hd)
    have h₁ := div_le_self (Nat.cast_nonneg (α := ℝ) m) hd
    unfold x branchX
    exact abs_le.mpr ⟨by linarith only [Int.lt_floor_add_one (U + m / (2 * (p : ℝ))), h₀, hm'],
      by linarith only [Int.floor_le (U + m / (2 * (p : ℝ))), h₁]⟩
  have hx : |(x : ℝ)| ≤ ((C : ℝ) + 1) * m := by
    apply abs_le.mpr
    constructor <;> linarith only [abs_le.mp hδ, abs_le.mp hU]
  have hbase : |(L : ℝ) * (U + V - x)| ≤ (L : ℝ) * (((C : ℝ) + 1) * m) := by
    rw [abs_mul, abs_of_nonneg hL]
    apply mul_le_mul_of_nonneg_left _ hL
    apply abs_le.mpr
    constructor <;> linarith only [abs_le.mp hδ, abs_le.mp hV]
  have hpos : 1 ≤ (L : ℝ) + 1 := by linarith only [hL]
  have hsize := one_le_mul_of_one_le_of_one_le hm' hpos
  have hcost := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hg)
    (zero_le_one.trans hpos)
  have hsave := branch_long_bounds U V L g x
  have hy : |(y : ℝ)| ≤ (L : ℝ) * (((C : ℝ) + 1) * m) + 3 * m * (L + 1 : ℝ) := by
    unfold y
    apply abs_le.mpr
    constructor
    · linarith only [(abs_le.mp hbase).1, hsave.1, hsize,
        mul_nonneg (Nat.cast_nonneg (α := ℝ) g) (zero_le_one.trans hpos)]
    · linarith only [(abs_le.mp hbase).2, hsave.2, hcost, hsize]
  suffices h : x.natAbs + y.natAbs ≤ (C + 4) * m * (L + 1) from
    h.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))
  apply (Nat.cast_le (α := ℝ)).mp
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, Nat.cast_natAbs,
    Int.cast_abs]
  linarith only [hx, hy]

end Delayed.Proof

end

section

/- Delayed.Proof.Rounding -/
/-!
# Register sizes for the mixed-unitary extension

Round the data and environment dimensions up to powers of two. The two
label registers each have the same size as the rounded data register.
-/

namespace Delayed.Proof

/-- A channel with at most `n` qubits on either side needs at most `5*n+4`
qubits after the extension. -/
theorem qubit_rounding (b d n : ℕ) (_hb : 0 < b) (_hd : 0 < d)
    (hb : b ≤ 2 ^ n) (hd : d ≤ 2 ^ n) :
    let x := Nat.clog 2 (2 * d)
    let y := Nat.clog 2 (b * 2 ^ x)
    2 * d ≤ 2 ^ x ∧ b * 2 ^ x ≤ 2 ^ y ∧ 3 * x + y ≤ 5 * n + 4 := by
  intro x y
  refine ⟨Nat.le_pow_clog (by decide) _, Nat.le_pow_clog (by decide) _, ?_⟩
  have hx : x ≤ n + 1 := by
    apply Nat.clog_le_of_le_pow
    rw [Nat.pow_succ, Nat.mul_comm (2 ^ n)]
    exact Nat.mul_le_mul_left 2 hd
  have hy : y ≤ n + x := by
    apply Nat.clog_le_of_le_pow
    rw [Nat.pow_add]
    exact Nat.mul_le_mul_right _ hb
  omega

/-- The register order is label, environment, data. -/
theorem extension_card (x y : ℕ) :
    (2 : ℕ) ^ (3 * x + y) = (2 ^ x * 2 ^ x) * (2 ^ y * 2 ^ x) := by
  rw [← Nat.pow_add, ← Nat.pow_add, ← Nat.pow_add]
  exact congrArg (fun z : ℕ => 2 ^ z) (by omega)

end Delayed.Proof

end

section

/- Delayed.Proof.TotalSize -/
/-!
# Total qubit count

Combine the width and padding estimates with the dimension bound for
the square extension. Multiplying by the delay avoids rounding a quotient.
-/

namespace Delayed.Proof

/-- The width condition alone implies that the width covers the requested gain. -/
theorem g_le_width (p e g N Δ m : ℕ) (hp : 0 < p) (hΔ : 0 < Δ)
    (hw : 16 * (p : ℝ) * (g + (e : ℝ)) * ((N : ℝ) + Δ) / Δ ≤ (m : ℝ)) :
    g ≤ m := by
  have hw' : 16 * p * (g + e) * (N + Δ) ≤ m * Δ := by
    exact_mod_cast (div_le_iff₀ (Nat.cast_pos.mpr hΔ : (0 : ℝ) < Δ)).mp hw
  have hg : g ≤ 16 * p * (g + e) :=
    (Nat.le_add_right g e).trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) hp))
  exact Nat.le_of_mul_le_mul_right ((Nat.mul_le_mul hg (Nat.le_add_left Δ N)).trans hw') hΔ

/-- The absolute size constant for the two square channels is `(25*C+54)*K`. -/
theorem total_size (C K m N g Δ L t a b x y : ℕ) (hN : 0 < N) (hg : 0 < g)
    (hΔ : 0 < Δ) (hm : 0 < m) (hL : N + Δ = L + 1)
    (hw : m * Δ ≤ K * g * (N + Δ))
    (hp : max t (max a b) ≤ (4*C + 8) * m * (L + 1))
    (hs : 3*x + y ≤ 5 * (C*m*L + max t (max a b) + 2) + 4) :
    (3*x + y) * Δ ≤ ((25*C + 54) * K) * g * (N + Δ)^2 := by
  have hsize : 3*x + y ≤ (25*C + 40) * m * (N + Δ) + 14 := by
    have hcm := Nat.mul_le_mul_left (C*m) (Nat.le_succ L)
    calc
      _ ≤ _ := hs
      _ ≤ 5 * (C*m*(L+1) + (4*C+8)*m*(L+1) + 2) + 4 :=
        Nat.add_le_add_right
          (Nat.mul_le_mul_left 5 (Nat.add_le_add_right (Nat.add_le_add hcm hp) 2)) 4
      _ = _ := by rw [hL]; ring
  -- Bound the additive overhead separately.
  have hK : 0 < K := by
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz, zero_mul, zero_mul] at hw
    exact (Nat.mul_pos hm hΔ).not_ge hw
  have hd : Δ ≤ K * g * (N + Δ)^2 := by
    rw [pow_two]
    exact (Nat.le_add_left Δ N).trans
      ((Nat.le_mul_of_pos_right _ (Nat.add_pos_left hN Δ)).trans
        (Nat.le_mul_of_pos_left _ (Nat.mul_pos hK hg)))
  calc
    _ ≤ ((25*C + 40) * m * (N + Δ) + 14) * Δ := Nat.mul_le_mul_right _ hsize
    _ = (25*C + 40) * (m*Δ) * (N + Δ) + 14 * Δ := by ring
    _ ≤ (25*C + 40) * (K*g*(N + Δ)) * (N + Δ) + 14 * (K*g*(N + Δ)^2) :=
      Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hw))
        (Nat.mul_le_mul_left 14 hd)
    _ = _ := by ring

end Delayed.Proof

end

section

/- Delayed.Proof.Width -/
/-!
# An even width for the delayed branches

Adding one to the integer quotient covers the remainder. Multiplication
by the delay then bounds the quotient term by its original numerator.
-/

namespace Delayed.Proof

theorem width_bounds (p e N g Δ : ℕ) (_hp : 0 < p) (_hN : 0 < N)
    (hg : 0 < g) (hΔ : 0 < Δ) :
    let m := 2 * (p ^ 16 + (16 * p * (g + e) * (N + Δ)) / Δ + 1)
    Even m ∧ p ^ 16 ≤ m ∧
      16 * (p : ℝ) * (g + (e : ℝ)) * ((N : ℝ) + Δ) / Δ ≤ (m : ℝ) ∧
      m * Δ ≤ (2 * (p ^ 16 + 16 * p * (1 + e) + 1)) * g * (N + Δ) := by
  intro m
  let A := 16 * p * (g + e) * (N + Δ)
  have hm : p ^ 16 + A / Δ + 1 ≤ m := Nat.le_mul_of_pos_left _ (by decide : 0 < 2)
  refine ⟨even_two_mul _, (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans hm), ?_, ?_⟩
  · have hA : A ≤ m * Δ := by
      rw [Nat.mul_comm]
      exact (Nat.lt_mul_div_succ A hΔ).le.trans
        (Nat.mul_le_mul_left Δ ((Nat.add_le_add_right (Nat.le_add_left _ _) 1).trans hm))
    apply (div_le_iff₀ (Nat.cast_pos.mpr hΔ : (0 : ℝ) < Δ)).mpr
    simpa only [A, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] using
      (Nat.cast_le (α := ℝ)).mpr hA
  · have hd : Δ ≤ g * (N + Δ) :=
      (Nat.le_add_left Δ N).trans (Nat.le_mul_of_pos_left _ hg)
    have he : g + e ≤ (1 + e) * g := by
      rw [Nat.add_mul, Nat.one_mul]
      exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hg) _
    have hA : A ≤ 16 * p * (1 + e) * (g * (N + Δ)) := by
      rw [← Nat.mul_assoc _ g _, Nat.mul_assoc (16 * p) (1 + e) g]
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ he)
    unfold m
    rw [Nat.mul_assoc 2 _ Δ, Nat.mul_assoc (2 * _) g _, Nat.mul_assoc 2 _ (g * _)]
    apply Nat.mul_le_mul_left
    rw [Nat.add_mul _ 1 Δ, Nat.add_mul _ 1 (g * _), Nat.add_mul (p ^ 16) _ Δ,
      Nat.add_mul (p ^ 16) _ (g * _), Nat.one_mul, Nat.one_mul]
    exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ hd)
      ((Nat.div_mul_le_self A Δ).trans hA)) hd

end Delayed.Proof

end

section

/- Delayed.Proof.DoubleMinor -/
/-!
# Two disjoint minors and a common row correction

Choose as many rows as possible admitting two disjoint sets of pivot
columns. Modulo the selected rows and those coordinate vectors, each
row has a representative supported on at most one coordinate.
-/

open scoped Matrix

namespace Delayed.Proof

variable {K : Type*} [Field K] {k : ℕ}

private def minorRows (A : Matrix (Fin k) (Fin k) K) (S : Finset (Fin k)) :=
  Submodule.span K (Set.range fun i : S => A i.val)

private theorem minorRows_mem (A : Matrix (Fin k) (Fin k) K) {S : Finset (Fin k)}
    {i : Fin k} (hi : i ∈ S) : A i ∈ minorRows A S :=
  Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩

/-- Linear combinations of the rows in S can interpolate arbitrary data on B. -/
private def fills (A : Matrix (Fin k) (Fin k) K) (S B : Finset (Fin k)) : Prop :=
  ∀ x : Fin k → K, ∃ y ∈ minorRows A S, ∀ j ∈ B, y j = x j

private theorem fills_bijective {A : Matrix (Fin k) (Fin k) K} {S B : Finset (Fin k)}
    (hcard : B.card = S.card) (h : fills A S B) :
    Function.Bijective (A.submatrix (fun i : S => i.val) (fun j : B => j.val)).mulVec := by
  let M := A.submatrix (fun i : S => i.val) (fun j : B => j.val)
  have hinj : Function.Injective M.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Matrix.ker_mulVecLin_eq_bot_iff]
    intro x hx
    let f : (Fin k → K) →ₗ[K] K :=
      { toFun := fun v => (fun j : B => v j.val) ⬝ᵥ x
        map_add' := fun u v => add_dotProduct (fun j : B => u j.val) (fun j : B => v j.val) x
        map_smul' := fun c v => smul_dotProduct c (fun j : B => v j.val) x }
    have hz : minorRows A S ≤ LinearMap.ker f := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact congrFun hx i
    funext j
    obtain ⟨v, hv, he⟩ := h (Pi.single j.val 1)
    have hv' : (fun i : B => v i.val) = Pi.single j 1 := by
      funext i
      rw [he _ i.property]
      simp only [Pi.single_apply, Subtype.ext_iff]
    have heq : (fun i : B => v i.val) ⬝ᵥ x = 0 := hz hv
    rwa [hv', single_one_dotProduct] at heq
  have hd : Module.finrank K (B → K) = Module.finrank K (S → K) := by
    simp only [Module.finrank_pi, Fintype.card_coe, hcard]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hinj⟩

private theorem supported_mem {U : Finset (Fin k)} {L : Submodule K (Fin k → K)}
    (hU : ∀ j ∈ U, Pi.single j 1 ∈ L) (v : Fin k → K) (hv : ∀ j ∉ U, v j = 0) :
    v ∈ L := by
  have eq : v = ∑ j : Fin k, v j • (Pi.single j 1 : Fin k → K) := by
    funext i
    simp [Finset.sum_apply, Pi.single_apply, mul_ite]
  rw [eq]
  apply L.sum_mem
  intro j _
  by_cases hj : j ∈ U
  · exact L.smul_mem _ (hU j hj)
  · rw [hv j hj, zero_smul]
    exact L.zero_mem

/-- A row without a one-coordinate representative extends the minor
using a fresh column, even if we forbid one further position. -/
private theorem extend_minor {A : Matrix (Fin k) (Fin k) K} {S B U : Finset (Fin k)}
    {L : Submodule K (Fin k → K)} {i : Fin k} (h : fills A S B)
    (hS : minorRows A S ≤ L) (hU : ∀ j ∈ U, Pi.single j 1 ∈ L)
    (hi : ∀ (j : Fin k) (c : K), A i - c • Pi.single j 1 ∉ L) (e : Fin k) :
    ∃ j ∉ U, j ≠ e ∧ fills A (insert i S) (insert j B) := by
  obtain ⟨y, hy, hyB⟩ := h (A i)
  let z := A i - y
  have fresh : ∃ j ∉ U, j ≠ e ∧ z j ≠ 0 := by
    by_contra! hn
    apply hi e (z e)
    have hz : z - z e • Pi.single e 1 ∈ L := by
      apply supported_mem hU
      intro j hj
      by_cases hje : j = e
      · subst j
        simp
      · simp [hje, hn j hj hje]
    rw [← sub_add_cancel (A i) y, add_sub_right_comm]
    exact L.add_mem hz (hS hy)
  obtain ⟨j, hj, hje, hzj⟩ := fresh
  refine ⟨j, hj, hje, ?_⟩
  let T := minorRows A (insert i S)
  have hST : minorRows A S ≤ T := by
    apply Submodule.span_le.mpr
    rintro _ ⟨s, rfl⟩
    exact minorRows_mem A (Finset.mem_insert_of_mem s.property)
  have hz : z ∈ T := T.sub_mem (minorRows_mem A (Finset.mem_insert_self _ _)) (hST hy)
  intro x
  obtain ⟨u, hu, huB⟩ := h x
  refine ⟨u + ((x j - u j) / z j) • z, T.add_mem (hST hu) (T.smul_mem _ hz), ?_⟩
  intro l hl
  rcases Finset.mem_insert.mp hl with rfl | hl
  · rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hzj, add_comm, sub_add_cancel]
  · have hzB : z l = 0 := sub_eq_zero.mpr (hyB _ hl).symm
    simp [hzB, huB _ hl]

/-- A maximal pair of disjoint square minors on the same rows yields a
common correction space of dimension at most three times the minor size. -/
theorem double_minor (A : Matrix (Fin k) (Fin k) K) :
    ∃ S B D : Finset (Fin k), Disjoint B D ∧ B.card = S.card ∧ D.card = S.card ∧
      Function.Bijective (A.submatrix (fun i : S => i.val) (fun j : B => j.val)).mulVec ∧
      Function.Bijective (A.submatrix (fun i : S => i.val) (fun j : D => j.val)).mulVec ∧
      ∃ L : Submodule K (Fin k → K), Module.finrank K L ≤ 3 * S.card ∧
        ∀ i, ∃ (j : Fin k) (c : K), A i - c • Pi.single j 1 ∈ L := by
  classical
  let choices := Finset.univ.filter fun t : Finset (Fin k) × Finset (Fin k) × Finset (Fin k) =>
    Disjoint t.2.1 t.2.2 ∧ t.2.1.card = t.1.card ∧ t.2.2.card = t.1.card ∧
      fills A t.1 t.2.1 ∧ fills A t.1 t.2.2
  have empty : fills A ∅ ∅ := fun _ => ⟨0, Submodule.zero_mem _, by simp⟩
  have hne : choices.Nonempty :=
    ⟨(∅, ∅, ∅), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp, rfl, rfl, empty, empty⟩⟩
  obtain ⟨⟨S, B, D⟩, ht, hmax⟩ := Finset.exists_max_image choices (fun t => t.1.card) hne
  obtain ⟨hBD, hb, hd, hB, hD⟩ := (Finset.mem_filter.mp ht).2
  dsimp only at hBD hb hd hB hD
  let U := B ∪ D
  let gen : ↥S ⊕ ↥U → Fin k → K :=
    Sum.elim (fun s => A s.val) (fun j => Pi.single j.val 1)
  let L := Submodule.span K (Set.range gen)
  have hS : minorRows A S ≤ L := by
    apply Submodule.span_le.mpr
    rintro _ ⟨s, rfl⟩
    exact Submodule.subset_span ⟨Sum.inl s, rfl⟩
  have hU (j) (hj : j ∈ U) : Pi.single j 1 ∈ L :=
    Submodule.subset_span ⟨Sum.inr ⟨j, hj⟩, rfl⟩
  refine ⟨S, B, D, hBD, hb, hd, fills_bijective hb hB, fills_bijective hd hD, L, ?_, ?_⟩
  · refine (finrank_range_le_card gen).trans ?_
    rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe, Finset.card_union_of_disjoint hBD,
      hb, hd]
    omega
  intro i
  by_contra! hi
  have hiS : i ∉ S := fun h => hi i 0 (by simpa using hS (minorRows_mem A h))
  obtain ⟨j, hj, _, hB'⟩ := extend_minor hB hS hU hi i
  obtain ⟨l, hl, hlj, hD'⟩ := extend_minor hD hS hU hi j
  have hdiff : Disjoint (insert j B) (insert l D) := by
    simp only [U, Finset.mem_union, not_or] at hj hl
    simp [Finset.disjoint_insert_left, Finset.disjoint_insert_right, hlj, hj.2, hl.1, hBD]
  have hc : (insert i S).card = S.card + 1 := Finset.card_insert_of_notMem hiS
  have hjB : j ∉ B := fun h => hj (Finset.mem_union_left _ h)
  have hlD : l ∉ D := fun h => hl (Finset.mem_union_right _ h)
  have bigger : (insert i S, insert j B, insert l D) ∈ choices :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdiff,
      by rw [Finset.card_insert_of_notMem hjB, hc, hb],
      by rw [Finset.card_insert_of_notMem hlD, hc, hd], hB', hD'⟩
  have le : (insert i S).card ≤ S.card := hmax _ bigger
  rw [hc] at le
  exact Nat.not_succ_le_self _ le

end Delayed.Proof

end

section

/- Delayed.Proof.MinorProjection -/
/-!
# Coordinates determined by a row restriction

A surjective minor remains surjective after dropping rows. A basis of its
restricted columns picks out the coordinates determined by those rows once
all other coordinates have been fixed.
-/

namespace Delayed.Proof

open Matrix Finset

variable {K : Type*} [Field K] {k : ℕ}

theorem subminor_projection (A : Matrix (Fin k) (Fin k) K)
    (S B J : Finset (Fin k)) (hj : J ⊆ S)
    (hb : Function.Surjective (A.submatrix (fun i : S => i.val) (fun j : B => j.val)).mulVec) :
    ∃ C ⊆ B, C.card = J.card ∧
      ∀ x y : Fin k → K, (∀ i ∈ J, (A *ᵥ x) i = (A *ᵥ y) i) →
        (∀ i ∉ C, x i = y i) → x = y := by
  classical
  let M := A.submatrix (fun i : J => i.val) (fun j : B => j.val)
  have hm : Function.Surjective M.mulVecLin := by
    intro v
    let w : S → K := fun i => if h : i.val ∈ J then v ⟨i.val, h⟩ else 0
    obtain ⟨x, hx⟩ := hb w
    refine ⟨x, ?_⟩
    funext i
    have h := congrFun hx ⟨i.val, hj i.property⟩
    change (∑ j : B, A i.val j.val * x j) = w ⟨i.val, hj i.property⟩ at h
    change (∑ j : B, A i.val j.val * x j) = v i
    simpa [w, i.property] using h
  obtain ⟨ι, f, hf, hspan, hli⟩ := exists_linearIndependent' K M.col
  letI := Fintype.ofInjective f hf
  let g : ι → Fin k := fun a => (f a).val
  have hg : Function.Injective g := Subtype.val_injective.comp hf
  let C := univ.image g
  refine ⟨C, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨a, _, rfl⟩ := mem_image.mp hi
    exact (f a).property
  · unfold C
    rw [card_image_of_injective _ hg, card_univ, ← finrank_span_eq_card hli, hspan,
      ← Matrix.range_mulVecLin, LinearMap.range_eq_top.mpr hm, finrank_top,
      Module.finrank_pi, Fintype.card_coe]
  · intro x y heq hout
    let N := A.submatrix (fun i : J => i.val) g
    have hinj : Function.Injective N.mulVec := Matrix.mulVec_injective_iff.mpr hli
    have hz : (x - y) ∘ g = 0 := by
      apply hinj
      rw [Matrix.mulVec_zero]
      funext i
      change (∑ a, A i.val (g a) * (x - y) (g a)) = 0
      calc
        _ = ∑ j ∈ C, A i.val j * (x - y) j := (sum_image hg.injOn).symm
        _ = (A *ᵥ (x - y)) i.val := by
          apply sum_subset (subset_univ C)
          intro j _ hj'
          simp [hout j hj']
        _ = 0 := by rw [Matrix.mulVec_sub, Pi.sub_apply, heq i.val i.property, sub_self]
    funext i
    by_cases hi : i ∈ C
    · obtain ⟨a, _, rfl⟩ := mem_image.mp hi
      exact sub_eq_zero.mp (congrFun hz a)
    · exact hout i hi

end Delayed.Proof

end

section

/- Delayed.Proof.MinorCollision -/
/-!
# Simultaneous zeros on rows with two disjoint invertible minors

On the zero event either of two disjoint blocks of coordinates can be
recovered from its complement. Project away each block in turn and square
the weights on the opposite block. The geometric mean of the two resulting
weights is the original weight. Their sums are bounded by the same power
of the collision probability.
-/

noncomputable section
namespace Delayed.Proof

open Matrix Finset

variable {K : Type*} [Field K] [DecidableEq K] {k : ℕ}

private def clearBlock (C : Finset (Fin k)) (x : Fin k → K) (i : Fin k) : K :=
  if i ∈ C then 0 else x i

private def blockWeight (C E : Finset (Fin k)) (μ : K → ℝ) (x : Fin k → K) : ℝ :=
  ∏ i, if i ∈ C then (if x i = 0 then 1 else 0) else
    if i ∈ E then μ (x i) ^ 2 else μ (x i)

private theorem blockWeight_nonneg (C E : Finset (Fin k)) (μ : K → ℝ)
    (hn : ∀ z, 0 ≤ μ z) (x : Fin k → K) : 0 ≤ blockWeight C E μ x := by
  apply prod_nonneg
  intro i _
  split_ifs <;> first | exact zero_le_one | exact le_rfl | exact sq_nonneg _ | exact hn _

private theorem blockWeight_pair (C E : Finset (Fin k)) (hd : Disjoint C E)
    (μ : K → ℝ) (hn : ∀ z, 0 ≤ μ z) (x : Fin k → K) :
    2 * (∏ i, μ (x i)) ≤
      blockWeight C E μ (clearBlock C x) + blockWeight E C μ (clearBlock E x) := by
  let a := blockWeight C E μ (clearBlock C x)
  let b := blockWeight E C μ (clearBlock E x)
  have he : a * b = (∏ i, μ (x i)) ^ 2 := by
    unfold a b blockWeight
    rw [← prod_mul_distrib, ← prod_pow]
    apply prod_congr rfl
    intro i _
    by_cases hc : i ∈ C
    · have he := disjoint_left.mp hd hc
      simp [clearBlock, hc, he]
    · by_cases he : i ∈ E <;> simp [clearBlock, hc, he, sq]
  have h : 0 ≤ a + b := add_nonneg (blockWeight_nonneg _ _ μ hn _) (blockWeight_nonneg _ _ μ hn _)
  apply (sq_le_sq₀ (mul_nonneg (by norm_num) (prod_nonneg fun i _ => hn (x i))) h).mp
  nlinarith only [he, sq_nonneg (a - b)]

variable [Fintype K]

private theorem blockWeight_sum (C E : Finset (Fin k)) (hd : Disjoint C E)
    (μ : K → ℝ) (ht : ∑ z, μ z = 1) :
    (∑ x : Fin k → K, blockWeight C E μ x) = (∑ z, μ z ^ 2) ^ E.card := by
  unfold blockWeight
  rw [← Fintype.prod_sum (κ := fun _ : Fin k => K) (fun i z =>
    if i ∈ C then (if z = 0 then 1 else 0) else if i ∈ E then μ z ^ 2 else μ z)]
  calc
    _ = ∏ i : Fin k, if i ∈ E then ∑ z, μ z ^ 2 else 1 := by
      apply prod_congr rfl
      intro i _
      by_cases hc : i ∈ C
      · simp [hc, disjoint_left.mp hd hc]
      · by_cases he : i ∈ E <;> simp [hc, he, ht]
    _ = _ := by rw [prod_ite_mem_eq, prod_const]

private theorem blockWeight_bound (C E : Finset (Fin k)) (hd : Disjoint C E)
    (μ : K → ℝ) (hn : ∀ z, 0 ≤ μ z) (ht : ∑ z, μ z = 1)
    (U : Finset (Fin k → K))
    (hr : ∀ x ∈ U, ∀ y ∈ U, (∀ i ∉ C, x i = y i) → x = y) :
    (∑ x ∈ U, blockWeight C E μ (clearBlock C x)) ≤ (∑ z, μ z ^ 2) ^ E.card := by
  have hinj : Set.InjOn (clearBlock C) (↑U : Set (Fin k → K)) := by
    intro x hx y hy heq
    apply hr x hx y hy
    intro i hi
    simpa [clearBlock, hi] using congrFun heq i
  rw [← sum_image hinj, ← blockWeight_sum C E hd μ ht]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => blockWeight_nonneg C E μ hn x

theorem minor_collision (A : Matrix (Fin k) (Fin k) K) (S B D : Finset (Fin k))
    (hd : Disjoint B D)
    (hb : Function.Bijective (A.submatrix (fun i : S => i.val) (fun j : B => j.val)).mulVec)
    (hc : Function.Bijective (A.submatrix (fun i : S => i.val) (fun j : D => j.val)).mulVec)
    (μ : K → ℝ) (hn : ∀ z, 0 ≤ μ z) (ht : ∑ z, μ z = 1)
    (J : Finset (Fin k)) (hj : J ⊆ S) :
    (∑ x : Fin k → K, if ∀ i ∈ J, (A *ᵥ x) i = 0 then ∏ l, μ (x l) else 0) ≤
      (∑ z, μ z ^ 2) ^ J.card := by
  obtain ⟨C, hcB, cC, hC⟩ := subminor_projection A S B J hj hb.2
  obtain ⟨E, heD, cE, hE⟩ := subminor_projection A S D J hj hc.2
  have hce := Disjoint.mono hcB heD hd
  let U := univ.filter fun x : Fin k → K => ∀ i ∈ J, (A *ᵥ x) i = 0
  have agree (x) (hx : x ∈ U) (y) (hy : y ∈ U) (i) (hi : i ∈ J) :
      (A *ᵥ x) i = (A *ᵥ y) i :=
    ((mem_filter.mp hx).2 i hi).trans ((mem_filter.mp hy).2 i hi).symm
  have hu := blockWeight_bound C E hce μ hn ht U fun x hx y hy => hC x y (agree x hx y hy)
  have hv := blockWeight_bound E C hce.symm μ hn ht U fun x hx y hy => hE x y (agree x hx y hy)
  have hw := sum_le_sum (s := U) fun x _ => blockWeight_pair C E hce μ hn x
  rw [← mul_sum, sum_add_distrib] at hw
  rw [cE] at hu
  rw [cC] at hv
  rw [← sum_filter]
  change (∑ x ∈ U, ∏ l, μ (x l)) ≤ _
  linarith only [hu, hv, hw]

end Delayed.Proof

end
end

section

/- Delayed.Proof.NearMonomial -/
/-!
# A nearby monomial matrix

Choose one row for every coordinate used with a nonzero coefficient
modulo L. Full rank bounds the number of unused coordinates by the
dimension of L. Only these coordinates require arbitrary assignments.
-/

open Submodule

namespace Delayed.Proof

variable {k : ℕ} {K : Type} [Field K]

private theorem row_span_bound {I : Type} [Fintype I] (A : Matrix (Fin k) (Fin k) K)
    (L : Submodule K (Fin k → K)) (v : I → Fin k → K)
    (h : ∀ i, A i ∈ L ⊔ span K (Set.range v)) :
    A.rank ≤ Module.finrank K L + Fintype.card I := by
  have hs : span K (Set.range A.row) ≤ L ⊔ span K (Set.range v) := by
    apply span_le.mpr
    rintro _ ⟨i, rfl⟩
    exact h i
  rw [Matrix.rank_eq_finrank_span_row]
  exact (finrank_mono hs).trans ((finrank_add_le_finrank_add_finrank _ _).trans
    (Nat.add_le_add_left (finrank_range_le_card (R := K) v) _))

theorem near_monomial (A : Matrix (Fin k) (Fin k) K) (ha : Function.Bijective A.mulVec)
    (L : Submodule K (Fin k → K))
    (h : ∀ i, ∃ (j : Fin k) (c : K), A i - c • Pi.single j 1 ∈ L) :
    ∃ (σ : Fin k ≃ Fin k) (b : Fin k → K), (∀ i, b i ≠ 0) ∧
      (Matrix.of (fun i => b i • Pi.single (σ i) 1) - A).rank ≤ 2 * Module.finrank K L := by
  classical
  choose f c hc using h
  let S : Set (Fin k) := {j | ∃ i, f i = j ∧ c i ≠ 0}
  let v (j : S) : Fin k → K := Pi.single j.val 1
  have hA : A.rank = k := by
    have hr : LinearMap.range A.mulVecLin = ⊤ := LinearMap.range_eq_top.mpr ha.2
    rw [Matrix.rank, hr, finrank_top, Module.finrank_pi, Fintype.card_fin]
  have hS : Fintype.card (↥(Sᶜ)) ≤ Module.finrank K L := by
    have hr : A.rank ≤ Module.finrank K L + Fintype.card S := by
      apply row_span_bound A L v
      intro i
      refine mem_sup.mpr ⟨_, hc i, c i • Pi.single (f i) (1 : K), ?_, sub_add_cancel _ _⟩
      by_cases hi : c i = 0
      · rw [hi, zero_smul]
        exact zero_mem _
      exact Submodule.smul_mem _ (c i)
        (subset_span (Set.mem_range_self (⟨f i, i, rfl, hi⟩ : S)))
    rw [Fintype.card_compl_set, Fintype.card_fin]
    omega
  have hs (j : S) : ∃ i, f i = j.val ∧ c i ≠ 0 := j.property
  choose a ha' using hs
  have hinj : Function.Injective a := by
    intro x y he
    exact Subtype.ext ((ha' x).1.symm.trans ((congrArg f he).trans (ha' y).1))
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair a Subtype.val hinj Subtype.val_injective
  let b (i : Fin k) := if c i = 0 then 1 else c i
  let D : Matrix (Fin k) (Fin k) K := Matrix.of (fun i => b i • Pi.single (σ i) 1) - A
  let w (j : ↥(Sᶜ)) := D (σ.symm j.val)
  refine ⟨σ, b, fun i => by by_cases hi : c i = 0 <;> simp [b, hi], ?_⟩
  rw [two_mul]
  refine (row_span_bound D L w ?_).trans (Nat.add_le_add_left hS _)
  intro i
  by_cases hi : σ i ∈ S
  · let j : S := ⟨σ i, hi⟩
    have haij : a j = i := σ.injective (hσ j)
    have hc' : f i = σ i ∧ c i ≠ 0 := by simpa only [haij] using ha' j
    refine (show L ≤ L ⊔ span K (Set.range w) from le_sup_left) ?_
    change b i • Pi.single (σ i) (1 : K) - A i ∈ L
    rw [show b i = c i from if_neg hc'.2, ← hc'.1]
    simpa only [neg_sub] using L.neg_mem (hc i)
  · refine (show span K (Set.range w) ≤ L ⊔ span K (Set.range w) from le_sup_right)
      (subset_span ⟨⟨σ i, hi⟩, ?_⟩)
    exact congrArg (fun r => D r) (σ.symm_apply_apply i)

end Delayed.Proof

end

section

/- Delayed.Proof.LowRankCount -/
/-!
# Counting matrices of bounded rank

Embed the column space into a space of dimension u and split the
embedding. Counting all pairs of factors then gives an upper bound.
-/

namespace Delayed.Proof

variable {ι κ K : Type} [Fintype κ] [DecidableEq κ] [Field K]

theorem low_rank_factor (M : Matrix ι κ K) {u : ℕ} (h : M.rank ≤ u) :
    ∃ A : Matrix ι (Fin u) K, ∃ B : Matrix (Fin u) κ K, M = A * B := by
  let R := LinearMap.range M.mulVecLin
  have hd : Module.finrank K R ≤ Module.finrank K (Fin u → K) := by
    rw [Module.finrank_pi, Fintype.card_fin]
    exact h
  obtain ⟨f, hf⟩ := finrank_le_iff_exists_linearMap.mp hd
  obtain ⟨g, hg⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
  refine ⟨LinearMap.toMatrix' (R.subtype.comp g),
    LinearMap.toMatrix' (f.comp M.mulVecLin.rangeRestrict), ?_⟩
  rw [← LinearMap.toMatrix'_comp]
  change M = LinearMap.toMatrix' (R.subtype.comp ((g.comp f).comp M.mulVecLin.rangeRestrict))
  rw [hg]
  exact (LinearMap.toMatrix'_toLin' M).symm

theorem low_rank_count [Fintype ι] [DecidableEq ι] [Fintype K] (u : ℕ) :
    Fintype.card {M : Matrix ι κ K // M.rank ≤ u} ≤
      Fintype.card K ^ (u * (Fintype.card ι + Fintype.card κ)) := by
  let π : Matrix ι (Fin u) K × Matrix (Fin u) κ K → {M : Matrix ι κ K // M.rank ≤ u} :=
    fun p => ⟨p.1 * p.2, (Matrix.rank_mul_le_left _ _).trans
      (p.1.rank_le_card_width.trans (Fintype.card_fin u).le)⟩
  have hπ : Function.Surjective π := by
    rintro ⟨M, hM⟩
    obtain ⟨A, B, h⟩ := low_rank_factor M hM
    exact ⟨(A, B), Subtype.ext h.symm⟩
  refine (Fintype.card_le_of_surjective π hπ).trans_eq ?_
  rw [Fintype.card_prod]
  change Fintype.card (ι → Fin u → K) * Fintype.card (Fin u → κ → K) = _
  simp only [Fintype.card_fun, Fintype.card_fin, ← pow_mul, ← pow_add, Nat.mul_add,
    Nat.mul_comm (Fintype.card κ) u]

end Delayed.Proof

end

section

/- Delayed.Proof.WeightedClasses -/
/-!
# Summing the weight bounds by the matching parameter

Every class contributes at most the same bound. The extra factor
in its cardinality is absorbed by the m-th power of the weight loss.
-/

set_option autoImplicit false
open Finset

namespace Delayed.Proof

theorem weighted_classes {T : Type} [Fintype T] (p m k : ℕ) (H : ℝ) (hH : 0 ≤ H)
    (t : T → Fin (k+1)) (w : T → ℝ) (hw : ∀ x, 0 ≤ w x)
    (hl : ∀ x, w x ≤ H^k * (49/50 : ℝ)^(t x).val)
    (hc : ∀ j, Fintype.card {x // t x = j} ≤ 4^k * p^(24*k*j.val))
    (ha : (p:ℝ)^(24*k) * (49/50 : ℝ)^m ≤ 1)
    (hs : (k+1)*4^k ≤ p^k) :
    (∑ x, w x ^ m) ≤ (p:ℝ)^k * H^(k*m) := by
  have bound (j : Fin (k+1)) :
      (∑ x : {x // t x = j}, w x.val ^ m) ≤ (4:ℝ)^k * H^(k*m) := by
    let v := (H^k * (49/50 : ℝ)^j.val)^m
    have h (x : {x // t x = j}) : w x.val ^ m ≤ v := by
      have e := hl x.val
      rw [x.property] at e
      exact pow_le_pow_left₀ (hw _) e m
    apply (sum_le_sum (fun x _ => h x)).trans
    rw [sum_const, card_univ, nsmul_eq_mul]
    have c : (Fintype.card {x // t x = j} : ℝ) ≤ (4:ℝ)^k * p^(24*k*j.val) := by
      exact_mod_cast hc j
    apply (mul_le_mul_of_nonneg_right c (show 0 ≤ v by unfold v; positivity)).trans
    calc
      _ = (4:ℝ)^k * H^(k*m) * ((p:ℝ)^(24*k) * (49/50 : ℝ)^m)^j.val := by
        unfold v
        rw [mul_pow, mul_pow, ← pow_mul (49/50 : ℝ), ← pow_mul (49/50 : ℝ),
          Nat.mul_comm m j.val, ← pow_mul H, ← pow_mul (p:ℝ)]
        ring
      _ ≤ _ := mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) ha)
  rw [← Fintype.sum_fiberwise t]
  apply (sum_le_sum (fun j _ => bound j)).trans
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (by positivity)

end Delayed.Proof

end

section

/- Delayed.Proof.MomentScale -/
/-!
# Choosing the moment order

With ℓ the binary ceiling logarithm of p, take k just above m/(5000ℓ).
This leaves room for the matching count and makes the moment large
enough to give the required probability bound.
-/

namespace Delayed.Proof

theorem moment_error_bound (p m : ℕ) (hp : 40000 ≤ p) (hm : p ^ 16 ≤ m) :
    10000 * (Nat.clog 2 p) ^ 2 ≤ m / p := by
  have hp' : 0 < p := by omega
  have hℓ : Nat.clog 2 p ≤ p :=
    Nat.clog_le_of_le_pow (Nat.lt_pow_self (by decide : 1 < 2)).le
  apply (Nat.le_div_iff_mul_le hp').mpr
  calc
    _ ≤ p * p ^ 2 * p :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left hℓ 2))
    _ = p ^ 4 := by ring
    _ ≤ p ^ 16 := Nat.pow_le_pow_right hp' (by decide)
    _ ≤ m := hm

private theorem absorb_count (p m d ℓ : ℕ) (hp : p ≤ 2 ^ ℓ) (hm : 50 * (ℓ*d) ≤ m) :
    (p : ℝ) ^ d * (49/50 : ℝ) ^ m ≤ 1 := by
  have ha : (p : ℝ) ^ d ≤ (2 : ℝ) ^ (ℓ*d) := by
    rw [pow_mul]
    exact_mod_cast Nat.pow_le_pow_left hp d
  have hb : (49/50 : ℝ) ^ m ≤ (1/2 : ℝ) ^ (ℓ*d) := by
    refine (pow_le_pow_of_le_one (by norm_num) (by norm_num) hm).trans ?_
    rw [pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by norm_num) _
  refine (mul_le_mul ha hb (by positivity) (by positivity)).trans_eq ?_
  rw [← mul_pow, show (2 : ℝ) * (1/2) = 1 by norm_num, one_pow]

theorem moment_scale (p m : ℕ) (hp : 40000 ≤ p) (hm : p ^ 16 ≤ m) :
    ∃ k : ℕ, 0 < k ∧ k ≤ m ∧
      (p : ℝ) ^ (24*k) * (49/50 : ℝ) ^ m ≤ 1 ∧
      (k+1) * 4 ^ k ≤ p ^ k ∧
      p ^ (2*m + 2*k) ≤ 2 ^ (2*k * (10000 * (Nat.clog 2 p) ^ 2)) := by
  let ℓ := Nat.clog 2 p
  let k := m / (5000*ℓ) + 1
  have hℓ : 0 < ℓ := Nat.clog_pos (by decide) (by omega)
  have hpow : p ≤ 2 ^ ℓ := Nat.le_pow_clog (by decide) p
  have hsmall : 5000*ℓ ≤ m := by
    have he : 10000 * ℓ ^ 2 ≤ m := (moment_error_bound p m hp hm).trans (Nat.div_le_self _ _)
    have hsq : ℓ ≤ ℓ ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left _ hℓ
    omega
  have hlower : m < 5000*ℓ*k := Nat.lt_mul_div_succ m (by omega)
  have hupper : 5000 * (ℓ*k) ≤ 2*m := by
    rw [← Nat.mul_assoc, show k = m / (5000*ℓ) + 1 from rfl, Nat.mul_add, Nat.mul_one]
    exact (Nat.add_le_add (Nat.mul_div_le m _) hsmall).trans_eq (two_mul m).symm
  have hk : k ≤ m := by
    have h := Nat.le_mul_of_pos_left k hℓ
    omega
  refine ⟨k, Nat.succ_pos _, hk, absorb_count p m (24*k) ℓ hpow ?_, ?_, ?_⟩
  · rw [Nat.mul_left_comm ℓ 24]
    omega
  · calc
      _ ≤ 2 ^ k * 4 ^ k := Nat.mul_le_mul_right _ (Nat.lt_pow_self (by decide : 1 < 2))
      _ = (2*4) ^ k := (mul_pow _ _ _).symm
      _ ≤ p ^ k := Nat.pow_le_pow_left (by omega) _
  · refine (Nat.pow_le_pow_left hpow _).trans ?_
    rw [← Nat.pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    calc
      _ ≤ ℓ * (4 * (5000*ℓ*k)) := Nat.mul_le_mul_left _ (by omega)
      _ = 2*k * (10000 * ℓ ^ 2) := by ring

end Delayed.Proof

end

section

/- Delayed.Proof.MomentTail -/
/-!
# The threshold in the moment bound

Raising the threshold to the even moment order produces exactly
the weight factor in the trace estimate.
-/

namespace Delayed.Proof

theorem moment_tail (p m k e : ℕ) (H : ℝ) (hp : 0 < p) (hH : 0 < H)
    (h : p ^ (2*m + 2*k) ≤ 2 ^ (2*k*e)) :
    (p : ℝ) ^ m * ((p : ℝ) ^ (2*k) * H ^ (k*m)) /
      ((2 : ℝ) ^ e * (Real.sqrt H) ^ m) ^ (2*k) ≤ ((p : ℝ) ^ m)⁻¹ := by
  rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm e (2*k),
    show m * (2*k) = 2 * (k*m) by ring, pow_mul (Real.sqrt H), Real.sq_sqrt hH.le]
  rw [div_le_iff₀ (by positivity), ← div_eq_inv_mul, le_div_iff₀ (by positivity)]
  calc
    _ = (p : ℝ) ^ (2*m + 2*k) * H ^ (k*m) := by
      rw [pow_add, two_mul m, pow_add]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast h) (by positivity)

theorem moment_threshold_log (m e : ℕ) (H : ℝ) (hH : 0 < H) :
    (2 : ℝ) ^ e * (Real.sqrt H) ^ m =
      Real.exp ((e : ℝ) * Real.log 2 + (m : ℝ) * (Real.log H / 2)) := by
  rw [← Real.log_sqrt hH.le, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul,
    Real.exp_log (by positivity : (0 : ℝ) < 2), Real.exp_log (Real.sqrt_pos.mpr hH)]

end Delayed.Proof

end


