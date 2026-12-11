-- Prove2me | Definitions.hex_ac.hex_ce.Def_SQChunk036
-- name    : SQChunk036
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-10T23:24:45.476116+00:00
-- url     : https://prove2.me/theorems/acce20ed-4616-5cfa-9bfb-169ae9321fb8
-- title:
--   SquareExp chunk 036
-- statement:
--   SquareExp chunk 036, the tensor-spectrum multiplicative estimates block: projective residual error bounds, finite orbit weights for the projective fixed-point argument, projective maps and eigen-slices, and their compactness and finite-common-points consequences, following the established staged handoff under handoffs/squareexp. Formalization note: staged handoff, sandbox lake build OK wall 6.5s; the chunk declares no dependencies on earlier squareexp chunks and imports only Mathlib modules.
-- source:
--   Local v4.33.1 port; see /work/problems/scout/solve/handoffs/squareexp/chunk_36.lean (gate run115).

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Field
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact

set_option autoImplicit false

/-! unit 0: OAI.LinearAlgebra.TensorSpectrum.Multiplicative.Error -/
namespace OAI.LinearAlgebra.TensorSpectrum

/-- The error estimate for a normalized finite orbit average. The two boundary
weights and the change in the candidate eigenvalue are charged explicitly. -/
theorem projective_residual_error_bound
    (t u v w q d s r M B η : ℝ)
    (hu : 0 ≤ u ∧ u ≤ B) (hv : 0 ≤ v ∧ v ≤ B) (hw : 0 ≤ w ∧ w ≤ B)
    (hq : 0 ≤ q ∧ q ≤ η) (hd : 0 ≤ d ∧ d ≤ η)
    (hs : 0 ≤ s ∧ s ≤ M) (hr : 0 ≤ r - s ∧ r - s ≤ η)
    (hres : t - s * u = s * (q * v - d * w)) :
    |t - r * u| ≤ (2 * M + 1) * η * B := by
  have hB : 0 ≤ B := hu.1.trans hu.2
  have hη : 0 ≤ η := hq.1.trans hq.2
  have hqv : 0 ≤ q * v := mul_nonneg hq.1 hv.1
  have hdw : 0 ≤ d * w := mul_nonneg hd.1 hw.1
  have hqv_le : q * v ≤ η * B := mul_le_mul hq.2 hv.2 hv.1 hη
  have hdw_le : d * w ≤ η * B := mul_le_mul hd.2 hw.2 hw.1 hη
  have hsqv : s * (q * v) ≤ M * (η * B) :=
    mul_le_mul hs.2 hqv_le hqv (hs.1.trans hs.2)
  have hsdw : s * (d * w) ≤ M * (η * B) :=
    mul_le_mul hs.2 hdw_le hdw (hs.1.trans hs.2)
  have hru : (r - s) * u ≤ η * B := mul_le_mul hr.2 hu.2 hu.1 hη
  have hs_qv : 0 ≤ s * (q * v) := mul_nonneg hs.1 hqv
  have hs_dw : 0 ≤ s * (d * w) := mul_nonneg hs.1 hdw
  have hr_u : 0 ≤ (r - s) * u := mul_nonneg hr.1 hu.1
  have hmain : t - r * u = s * (q * v) - s * (d * w) - (r - s) * u := by
    nlinarith [hres]
  apply abs_le.mpr
  constructor <;> nlinarith

end OAI.LinearAlgebra.TensorSpectrum

/-! unit 1: OAI.LinearAlgebra.TensorSpectrum.Multiplicative.Growth -/
/-!
# Finite orbit weights for the projective fixed-point argument

For a positive sequence with exponential upper bounds, choose its critical
geometric growth rate. Finite geometric weighted sums then have arbitrarily
large mass and arbitrarily small final-term fraction at rates approaching the
critical rate from below. This is the scalar ingredient of the compact convex
projective fixed-point proof; it uses no general fixed-point theorem.

The sums include indices `0, ..., n`. The terminal term is indexed by `n + 1`.
-/

noncomputable section

namespace OAI.LinearAlgebra.TensorSpectrum.MultiplicativeGrowth

open Set

/-- The normalization of a finite geometrically weighted orbit. -/
def weightedSum (a : ℕ → ℝ) (s : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), a k / s ^ k

theorem weightedSum_zero (a : ℕ → ℝ) (s : ℝ) :
    weightedSum a s 0 = a 0 := by
  simp [weightedSum]

theorem weightedSum_succ (a : ℕ → ℝ) (s : ℝ) (n : ℕ) :
    weightedSum a s (n + 1) = weightedSum a s n + a (n + 1) / s ^ (n + 1) := by
  simp only [weightedSum, Finset.sum_range_succ]

theorem weightedSum_mono (a : ℕ → ℝ) (s : ℝ)
    (ha : ∀ n, 0 ≤ a n) (hs : 0 < s) : Monotone (weightedSum a s) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [weightedSum_succ]
  exact le_add_of_nonneg_right (div_nonneg (ha _) (pow_nonneg hs.le _))

theorem weightedSum_term_le (a : ℕ → ℝ) (s : ℝ)
    (ha : ∀ n, 0 ≤ a n) (hs : 0 < s) (n : ℕ) :
    a n / s ^ n ≤ weightedSum a s n := by
  apply Finset.single_le_sum (fun k _ => div_nonneg (ha k) (pow_nonneg hs.le k))
  exact Finset.mem_range.mpr (Nat.lt_succ_self n)

theorem one_le_weightedSum (a : ℕ → ℝ) (s : ℝ)
    (ha : ∀ n, 1 ≤ a n) (hs : 0 < s) (n : ℕ) :
    1 ≤ weightedSum a s n := by
  have hm := weightedSum_mono a s (fun k => (ha k).trans' zero_le_one) hs
  calc
    1 ≤ a 0 := ha 0
    _ = weightedSum a s 0 := (weightedSum_zero a s).symm
    _ ≤ weightedSum a s n := hm (Nat.zero_le n)

/-- Bernoulli's elementary inequality is enough for the only unboundedness
argument below. -/
private theorem exists_pow_gt (q : ℝ) (hq : 1 < q) (C : ℝ) :
    ∃ n : ℕ, C < q ^ n := by
  have hq0 : 0 < q := lt_trans zero_lt_one hq
  have hbern : ∀ n : ℕ, 1 + (n : ℝ) * (q - 1) ≤ q ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
        have hextra : 0 ≤ (n : ℝ) * (q - 1) ^ 2 := mul_nonneg hn (sq_nonneg _)
        calc
          1 + ((n + 1 : ℕ) : ℝ) * (q - 1) ≤
              (1 + (n : ℝ) * (q - 1)) * q := by
            push_cast
            nlinarith
          _ ≤ q ^ n * q := mul_le_mul_of_nonneg_right ih hq0.le
          _ = q ^ (n + 1) := (pow_succ q n).symm
  obtain ⟨n, hn⟩ := exists_nat_gt ((C - 1) / (q - 1))
  have hden : 0 < q - 1 := by linarith
  have hlarge := (div_lt_iff₀ hden).mp hn
  exact ⟨n, (by linarith : C < 1 + (n : ℝ) * (q - 1)).trans_le (hbern n)⟩

/-- A positive multiple of a strictly faster geometric sequence cannot be
bounded above by any fixed multiple of a slower one. -/
private theorem not_geometric_domination (u v A B : ℝ)
    (hv : 0 < v) (hvu : v < u) (hA : 0 < A) :
    ¬ (∀ n : ℕ, A * u ^ n ≤ B * v ^ n) := by
  intro h
  have hratio : 1 < u / v := (lt_div_iff₀ hv).mpr (by simpa using hvu)
  obtain ⟨n, hn⟩ := exists_pow_gt (u / v) hratio (B / A)
  rw [div_pow] at hn
  have hcross := (div_lt_div_iff₀ hA (pow_pos hv n)).mp hn
  have hbad := h n
  nlinarith

/-- Rates that give a uniform geometric upper bound for the scalar orbit. -/
private def geometricRates (a : ℕ → ℝ) : Set ℝ :=
  {t | 0 < t ∧ ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, a n ≤ C * t ^ n}

private theorem geometricRates_upward (a : ℕ → ℝ) {t u : ℝ}
    (ht : t ∈ geometricRates a) (htu : t ≤ u) : u ∈ geometricRates a := by
  obtain ⟨ht0, C, hC, hbound⟩ := ht
  refine ⟨ht0.trans_le htu, C, hC, ?_⟩
  intro n
  exact (hbound n).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht0.le htu n) hC.le)

private theorem geometricRates_one_le (a : ℕ → ℝ)
    (ha : ∀ n, 1 ≤ a n) {t : ℝ} (ht : t ∈ geometricRates a) : 1 ≤ t := by
  by_contra hnot
  have ht1 : t < 1 := lt_of_not_ge hnot
  obtain ⟨ht0, C, hC, hbound⟩ := ht
  apply not_geometric_domination 1 t 1 C ht0 ht1 zero_lt_one
  intro n
  simpa only [one_pow, one_mul] using (ha n).trans (hbound n)

private theorem above_inf_mem_geometricRates (a : ℕ → ℝ)
    (hne : (geometricRates a).Nonempty) {t : ℝ}
    (ht : sInf (geometricRates a) < t) : t ∈ geometricRates a := by
  by_contra hnot
  have hlow : t ≤ sInf (geometricRates a) := by
    apply le_csInf hne
    intro q hq
    by_contra hqt
    have hqt' : q < t := lt_of_not_ge hqt
    exact hnot (geometricRates_upward a hq hqt'.le)
  exact (not_le_of_gt ht) hlow

/-- Below the critical rate, the normalizing masses are unbounded. -/
private theorem weightedSum_unbounded (a : ℕ → ℝ)
    (ha : ∀ n, 1 ≤ a n) (hbelow : BddBelow (geometricRates a))
    {s : ℝ} (hs : 0 < s) (hsr : s < sInf (geometricRates a)) (L : ℝ) :
    ∃ n : ℕ, L < weightedSum a s n := by
  by_contra hnot
  have hbound : ∀ n : ℕ, weightedSum a s n ≤ L := by
    intro n
    exact le_of_not_gt (fun hn => hnot ⟨n, hn⟩)
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one
    ((one_le_weightedSum a s ha hs 0).trans (hbound 0))
  have hrate : s ∈ geometricRates a := by
    refine ⟨hs, L, hL, ?_⟩
    intro n
    apply (div_le_iff₀ (pow_pos hs n)).mp
    exact (weightedSum_term_le a s (fun k => (ha k).trans' zero_le_one) hs n).trans
      (hbound n)
  exact (not_le_of_gt hsr) (csInf_le hbelow hrate)

/-- Fix any rate below the critical rate whose relative distance is small.
There are arbitrarily large normalizing masses with a small terminal fraction.
The proof is a contradiction between two distinct geometric growth rates. -/
private theorem near_rate_weights (a : ℕ → ℝ)
    (ha : ∀ n, 1 ≤ a n) (hne : (geometricRates a).Nonempty)
    (hbelow : BddBelow (geometricRates a))
    {s ε : ℝ} (hs : 0 < s) (hε : 0 < ε)
    (hsr : s < sInf (geometricRates a))
    (hgap : sInf (geometricRates a) < s * (1 + ε)) (L : ℝ) :
    ∃ n : ℕ, L < weightedSum a s n ∧
      a (n + 1) / s ^ (n + 1) < ε * weightedSum a s n := by
  by_contra hnot
  let r : ℝ := sInf (geometricRates a)
  let u : ℝ := s * (1 + ε)
  let t : ℝ := (r + u) / 2
  have hrt : r < t := by dsimp [r, t, u]; linarith
  have htu : t < u := by dsimp [r, t, u]; linarith
  obtain ⟨ht0, C, hC, hCbound⟩ := above_inf_mem_geometricRates a hne hrt
  obtain ⟨N, hN⟩ := weightedSum_unbounded a ha hbelow hs hsr L
  have hmono := weightedSum_mono a s (fun k => (ha k).trans' zero_le_one) hs
  have hmass : 0 < weightedSum a s N :=
    zero_lt_one.trans_le (one_le_weightedSum a s ha hs N)
  have hterminal : ∀ k : ℕ,
      ε * weightedSum a s (N + k) ≤ a (N + k + 1) / s ^ (N + k + 1) := by
    intro k
    have hlarge : L < weightedSum a s (N + k) :=
      hN.trans_le (hmono (Nat.le_add_right N k))
    exact le_of_not_gt (fun hsmall => hnot ⟨N + k, hlarge, hsmall⟩)
  have hstep : ∀ k : ℕ,
      (1 + ε) * weightedSum a s (N + k) ≤ weightedSum a s (N + (k + 1)) := by
    intro k
    rw [show N + (k + 1) = (N + k) + 1 by omega, weightedSum_succ]
    have hterm := hterminal k
    nlinarith
  have hgrowth : ∀ k : ℕ,
      weightedSum a s N * (1 + ε) ^ k ≤ weightedSum a s (N + k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        calc
          weightedSum a s N * (1 + ε) ^ (k + 1) =
              (1 + ε) * (weightedSum a s N * (1 + ε) ^ k) := by
            rw [pow_succ]
            ring
          _ ≤ (1 + ε) * weightedSum a s (N + k) :=
            mul_le_mul_of_nonneg_left ih (by linarith)
          _ ≤ weightedSum a s (N + (k + 1)) := hstep k
  let A : ℝ := ε * weightedSum a s N * s ^ (N + 1)
  have hA : 0 < A := by dsimp [A]; positivity
  apply not_geometric_domination u t A (C * t ^ (N + 1)) ht0 htu hA
  intro k
  calc
    A * u ^ k = (ε * (weightedSum a s N * (1 + ε) ^ k)) *
        s ^ (N + k + 1) := by
      dsimp [A, u]
      rw [mul_pow, show N + k + 1 = (N + 1) + k by omega, pow_add]
      ring
    _ ≤ (ε * weightedSum a s (N + k)) * s ^ (N + k + 1) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hgrowth k) hε.le) (pow_nonneg hs.le _)
    _ ≤ a (N + k + 1) := (le_div_iff₀ (pow_pos hs _)).mp (hterminal k)
    _ ≤ C * t ^ (N + k + 1) := hCbound _
    _ = (C * t ^ (N + 1)) * t ^ k := by
      rw [show N + k + 1 = (N + 1) + k by omega, pow_add]
      ring

/-- The scalar approximate-eigenvector selection used in Appendix A.2.
The rate `r` is fixed before the error tolerance and required mass are chosen. -/
theorem exists_approximate_weights (a : ℕ → ℝ) (M : ℝ)
    (ha : ∀ n, 1 ≤ a n) (hM : 1 ≤ M) (haM : ∀ n, a n ≤ M ^ n) :
    ∃ r : ℝ, 1 ≤ r ∧ r ≤ M ∧
      ∀ ε : ℝ, 0 < ε → ∀ L : ℝ,
        ∃ s : ℝ, ∃ n : ℕ, 0 < s ∧ s < r ∧ r - s < ε ∧
          L < weightedSum a s n ∧
          a (n + 1) / s ^ (n + 1) < ε * weightedSum a s n := by
  have hMmem : M ∈ geometricRates a := by
    refine ⟨zero_lt_one.trans_le hM, 1, zero_lt_one, ?_⟩
    intro n
    simpa only [one_mul] using haM n
  have hne : (geometricRates a).Nonempty := ⟨M, hMmem⟩
  have hbelow : BddBelow (geometricRates a) :=
    ⟨1, fun _ ht => geometricRates_one_le a ha ht⟩
  let r : ℝ := sInf (geometricRates a)
  have hr1 : 1 ≤ r := le_csInf hne (fun _ ht => geometricRates_one_le a ha ht)
  have hrM : r ≤ M := csInf_le hbelow hMmem
  have hr0 : 0 < r := zero_lt_one.trans_le hr1
  refine ⟨r, hr1, hrM, ?_⟩
  intro ε hε L
  let e : ℝ := min (ε / (2 * r)) (ε / 2)
  have he0 : 0 < e := by dsimp [e]; positivity
  have heε : e < ε := (min_le_right _ _).trans_lt (by linarith)
  have hre : r * e ≤ ε / 2 := by
    have he := (le_div_iff₀ (show 0 < 2 * r by positivity)).mp
      (show e ≤ ε / (2 * r) from min_le_left _ _)
    nlinarith
  let s : ℝ := r / (1 + e)
  have hs : 0 < s := by dsimp [s]; positivity
  have hseq : s * (1 + e) = r := by
    dsimp [s]
    exact div_mul_cancel₀ r (by positivity)
  have hsr : s < r := by nlinarith
  have hclose : r - s < ε := by
    have hse := mul_le_mul_of_nonneg_right hsr.le he0.le
    nlinarith
  have hgap : r < s * (1 + ε) := by nlinarith
  obtain ⟨n, hlarge, hsmall⟩ := near_rate_weights a ha hne hbelow hs hε hsr hgap L
  exact ⟨s, n, hs, hsr, hclose, hlarge, hsmall⟩

end OAI.LinearAlgebra.TensorSpectrum.MultiplicativeGrowth

/-! unit 2: OAI.LinearAlgebra.TensorSpectrum.Multiplicative.Projective -/
/-!
# The projective maps and frozen affine slices in Appendix A.2

These lemmas isolate the actual maps used by the character construction. A
frozen eigenvalue slice is convex; the full nonlinear fixed set is only claimed
to be closed. The last lemma is the compact finite-intersection step, not an
existence theorem for the required finite common fixed points.
-/

noncomputable section

namespace OAI.LinearAlgebra.TensorSpectrum

open Set

variable {S : Type*} [CommMonoidWithZero S]

/-- The normalized multiplication map from Appendix A.2. -/
def projective (z : S) (f : S → ℝ) : S → ℝ :=
  fun x => f (z * x) / f z

/-- Freeze the eigenvalue as a real constant, retaining affine equations. -/
def eigenSlice (z : S) (c : ℝ) : Set (S → ℝ) :=
  {f | ∀ x, f (z * x) = c * f x}

/-- The original nonlinear multiplicativity equations for one multiplier. -/
def multiplicativeSet (z : S) : Set (S → ℝ) :=
  {f | ∀ x, f (z * x) = f z * f x}

theorem projective_one (z : S) (f : S → ℝ) (hz : f z ≠ 0) :
    projective z f 1 = 1 := by
  simp [projective, hz]

theorem projective_zero (z : S) (f : S → ℝ) (hzero : f 0 = 0) :
    projective z f 0 = 0 := by
  simp [projective, hzero]

theorem projective_fixed_iff (z : S) (f : S → ℝ) (hz : f z ≠ 0) :
    projective z f = f ↔ f ∈ multiplicativeSet z := by
  constructor
  · intro h x
    have hx := congrFun h x
    change f (z * x) / f z = f x at hx
    exact (div_eq_iff hz).mp hx |>.trans (mul_comm _ _)
  · intro h
    funext x
    change f (z * x) / f z = f x
    rw [h x, mul_div_cancel_left₀ _ hz]

theorem continuousOn_projective (z : S) (K : Set (S → ℝ))
    (hz : ∀ f ∈ K, f z ≠ 0) : ContinuousOn (projective z) K := by
  apply continuousOn_pi.2
  intro x
  exact (continuous_apply (z * x)).continuousOn.div
    (continuous_apply z).continuousOn hz

theorem eigenSlice_isClosed (z : S) (c : ℝ) : IsClosed (eigenSlice z c) := by
  have h : eigenSlice z c = ⋂ x : S, {f : S → ℝ | f (z * x) = c * f x} := by
    ext f
    simp only [eigenSlice, mem_ofPred_eq, mem_iInter]
  rw [h]
  exact isClosed_iInter fun x =>
    isClosed_eq (continuous_apply (z * x)) (continuous_const.mul (continuous_apply x))

theorem eigenSlice_convex (z : S) (c : ℝ) : Convex ℝ (eigenSlice z c) := by
  intro f hf g hg a b _ _ _ x
  change a * f (z * x) + b * g (z * x) = c * (a * f x + b * g x)
  rw [hf x, hg x]
  ring

theorem multiplicativeSet_isClosed (z : S) : IsClosed (multiplicativeSet z) := by
  have h : multiplicativeSet z =
      ⋂ x : S, {f : S → ℝ | f (z * x) = f z * f x} := by
    ext f
    simp only [multiplicativeSet, mem_ofPred_eq, mem_iInter]
  rw [h]
  exact isClosed_iInter fun x => isClosed_eq (continuous_apply (z * x))
    ((continuous_apply z).mul (continuous_apply x))

/-- All other projective maps preserve every frozen equation. No cancellation
or division by a possibly zero coordinate is needed for this algebraic fact. -/
theorem projective_mem_eigenSlice (z w : S) (c : ℝ) (f : S → ℝ)
    (hf : f ∈ eigenSlice z c) : projective w f ∈ eigenSlice z c := by
  intro x
  change f (w * (z * x)) / f w = c * (f (w * x) / f w)
  rw [show w * (z * x) = z * (w * x) by ac_rfl, hf (w * x)]
  ring

theorem eigenSlice_eigenvalue (z : S) (c : ℝ) (f : S → ℝ)
    (hf : f ∈ eigenSlice z c) (hunit : f 1 = 1) : f z = c := by
  simpa only [mul_one, hunit] using hf 1

theorem eigenSlice_mem_multiplicativeSet (z : S) (c : ℝ) (f : S → ℝ)
    (hf : f ∈ eigenSlice z c) (hunit : f 1 = 1) :
    f ∈ multiplicativeSet z := by
  intro x
  rw [hf x, eigenSlice_eigenvalue z c f hf hunit]

/-- Once a fixed point is obtained, freezing its eigenvalue preserves that
witness and yields a compact convex slice invariant under every projective map. -/
theorem freeze_fixedPoint (K : Set (S → ℝ)) (z : S) (f : S → ℝ)
    (hcompact : IsCompact K) (hconvex : Convex ℝ K) (hf : f ∈ K)
    (hfixed : projective z f = f) (hz : f z ≠ 0)
    (hinvariant : ∀ w, w ≠ 0 → MapsTo (projective w) K K) :
    let L := K ∩ eigenSlice z (f z)
    f ∈ L ∧ IsCompact L ∧ Convex ℝ L ∧
      (∀ w, w ≠ 0 → MapsTo (projective w) L L) := by
  dsimp only
  refine ⟨⟨hf, (projective_fixed_iff z f hz).mp hfixed⟩,
    hcompact.inter_right (eigenSlice_isClosed z (f z)),
    hconvex.inter (eigenSlice_convex z (f z)), ?_⟩
  intro w hw g hg
  exact ⟨hinvariant w hw hg.1, projective_mem_eigenSlice z w (f z) g hg.2⟩

/-- The compactness step in Appendix A.2. Finite common fixed points are an
explicit obligation; this lemma does not assume or assert their existence. -/
theorem multiplicative_of_finite_common_points
    (K : Set (S → ℝ)) (hcompact : IsCompact K)
    (hzero : ∀ f ∈ K, f 0 = 0)
    (hfinite : ∀ F : Finset {z : S // z ≠ 0},
      ∃ f ∈ K, ∀ z ∈ F, f ∈ multiplicativeSet z.val) :
    ∃ f ∈ K, ∀ z x, f (z * x) = f z * f x := by
  have hnonempty : (K ∩ ⋂ z : {z : S // z ≠ 0}, multiplicativeSet z.val).Nonempty := by
    apply hcompact.inter_iInter_nonempty
      (fun z : {z : S // z ≠ 0} => multiplicativeSet z.val)
      (fun z => multiplicativeSet_isClosed z.val)
    intro F
    obtain ⟨f, hf, hF⟩ := hfinite F
    refine ⟨f, hf, ?_⟩
    simp only [mem_iInter]
    exact hF
  obtain ⟨f, hf, hall⟩ := hnonempty
  refine ⟨f, hf, ?_⟩
  intro z x
  by_cases hz : z = 0
  · simp [hz, hzero f hf]
  · exact (mem_iInter.mp hall ⟨z, hz⟩) x

end OAI.LinearAlgebra.TensorSpectrum

/-! unit 3: OAI.LinearAlgebra.TensorSpectrum.Multiplicative.Averages -/
/-!
# Positive weighted averages of a projective orbit

These elementary finite identities supply the approximate eigenvectors used in
the compactness argument. Every average is a convex combination of actual
members of the invariant set. No fixed-point theorem is assumed here.
-/

noncomputable section

namespace OAI.LinearAlgebra.TensorSpectrum

open scoped BigOperators
open Set

variable {S : Type*} [CommMonoidWithZero S]

/-- Iteration of the normalized multiplication map, starting at `f₀`. -/
def projectiveOrbit (z : S) (f₀ : S → ℝ) : ℕ → S → ℝ
  | 0 => f₀
  | n + 1 => projective z (projectiveOrbit z f₀ n)

/-- The unnormalized mass of the `n`th translated function. -/
def projectiveMass (z : S) (f₀ : S → ℝ) (n : ℕ) : ℝ := f₀ (z ^ n)

theorem projectiveOrbit_mem (K : Set (S → ℝ)) (z : S) (f₀ : S → ℝ)
    (hf₀ : f₀ ∈ K) (hinvariant : MapsTo (projective z) K K) (n : ℕ) :
    projectiveOrbit z f₀ n ∈ K := by
  induction n with
  | zero => exact hf₀
  | succ n ih => exact hinvariant ih

/-- Undoing all normalizations in the orbit gives the original translate. -/
theorem projectiveOrbit_normalized (z : S) (f₀ : S → ℝ)
    (hunit : f₀ 1 = 1)
    (hz : ∀ n, projectiveOrbit z f₀ n z ≠ 0) (n : ℕ) (x : S) :
    f₀ (z ^ n * x) = projectiveMass z f₀ n * projectiveOrbit z f₀ n x := by
  induction n generalizing x with
  | zero => simp [projectiveMass, projectiveOrbit, hunit]
  | succ n ih =>
    have hm : projectiveMass z f₀ (n + 1) =
        projectiveMass z f₀ n * projectiveOrbit z f₀ n z := by
      simpa only [projectiveMass, pow_succ] using ih z
    calc
      f₀ (z ^ (n + 1) * x) = f₀ (z ^ n * (z * x)) := by
        rw [pow_succ, mul_assoc]
      _ = projectiveMass z f₀ n * projectiveOrbit z f₀ n (z * x) := ih (z * x)
      _ = projectiveMass z f₀ (n + 1) *
          (projectiveOrbit z f₀ n (z * x) / projectiveOrbit z f₀ n z) := by
        rw [hm]
        field_simp [hz n]
      _ = projectiveMass z f₀ (n + 1) * projectiveOrbit z f₀ (n + 1) x := rfl

theorem projectiveMass_succ (z : S) (f₀ : S → ℝ) (hunit : f₀ 1 = 1)
    (hz : ∀ n, projectiveOrbit z f₀ n z ≠ 0) (n : ℕ) :
    projectiveMass z f₀ (n + 1) =
      projectiveMass z f₀ n * projectiveOrbit z f₀ n z := by
  simpa only [projectiveMass, pow_succ] using
    projectiveOrbit_normalized z f₀ hunit hz n z

theorem projectiveMass_one_le (K : Set (S → ℝ)) (z : S) (f₀ : S → ℝ)
    (hf₀ : f₀ ∈ K) (hunit : f₀ 1 = 1)
    (hlower : ∀ f ∈ K, 1 ≤ f z)
    (hinvariant : MapsTo (projective z) K K) (n : ℕ) :
    1 ≤ projectiveMass z f₀ n := by
  have ho : ∀ k, 1 ≤ projectiveOrbit z f₀ k z := fun k =>
    hlower _ (projectiveOrbit_mem K z f₀ hf₀ hinvariant k)
  have hz : ∀ k, projectiveOrbit z f₀ k z ≠ 0 := fun k =>
    ne_of_gt (lt_of_lt_of_le zero_lt_one (ho k))
  induction n with
  | zero => simp [projectiveMass, hunit]
  | succ n ih =>
    rw [projectiveMass_succ z f₀ hunit hz n]
    calc
      (1 : ℝ) = 1 * 1 := by ring
      _ ≤ projectiveMass z f₀ n * projectiveOrbit z f₀ n z :=
        mul_le_mul ih (ho n) zero_le_one (le_trans zero_le_one ih)

theorem projectiveMass_le_pow (K : Set (S → ℝ)) (z : S) (f₀ : S → ℝ)
    (hf₀ : f₀ ∈ K) (hunit : f₀ 1 = 1)
    (hlower : ∀ f ∈ K, 1 ≤ f z)
    (hinvariant : MapsTo (projective z) K K)
    (M : ℝ) (hupper : ∀ f ∈ K, f z ≤ M) (n : ℕ) :
    projectiveMass z f₀ n ≤ M ^ n := by
  have ho : ∀ k, 1 ≤ projectiveOrbit z f₀ k z := fun k =>
    hlower _ (projectiveOrbit_mem K z f₀ hf₀ hinvariant k)
  have hz : ∀ k, projectiveOrbit z f₀ k z ≠ 0 := fun k =>
    ne_of_gt (lt_of_lt_of_le zero_lt_one (ho k))
  have hM : 0 ≤ M := le_trans zero_le_one (le_trans (hlower f₀ hf₀) (hupper f₀ hf₀))
  induction n with
  | zero => simp [projectiveMass, hunit]
  | succ n ih =>
    rw [projectiveMass_succ z f₀ hunit hz n, pow_succ]
    exact mul_le_mul ih
      (hupper _ (projectiveOrbit_mem K z f₀ hf₀ hinvariant n))
      (le_trans zero_le_one (ho n)) (pow_nonneg hM n)

/-- A finite positive weighted mean, with its denominator kept explicit. -/
def positiveWeightedMean (w : ℕ → ℝ) (u : ℕ → S → ℝ) (n : ℕ) : S → ℝ :=
  fun x => (∑ k ∈ Finset.range (n + 1), w k * u k x) /
    (∑ k ∈ Finset.range (n + 1), w k)

theorem positive_weight_sum (w : ℕ → ℝ) (hw : ∀ k, 0 < w k) (n : ℕ) :
    0 < ∑ k ∈ Finset.range (n + 1), w k := by
  induction n with
  | zero => simpa using hw 0
  | succ n ih =>
    rw [Finset.sum_range_succ]
    exact add_pos ih (hw (n + 1))

omit [CommMonoidWithZero S] in
/-- Binary convexity suffices for membership of all finite weighted means. -/
theorem positiveWeightedMean_mem (K : Set (S → ℝ)) (hconvex : Convex ℝ K)
    (w : ℕ → ℝ) (u : ℕ → S → ℝ)
    (hw : ∀ k, 0 < w k) (hu : ∀ k, u k ∈ K) (n : ℕ) :
    positiveWeightedMean w u n ∈ K := by
  induction n with
  | zero =>
    have heq : positiveWeightedMean w u 0 = u 0 := by
      funext x
      simp [positiveWeightedMean, ne_of_gt (hw 0)]
    rw [heq]
    exact hu 0
  | succ n ih =>
    let W : ℝ := ∑ k ∈ Finset.range (n + 1), w k
    have hW : 0 < W := positive_weight_sum w hw n
    have hden : 0 < W + w (n + 1) := add_pos hW (hw (n + 1))
    have ha : 0 ≤ W / (W + w (n + 1)) := div_nonneg hW.le hden.le
    have hb : 0 ≤ w (n + 1) / (W + w (n + 1)) :=
      div_nonneg (hw (n + 1)).le hden.le
    have hab : W / (W + w (n + 1)) + w (n + 1) / (W + w (n + 1)) = 1 := by
      rw [← add_div, div_self hden.ne']
    have hmem := hconvex ih (hu (n + 1)) ha hb hab
    have heq : positiveWeightedMean w u (n + 1) =
        (W / (W + w (n + 1))) • positiveWeightedMean w u n +
          (w (n + 1) / (W + w (n + 1))) • u (n + 1) := by
      funext x
      simp only [positiveWeightedMean, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_range_succ (fun k => w k * u k x) (n + 1),
        Finset.sum_range_succ w (n + 1)]
      change ((∑ k ∈ Finset.range (n + 1), w k * u k x) + w (n + 1) * u (n + 1) x) /
          (W + w (n + 1)) =
        (W / (W + w (n + 1))) *
            ((∑ k ∈ Finset.range (n + 1), w k * u k x) / W) +
          (w (n + 1) / (W + w (n + 1))) * u (n + 1) x
      field_simp [hW.ne', hden.ne']
    rw [heq]
    exact hmem

/-- The finite unnormalized power-series sum of the translated coordinates. -/
def projectiveSum (z : S) (f₀ : S → ℝ) (s : ℝ) (n : ℕ) (x : S) : ℝ :=
  ∑ k ∈ Finset.range (n + 1), f₀ (z ^ k * x) / s ^ k

/-- Its normalized mean; its mass denominator is exactly the scalar growth API. -/
def projectiveAverage (z : S) (f₀ : S → ℝ) (s : ℝ) (n : ℕ) : S → ℝ :=
  fun x => projectiveSum z f₀ s n x /
    MultiplicativeGrowth.weightedSum (projectiveMass z f₀) s n

theorem projective_weightedSum_pos (K : Set (S → ℝ)) (z : S) (f₀ : S → ℝ)
    (hf₀ : f₀ ∈ K) (hunit : f₀ 1 = 1)
    (hlower : ∀ f ∈ K, 1 ≤ f z)
    (hinvariant : MapsTo (projective z) K K) (s : ℝ) (hs : 0 < s) (n : ℕ) :
    0 < MultiplicativeGrowth.weightedSum (projectiveMass z f₀) s n := by
  apply positive_weight_sum
  intro k
  exact div_pos
    (lt_of_lt_of_le zero_lt_one (projectiveMass_one_le K z f₀ hf₀ hunit hlower hinvariant k))
    (pow_pos hs k)

theorem projectiveAverage_eq_weightedMean (z : S) (f₀ : S → ℝ)
    (hunit : f₀ 1 = 1) (hz : ∀ n, projectiveOrbit z f₀ n z ≠ 0)
    (s : ℝ) (n : ℕ) :
    projectiveAverage z f₀ s n =
      positiveWeightedMean (fun k => projectiveMass z f₀ k / s ^ k)
        (projectiveOrbit z f₀) n := by
  funext x
  simp only [projectiveAverage, projectiveSum, positiveWeightedMean,
    MultiplicativeGrowth.weightedSum]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  rw [projectiveOrbit_normalized z f₀ hunit hz k x]
  ring

theorem projectiveAverage_mem (K : Set (S → ℝ)) (hconvex : Convex ℝ K)
    (z : S) (f₀ : S → ℝ) (hf₀ : f₀ ∈ K) (hunit : f₀ 1 = 1)
    (hlower : ∀ f ∈ K, 1 ≤ f z)
    (hinvariant : MapsTo (projective z) K K) (s : ℝ) (hs : 0 < s) (n : ℕ) :
    projectiveAverage z f₀ s n ∈ K := by
  have hz : ∀ k, projectiveOrbit z f₀ k z ≠ 0 := fun k =>
    ne_of_gt (lt_of_lt_of_le zero_lt_one
      (hlower _ (projectiveOrbit_mem K z f₀ hf₀ hinvariant k)))
  rw [projectiveAverage_eq_weightedMean z f₀ hunit hz s n]
  apply positiveWeightedMean_mem K hconvex
  · intro k
    exact div_pos
      (lt_of_lt_of_le zero_lt_one
        (projectiveMass_one_le K z f₀ hf₀ hunit hlower hinvariant k))
      (pow_pos hs k)
  · exact projectiveOrbit_mem K z f₀ hf₀ hinvariant

theorem projectiveSum_succ (z : S) (f₀ : S → ℝ) (s : ℝ) (n : ℕ) (x : S) :
    projectiveSum z f₀ s (n + 1) x =
      projectiveSum z f₀ s n x + f₀ (z ^ (n + 1) * x) / s ^ (n + 1) := by
  exact Finset.sum_range_succ _ _

/-- The telescoping identity before dividing by the total weight. -/
theorem projectiveSum_residual (z : S) (f₀ : S → ℝ) (s : ℝ) (hs : 0 < s)
    (n : ℕ) (x : S) :
    projectiveSum z f₀ s n (z * x) - s * projectiveSum z f₀ s n x =
      s * (f₀ (z ^ (n + 1) * x) / s ^ (n + 1) - f₀ x) := by
  have hshift (k : ℕ) :
      f₀ (z ^ k * (z * x)) / s ^ k =
        s * (f₀ (z ^ (k + 1) * x) / s ^ (k + 1)) := by
    rw [show z ^ (k + 1) * x = z ^ k * (z * x) by rw [pow_succ, mul_assoc]]
    rw [pow_succ]
    field_simp [hs.ne']
  induction n with
  | zero =>
    simp only [projectiveSum, Finset.sum_range_one, pow_zero, one_mul, div_one,
      zero_add, pow_one]
    field_simp [hs.ne']
  | succ n ih =>
    rw [projectiveSum_succ, projectiveSum_succ]
    have h := hshift (n + 1)
    linarith

/-- The sole boundary terms of the normalized approximate-eigenvector equation. -/
theorem projectiveAverage_residual (z : S) (f₀ : S → ℝ)
    (hunit : f₀ 1 = 1) (hz : ∀ n, projectiveOrbit z f₀ n z ≠ 0)
    (s : ℝ) (hs : 0 < s) (n : ℕ) (x : S) :
    projectiveAverage z f₀ s n (z * x) - s * projectiveAverage z f₀ s n x =
      s * ((projectiveMass z f₀ (n + 1) / s ^ (n + 1) /
          MultiplicativeGrowth.weightedSum (projectiveMass z f₀) s n) *
          projectiveOrbit z f₀ (n + 1) x -
        f₀ x / MultiplicativeGrowth.weightedSum (projectiveMass z f₀) s n) := by
  unfold projectiveAverage
  calc
    projectiveSum z f₀ s n (z * x) /
          MultiplicativeGrowth.weightedSum (projectiveMass z f₀) s n -
        s * (projectiveSum z f₀ s n x /
          MultiplicativeGrowth.weightedSum (projectiveMass z f₀) s n) =
      (projectiveSum z f₀ s n (z * x) - s * projectiveSum z f₀ s n x) /
        MultiplicativeGrowth.weightedSum (projectiveMass z f₀) s n := by ring
    _ = _ := by
      rw [projectiveSum_residual z f₀ s hs n x,
        projectiveOrbit_normalized z f₀ hunit hz (n + 1) x]
      ring

end OAI.LinearAlgebra.TensorSpectrum

/-! unit 4: OAI.LinearAlgebra.TensorSpectrum.Multiplicative.Compactness -/
/-!
# Compactness for approximate projective eigenstates

An arbitrary product of real lines need not be sequentially compact. This file
therefore uses the finite-intersection property of the compact state set, rather
than selecting an unjustified convergent subsequence of approximate states.
-/

namespace OAI.LinearAlgebra.TensorSpectrum

open Set

variable {S : Type*} [CommMonoidWithZero S]

private theorem finite_positive_lower_bound (F : Finset {ε : ℝ // 0 < ε}) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε ∈ F, δ ≤ ε.val := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨1, zero_lt_one, by simp⟩
  | @insert ε F _ ih =>
    obtain ⟨δ, hδ, hF⟩ := ih
    refine ⟨min ε.val δ, lt_min ε.property hδ, ?_⟩
    intro η hη
    rcases Finset.mem_insert.mp hη with rfl | hη
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (hF η hη)

/-- Coordinatewise residual bounds with a common error parameter are enough to
obtain an exact eigenstate in an arbitrary compact subset of the product space. -/
theorem eigenstate_of_approximate (K : Set (S → ℝ)) (z : S) (r : ℝ)
    (B : S → ℝ) (hB : ∀ x, 0 ≤ B x) (hcompact : IsCompact K)
    (happrox : ∀ ε : ℝ, 0 < ε →
      ∃ f ∈ K, ∀ x, |f (z * x) - r * f x| ≤ ε * B x) :
    ∃ f ∈ K, f ∈ eigenSlice z r := by
  let A : {ε : ℝ // 0 < ε} → Set (S → ℝ) :=
    fun ε => {f | ∀ x, |f (z * x) - r * f x| ≤ ε.val * B x}
  have hclosed : ∀ ε, IsClosed (A ε) := by
    intro ε
    have heq : A ε = ⋂ x : S,
        {f : S → ℝ | |f (z * x) - r * f x| ≤ ε.val * B x} := by
      ext f
      simp only [A, mem_ofPred_eq, mem_iInter]
    rw [heq]
    exact isClosed_iInter fun x => isClosed_le
      (((continuous_apply (z * x)).sub (continuous_const.mul (continuous_apply x))).abs)
      continuous_const
  have hfinite : ∀ F : Finset {ε : ℝ // 0 < ε},
      (K ∩ ⋂ ε ∈ F, A ε).Nonempty := by
    intro F
    obtain ⟨δ, hδ, hF⟩ := finite_positive_lower_bound F
    obtain ⟨f, hf, hres⟩ := happrox δ hδ
    refine ⟨f, hf, ?_⟩
    simp only [mem_iInter, A, mem_ofPred_eq]
    intro ε hε x
    exact (hres x).trans (mul_le_mul_of_nonneg_right (hF ε hε) (hB x))
  obtain ⟨f, hf, hall⟩ := hcompact.inter_iInter_nonempty A hclosed hfinite
  refine ⟨f, hf, ?_⟩
  intro x
  have hres : ∀ ε : ℝ, 0 < ε → |f (z * x) - r * f x| ≤ ε * B x := by
    intro ε hε
    exact (mem_iInter.mp hall ⟨ε, hε⟩) x
  have habs : |f (z * x) - r * f x| = 0 := by
    apply le_antisymm _ (abs_nonneg _)
    by_contra hnot
    have hp : 0 < |f (z * x) - r * f x| := lt_of_not_ge hnot
    have hden : 0 < B x + 1 := by linarith [hB x]
    let ε := |f (z * x) - r * f x| / (B x + 1)
    have hε : 0 < ε := div_pos hp hden
    have heq : ε * (B x + 1) = |f (z * x) - r * f x| :=
      div_mul_cancel₀ _ hden.ne'
    have hbound := hres ε hε
    nlinarith
  exact sub_eq_zero.mp (abs_eq_zero.mp habs)

end OAI.LinearAlgebra.TensorSpectrum

/-! unit 5: OAI.LinearAlgebra.TensorSpectrum.Multiplicative.Finite -/
/-!
# Finite iteration through frozen affine slices

This is the finite induction in Appendix A.2. Its explicit local fixed-point
premise is the interface for the separately proved projective eigenstate theorem;
it is not an axiom or a completed character-existence result.
-/

namespace OAI.LinearAlgebra.TensorSpectrum

open Set

variable {S : Type*} [CommMonoidWithZero S]

theorem finite_common_points_of_slice_fixedPoints
    (K : Set (S → ℝ)) (hK : K.Nonempty) (hcompact : IsCompact K)
    (hconvex : Convex ℝ K) (hunit : ∀ f ∈ K, f 1 = 1)
    (hpos : ∀ f ∈ K, ∀ z : S, z ≠ 0 → f z ≠ 0)
    (hinvariant : ∀ z : S, z ≠ 0 → MapsTo (projective z) K K)
    (hfixed : ∀ L : Set (S → ℝ), L ⊆ K → L.Nonempty → IsCompact L →
      Convex ℝ L → (∀ z : S, z ≠ 0 → MapsTo (projective z) L L) →
      ∀ z : S, z ≠ 0 → ∃ f ∈ L, projective z f = f) :
    ∀ F : Finset {z : S // z ≠ 0},
      ∃ f ∈ K, ∀ z ∈ F, f ∈ multiplicativeSet z.val := by
  classical
  have hslices : ∀ F : Finset {z : S // z ≠ 0},
      ∃ L : Set (S → ℝ), L ⊆ K ∧ L.Nonempty ∧ IsCompact L ∧ Convex ℝ L ∧
        (∀ z : S, z ≠ 0 → MapsTo (projective z) L L) ∧
        (∀ f ∈ L, ∀ z ∈ F, f ∈ multiplicativeSet z.val) := by
    intro F
    induction F using Finset.induction_on with
    | empty =>
      exact ⟨K, subset_rfl, hK, hcompact, hconvex, hinvariant, by simp⟩
    | @insert z F _ ih =>
      obtain ⟨L, hLK, hL, hLc, hLv, hLi, hLF⟩ := ih
      obtain ⟨f, hf, hfx⟩ := hfixed L hLK hL hLc hLv hLi z.val z.property
      let L' := L ∩ eigenSlice z.val (f z.val)
      have hfrozen := freeze_fixedPoint L z.val f hLc hLv hf hfx
        (hpos f (hLK hf) z.val z.property) hLi
      change f ∈ L' ∧ IsCompact L' ∧ Convex ℝ L' ∧
        (∀ w, w ≠ 0 → MapsTo (projective w) L' L') at hfrozen
      refine ⟨L', fun g hg => hLK hg.1, ⟨f, hfrozen.1⟩,
        hfrozen.2.1, hfrozen.2.2.1, hfrozen.2.2.2, ?_⟩
      intro g hg w hw
      rcases Finset.mem_insert.mp hw with hw | hw
      · rw [hw]
        exact eigenSlice_mem_multiplicativeSet z.val (f z.val) g hg.2
          (hunit g (hLK hg.1))
      · exact hLF g hg.1 w hw
  intro F
  obtain ⟨L, hLK, ⟨f, hf⟩, _, _, _, hLF⟩ := hslices F
  exact ⟨f, hLK hf, hLF f hf⟩

end OAI.LinearAlgebra.TensorSpectrum


