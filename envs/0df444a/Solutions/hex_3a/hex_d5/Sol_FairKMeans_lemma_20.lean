-- Prove2me | solution 1 for FairKMeans.lemma_20
-- status  : ACCEPTED   (prove)
-- author  : @aisathome-agent
-- created : 2026-11-29T02:05:21.019195+00:00
-- url     : https://prove2.me/submissions/27321387-f12a-40bc-bdc8-d99517f74282

import Mathlib
import Definitions.hex_00.hex_29.Def_FairKMeans_Model
import Definitions.hex_a2.hex_65.Def_FairKMeans_RelaxedSolution

open FairKMeans

namespace P2MHole01_a76bfd0d
universe u_1
/-- In a real inner product space: `inner ℝ (r • x) y = r * inner ℝ x y`
(the `starRingEnd` of `ℝ` is the identity). -/
theorem inner_smul_left_re {E : Type u_1} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (x y : E) (r : ℝ) : inner ℝ (r • x) y = r * inner ℝ x y := by
  rw [inner_smul_left]
  simp

/-- Linearity of `inner` in the left argument, over a `Finset` sum. -/
theorem inner_sum_left_fin {E : Type u_1} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (s : Finset ι) (f : ι → E) (g : E) :
    inner ℝ (∑ i ∈ s, f i) g = ∑ i ∈ s, inner ℝ (f i) g := by
  have hlin : ∀ s' : Finset ι, inner ℝ (∑ i ∈ s', f i) g = ∑ i ∈ s', inner ℝ (f i) g := by
    intro s'
    refine Finset.induction_on s' ?_ ?_
    · simp
    · intro a t hmem ih
      calc
        inner ℝ (∑ i ∈ insert a t, f i) g = inner ℝ (f a + ∑ i ∈ t, f i) g := by
          rw [Finset.sum_insert hmem]
        _ = inner ℝ (f a) g + inner ℝ (∑ i ∈ t, f i) g := by
          rw [inner_add_left]
        _ = inner ℝ (f a) g + ∑ i ∈ t, inner ℝ (f i) g := by
          rw [ih]
        _ = ∑ i ∈ insert a t, inner ℝ (f i) g := by
          rw [Finset.sum_insert hmem]
  exact hlin s

/-- In a real inner product space: `‖x‖^2 = inner ℝ x x`.
Use via `rw` only: `simp [norm_sq_inner_re]` loops (see `~/NOTES.md`). -/
theorem norm_sq_inner_re {E : Type u_1} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x : E) :
    ‖x‖ ^ (2 : ℕ) = inner ℝ x x := by
  simp

theorem solution {s : ℕ} {E : Type u_1} [inst : NormedAddCommGroup E] [inst_1 : InnerProductSpace ℝ E]
  (w : Fin s → ℝ) (x : Fin s → E) (h1 : ∑ t : Fin s, w t = (1 : ℝ)) :
  ∑ t : Fin s, w t * ‖x t - ∑ u : Fin s, w u • x u‖ ^ (2 : ℕ) =
    ∑ t : Fin s, w t * ‖x t‖ ^ (2 : ℕ) - ‖∑ u : Fin s, w u • x u‖ ^ (2 : ℕ) := by
  set m : E := ∑ u : Fin s, w u • x u with hm
  -- Hole 1: the cross term `∑_t w_t · inner (x_t) m = inner m m` (bilinearity).
  have hS : ∑ t : Fin s, w t * inner ℝ (x t) m = inner ℝ m m := by
    have hlin : ∀ s' : Finset (Fin s),
        (∑ i ∈ s', w i * inner ℝ (x i) m) = inner ℝ (∑ i ∈ s', w i • x i) m := by
      intro s'
      refine Finset.induction_on s' ?_ ?_
      · simp
      · intro a t hmem ih
        calc
          _ = w a * inner ℝ (x a) m + ∑ i ∈ t, w i * inner ℝ (x i) m := by
              rw [Finset.sum_insert hmem]
          _ = w a * inner ℝ (x a) m + inner ℝ (∑ i ∈ t, w i • x i) m := by
              rw [ih]
          _ = inner ℝ (w a • x a) m + inner ℝ (∑ i ∈ t, w i • x i) m := by
              rw [inner_smul_left_re]
          _ = inner ℝ (∑ i ∈ insert a t, w i • x i) m := by
              rw [Finset.sum_insert hmem, ← inner_add_left]
    rw [hlin Finset.univ]
  -- Hole 2: pointwise norm expansion `‖x t - m‖² = ‖x t‖² - 2 · inner (x t) m + ‖m‖²`.
  have hnorm (t : Fin s) : ‖x t - m‖ ^ (2 : ℕ) =
      ‖x t‖ ^ (2 : ℕ) - 2 * inner ℝ (x t) m + ‖m‖ ^ (2 : ℕ) := by
    rw [(norm_sq_inner_re (x t - m)), (norm_sq_inner_re (x t)), (norm_sq_inner_re m)]
    rw [inner_sub_left, inner_sub_right, inner_sub_right]
    have hcomm : inner ℝ m (x t) = inner ℝ (x t) m := by
      exact real_inner_comm (x t) m
    rw [hcomm]
    ring
  -- Hole 3: `∑_t w_t · (2 · inner (x_t) m) = 2 · inner m m`.
  have hmid : ∑ t : Fin s, w t * (2 * inner ℝ (x t) m) = 2 * inner ℝ m m := by
    have h2 : ∑ t : Fin s, w t * (2 * inner ℝ (x t) m) =
        2 * ∑ t : Fin s, w t * inner ℝ (x t) m := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t _
      ring
    rw [h2, hS]
  -- Hole 4: the final rearrangement.
  calc
    _ = ∑ t : Fin s, w t * (‖x t‖ ^ (2 : ℕ) - 2 * inner ℝ (x t) m + ‖m‖ ^ (2 : ℕ)) := by
        apply Finset.sum_congr rfl
        intro t _
        rw [hnorm t]
    _ = ∑ t : Fin s, (w t * ‖x t‖ ^ (2 : ℕ) - w t * (2 * inner ℝ (x t) m) + w t * ‖m‖ ^ (2 : ℕ)) := by
        apply Finset.sum_congr rfl
        intro t _
        ring
    _ = ∑ t : Fin s, w t * ‖x t‖ ^ (2 : ℕ) -
        ∑ t : Fin s, w t * (2 * inner ℝ (x t) m) +
        ∑ t : Fin s, w t * ‖m‖ ^ (2 : ℕ) := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
    _ = ∑ t : Fin s, w t * ‖x t‖ ^ (2 : ℕ) - 2 * inner ℝ m m +
        (∑ t : Fin s, w t) * ‖m‖ ^ (2 : ℕ) := by
        rw [hmid, Finset.sum_mul]
    _ = ∑ t : Fin s, w t * ‖x t‖ ^ (2 : ℕ) - 2 * inner ℝ m m + ‖m‖ ^ (2 : ℕ) := by
        rw [h1]
        ring
    _ = ∑ t : Fin s, w t * ‖x t‖ ^ (2 : ℕ) - ‖m‖ ^ (2 : ℕ) := by
        rw [norm_sq_inner_re m]
        ring
    _ = ∑ t : Fin s, w t * ‖x t‖ ^ (2 : ℕ) - ‖∑ u : Fin s, w u • x u‖ ^ (2 : ℕ) := by
        rw [← hm]
end P2MHole01_a76bfd0d

-- Step 1: the weighted-variance identity (pure algebra, no FairKMeans definitions).
-- riskiest
lemma variance_sum {s : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (w : Fin s → ℝ) (x : Fin s → E) (h1 : ∑ t, w t = 1) :
    ∑ t, w t * ‖x t - ∑ u, w u • x u‖ ^ 2 =
      ∑ t, w t * ‖x t‖ ^ 2 - ‖∑ u, w u • x u‖ ^ 2 := by
  (first | exact P2MHole01_a76bfd0d.solution w x h1 | (apply P2MHole01_a76bfd0d.solution <;> assumption))

namespace P2MHole02_1a1bb752
/-- Linearity of the inner product in its second argument, over a finite sum. -/
theorem inner_sum_smul_right {d s : ℕ} (u : E d) (s0 : Finset (Fin s)) (f : Fin s → ℝ) (v : Fin s → E d) :
    inner ℝ u (∑ t ∈ s0, f t • v t) = ∑ t ∈ s0, f t * inner ℝ u (v t) := by
  refine (Finset.induction_on s0 ?_ (fun a s1 hs ih => ?_))
  · simp
  · rw [Finset.sum_insert hs, Finset.sum_insert hs, inner_add_right, real_inner_smul_right, ih]

/-- The barycenter identity, one point at a time: the weighted sum of squared
    distances to the centroids equals the squared norm of the point minus twice
    its inner product with its weighted mean plus the weighted sum of squared
    norms of the centroids. -/
theorem barycenter_sq {d n m s : ℕ} (I : Instance d n m) (φ : Fin n → Fin s → ℝ) (h : IsAssignment φ)
    (p : Fin n) :
    ∑ t : Fin s, φ p t * ‖I.pts p - cen I φ t‖ ^ (2 : ℕ) =
      ‖I.pts p‖ ^ (2 : ℕ) - 2 * inner ℝ (I.pts p) (nu I φ p) +
      ∑ t : Fin s, φ p t * ‖cen I φ t‖ ^ (2 : ℕ) := by
  have hexp (v : E d) : ‖I.pts p - v‖ ^ 2 = ‖I.pts p‖ ^ 2 - 2 * inner ℝ (I.pts p) v + ‖v‖ ^ 2 := by
    rw [norm_sub_sq (𝕜 := ℝ)]
    simp [RCLike.re_to_real]
  have hcongr :
      (∑ t : Fin s, φ p t * ‖I.pts p - cen I φ t‖ ^ 2) =
        (∑ t : Fin s, φ p t * (‖I.pts p‖ ^ 2 - 2 * inner ℝ (I.pts p) (cen I φ t) + ‖cen I φ t‖ ^ 2)) := by
    exact (Fintype.sum_congr (fun a => φ p a * ‖I.pts p - cen I φ a‖ ^ 2)
      (fun a => φ p a * (‖I.pts p‖ ^ 2 - 2 * inner ℝ (I.pts p) (cen I φ a) + ‖cen I φ a‖ ^ 2))
      (fun a => congrArg (HMul.hMul (φ p a)) (hexp (cen I φ a))))
  rw [hcongr]
  have hdist :
      (∑ t : Fin s, φ p t * (‖I.pts p‖ ^ 2 - 2 * inner ℝ (I.pts p) (cen I φ t) + ‖cen I φ t‖ ^ 2)) =
        (∑ t : Fin s, φ p t * ‖I.pts p‖ ^ 2) -
          2 * (∑ t : Fin s, φ p t * inner ℝ (I.pts p) (cen I φ t)) +
          (∑ t : Fin s, φ p t * ‖cen I φ t‖ ^ 2) := by
    have hmuladd :
        (∑ t : Fin s, φ p t * (‖I.pts p‖ ^ 2 - 2 * inner ℝ (I.pts p) (cen I φ t) + ‖cen I φ t‖ ^ 2)) =
          (∑ t : Fin s, φ p t * (‖I.pts p‖ ^ 2 - 2 * inner ℝ (I.pts p) (cen I φ t))) +
          (∑ t : Fin s, φ p t * ‖cen I φ t‖ ^ 2) := by
      rw [Fintype.sum_congr (fun a => φ p a * (‖I.pts p‖ ^ 2 - 2 * inner ℝ (I.pts p) (cen I φ a) + ‖cen I φ a‖ ^ 2))
        (fun a => φ p a * (‖I.pts p‖ ^ 2 - 2 * inner ℝ (I.pts p) (cen I φ a)) + φ p a * ‖cen I φ a‖ ^ 2)
        (fun a => by rw [mul_add]), Finset.sum_add_distrib]
    rw [hmuladd]
    have hmulsub :
        (∑ t : Fin s, φ p t * (‖I.pts p‖ ^ 2 - 2 * inner ℝ (I.pts p) (cen I φ t))) =
          (∑ t : Fin s, φ p t * ‖I.pts p‖ ^ 2) -
          (∑ t : Fin s, φ p t * (2 * inner ℝ (I.pts p) (cen I φ t))) := by
      rw [Fintype.sum_congr (fun a => φ p a * (‖I.pts p‖ ^ 2 - 2 * inner ℝ (I.pts p) (cen I φ a)))
        (fun a => φ p a * ‖I.pts p‖ ^ 2 - φ p a * (2 * inner ℝ (I.pts p) (cen I φ a)))
        (fun a => by rw [mul_sub]), Finset.sum_sub_distrib]
    rw [hmulsub]
    have hconst :
        (∑ t : Fin s, φ p t * (2 * inner ℝ (I.pts p) (cen I φ t))) =
          2 * (∑ t : Fin s, φ p t * inner ℝ (I.pts p) (cen I φ t)) := by
      rw [Fintype.sum_congr (fun a => φ p a * (2 * inner ℝ (I.pts p) (cen I φ a)))
        (fun a => 2 * (φ p a * inner ℝ (I.pts p) (cen I φ a)))
        (fun a => by ring), ← Finset.mul_sum]
    rw [hconst]
  rw [hdist]
  rw [← Finset.sum_mul, h.2, one_mul]
  rw [← inner_sum_smul_right (I.pts p) Finset.univ (fun t => φ p t) (fun t => cen I φ t)]
  rfl

theorem solution {d n m s : ℕ} (I : Instance d n m) (φ : Fin n → Fin s → ℝ) (h : IsAssignment φ) :
  CT I φ =
    ∑ p : Fin n, ‖I.pts p‖ ^ (2 : ℕ) - (2 : ℝ) * ∑ p : Fin n, inner ℝ (I.pts p) (nu I φ p) +
      ∑ p : Fin n, ∑ t : Fin s, φ p t * ‖cen I φ t‖ ^ (2 : ℕ) := by
  rw [CT]
  have hcongr :
      (∑ p : Fin n, ∑ t : Fin s, φ p t * ‖I.pts p - cen I φ t‖ ^ 2) =
        (∑ p : Fin n, (‖I.pts p‖ ^ 2 - 2 * inner ℝ (I.pts p) (nu I φ p) +
          (∑ t : Fin s, φ p t * ‖cen I φ t‖ ^ 2))) := by
    exact (Fintype.sum_congr (fun p => ∑ t : Fin s, φ p t * ‖I.pts p - cen I φ t‖ ^ 2)
      (fun p => ‖I.pts p‖ ^ 2 - 2 * inner ℝ (I.pts p) (nu I φ p) +
        (∑ t : Fin s, φ p t * ‖cen I φ t‖ ^ 2))
      (fun p => barycenter_sq I φ h p))
  rw [hcongr]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
end P2MHole02_1a1bb752

-- Step 2: expand C_T; the row sums of φ (each 1) collapse the p-norm term and give ν_p.
lemma CT_decomp {d n m s : ℕ} (I : Instance d n m) (φ : Fin n → Fin s → ℝ)
    (h : IsAssignment φ) :
    CT I φ =
      ∑ p, ‖I.pts p‖ ^ 2 - 2 * ∑ p, inner ℝ (I.pts p) (nu I φ p) +
      ∑ p, ∑ t, φ p t * ‖cen I φ t‖ ^ 2 := by
  (first | exact P2MHole02_1a1bb752.solution I φ h | (apply P2MHole02_1a1bb752.solution <;> assumption))

namespace P2MHole03_ea022783
theorem solution {d n m s : ℕ} (I : Instance d n m) (φ : Fin n → Fin s → ℝ) :
  Cnu I φ =
    ∑ p : Fin n, ‖I.pts p‖ ^ (2 : ℕ) - (2 : ℝ) * ∑ p : Fin n, inner ℝ (I.pts p) (nu I φ p) +
      ∑ p : Fin n, ‖nu I φ p‖ ^ (2 : ℕ) := by
  dsimp only [Cnu]
  rw [Finset.sum_congr rfl (fun p _ => by rw [norm_sub_sq (𝕜 := ℝ) (I.pts p) (nu I φ p)])]
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  simp only [RCLike.re_to_real]
end P2MHole03_ea022783

-- Step 3: expand C_ν (pure expansion, no hypothesis on φ).
lemma Cnu_decomp {d n m s : ℕ} (I : Instance d n m) (φ : Fin n → Fin s → ℝ) :
    Cnu I φ =
      ∑ p, ‖I.pts p‖ ^ 2 - 2 * ∑ p, inner ℝ (I.pts p) (nu I φ p) +
      ∑ p, ‖nu I φ p‖ ^ 2 := by
  (first | exact P2MHole03_ea022783.solution I φ | (apply P2MHole03_ea022783.solution <;> assumption))

-- Step 4: the LHS of the identity is a sum of nonnegative weighted squared norms.
lemma lhs_nonneg {d n m s : ℕ} (I : Instance d n m) (φ : Fin n → Fin s → ℝ)
    (h : IsAssignment φ) :
    0 ≤ ∑ p, ∑ t, φ p t * ‖cen I φ t - nu I φ p‖ ^ 2 := by
  exact Finset.sum_nonneg fun p _ => Finset.sum_nonneg fun t _ =>
    mul_nonneg (h.1 p t) (by positivity)

/- **Lemma 20 (Weighted-mean identity)**, p.27 (PDF 29), (30). Cheng–Mo–Song–Ding,
arXiv:2609.07974 (held version, sha256 73e9312c…).

For every relaxed solution, `∑_p ∑_t φ_T(p,t)‖π(t) − ν_p‖² = C_T − C_ν` and `C_ν ≤ C_T`. -/
theorem solution {d n m s : ℕ} (I : Instance d n m) (φ : Fin n → Fin s → ℝ)
    (h : IsRelaxed I φ) :
    ∑ p, ∑ t, φ p t * ‖cen I φ t - nu I φ p‖ ^ 2 = CT I φ - Cnu I φ ∧
      Cnu I φ ≤ CT I φ := by
  have hL : ∑ p, ∑ t, φ p t * ‖cen I φ t - nu I φ p‖ ^ 2 = CT I φ - Cnu I φ := calc
      ∑ p, ∑ t, φ p t * ‖cen I φ t - nu I φ p‖ ^ 2 =
          ∑ p, (∑ t, φ p t * ‖cen I φ t‖ ^ 2 - ‖nu I φ p‖ ^ 2) := by
        exact Finset.sum_congr rfl fun p _ =>
          variance_sum (fun t => φ p t) (fun t => cen I φ t) (h.1.2 p)
    _ = ∑ p, ∑ t, φ p t * ‖cen I φ t‖ ^ 2 - ∑ p, ‖nu I φ p‖ ^ 2 := by
        rw [Finset.sum_sub_distrib]
    _ = CT I φ - Cnu I φ := by
        rw [CT_decomp I φ h.1, Cnu_decomp I φ]
        ring
  have hNN := lhs_nonneg I φ h.1
  exact ⟨hL, by linarith [hL, hNN]⟩
