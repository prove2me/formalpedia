-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.entry_13_6_1_y3
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-06T03:53:46.436499+00:00
-- url     : https://prove2.me/submissions/a29fa110-bad6-4564-b72a-995650559d4a

import Definitions.hex_cb.hex_38.Def_RamanujanLostNotebook_PartI_ch13_ch13Falling
import Definitions.hex_9f.hex_ac.Def_RamanujanLostNotebook_PartI_ch13_ch13OddLambert
import Definitions.hex_26.hex_77.Def_RamanujanLostNotebook_PartI_ch13_ch13Partitions
import Definitions.hex_1d.hex_04.Def_RamanujanLostNotebook_PartI_ch13_ch13Rec
import Definitions.hex_e7.hex_65.Def_RamanujanLostNotebook_PartI_ch13_ch13ThetaScaled
import Definitions.hex_b1.hex_7e.Def_RamanujanLostNotebook_PartI_ch13_ch13Y
import Definitions.hex_bb.hex_c3.Def_RamanujanLostNotebook_PartI_ch13_ch13YVec
import Definitions.hex_07.hex_a4.Def_RamanujanLostNotebook_PartI_shared_qPoch
import Definitions.hex_24.hex_2d.Def_RamanujanLostNotebook_PartI_shared_thetaPsi
import Definitions.hex_06.hex_ce.Def_RNotes_Foundation_JacobiWeightedCubeBilateral
import Definitions.hex_81.hex_94.Def_RNotes_PartII_Chapter04_Entry_4_2_7
import Definitions.hex_9a.hex_7e.Def_RNotes_PartI_Chapter02_ProductDerivative
import Mathlib

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.entry_13_6_1_y3`

Title: Explicit recursive coefficient y3.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 13, Entry 13.6.1, p. 285, eq. (13.1.4).
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
namespace RamanujanLostNotebook.PartI

open scoped BigOperators Topology
open Filter

private def y3Exp (m n : ℤ) : ℕ := (n*n+m*n).toNat

private noncomputable def y3Term (m : ℤ) (k : ℕ) (n : ℤ) (z : ℂ) : ℂ :=
  (-1 : ℂ)^n * (n : ℂ)^k * z^(y3Exp m n)

private noncomputable def y3Moment (m : ℤ) (k : ℕ) (z : ℂ) : ℂ :=
  ∑' n : ℤ, y3Term m k n z

private theorem y3_exp_bounds (m n : ℤ) (hm : m = 0 ∨ m = 1) :
    0 ≤ n*n+m*n ∧ n.natAbs ≤ y3Exp m n + 1 ∧
      y3Exp m n ≤ n.natAbs^2+n.natAbs := by
  let N := n.natAbs
  have hn : n = (N : ℤ) ∨ n = -(N : ℤ) := Int.natAbs_eq n
  have hN : (0 : ℤ) ≤ (N : ℤ) := by positivity
  have hNN : (N : ℤ) ≤ (N : ℤ)^2 := by
    by_cases h : N = 0
    · simp [h]
    · have h1 : (1 : ℤ) ≤ (N : ℤ) := by omega
      nlinarith only [mul_nonneg hN (sub_nonneg.mpr h1)]
  have h0 : 0 ≤ n*n+m*n := by
    rcases hm with rfl | rfl <;> rcases hn with h | h <;>
      rw [h] <;> nlinarith only [hN, hNN]
  have hc : (y3Exp m n : ℤ) = n*n+m*n := Int.toNat_of_nonneg h0
  have hl : (N : ℤ) ≤ (y3Exp m n : ℤ)+1 := by
    rw [hc]
    rcases hm with rfl | rfl <;> rcases hn with h | h <;>
      rw [h] <;> nlinarith only [hN, hNN, sq_nonneg ((N : ℤ)-1)]
  have hu : (y3Exp m n : ℤ) ≤ (N : ℤ)^2+(N : ℤ) := by
    rw [hc]
    rcases hm with rfl | rfl <;> rcases hn with h | h <;>
      rw [h] <;> nlinarith only [hN]
  refine ⟨h0, ?_, ?_⟩
  · change N ≤ y3Exp m n + 1
    exact_mod_cast hl
  · change y3Exp m n ≤ N^2+N
    exact_mod_cast hu

private theorem y3_norm_int (n : ℤ) : ‖(n : ℂ)‖ = (n.natAbs : ℝ) := by
  have h := Int.natAbs_eq n
  generalize hN : n.natAbs = N at h ⊢
  rcases h with h | h <;> rw [h] <;> simp [Complex.norm_natCast]

private noncomputable def y3Major (k : ℕ) (n : ℤ) : ℝ :=
  (n.natAbs : ℝ)^k * (1/2 : ℝ)^n.natAbs

private theorem y3_major_summable (k : ℕ) : Summable (y3Major k) := by
  have h : Summable (fun n : ℕ => (n : ℝ)^k * (1/2 : ℝ)^n) :=
    summable_pow_mul_geometric_of_norm_lt_one k (r := (1/2 : ℝ)) (by norm_num)
  apply Summable.of_nat_of_neg_add_one
  · simpa only [y3Major, Int.natAbs_natCast] using h
  · have he (n : ℕ) : (-( (n : ℤ)+1)).natAbs = n+1 := by
      rw [← Nat.cast_one, ← Nat.cast_add, Int.natAbs_neg, Int.natAbs_natCast]
    simpa only [y3Major, he] using (summable_nat_add_iff 1).2 h

private theorem y3_pow_bound (z : ℂ) (hz : ‖z‖ ≤ 1/2)
    (a b c : ℕ) (h : b ≤ a+c) :
    ‖z‖^a ≤ 2^c * (1/2 : ℝ)^b := by
  calc
    ‖z‖^a ≤ (1/2 : ℝ)^a := pow_le_pow_left₀ (norm_nonneg z) hz _
    _ = 2^c * (1/2 : ℝ)^(a+c) := by
      rw [pow_add, mul_left_comm, ← mul_pow]
      norm_num
    _ ≤ 2^c * (1/2 : ℝ)^b :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) h)
        (by positivity)

private theorem y3_summable (z : ℂ) (hz : ‖z‖ ≤ 1/2)
    (m : ℤ) (hm : m = 0 ∨ m = 1) (k : ℕ) :
    Summable (fun n : ℤ => y3Term m k n z) := by
  apply ((y3_major_summable k).mul_left 2).of_norm_bounded
  intro n
  have h := y3_pow_bound z hz (y3Exp m n) n.natAbs 1
    (y3_exp_bounds m n hm).2.1
  simp only [y3Term, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow,
    one_mul, norm_pow, y3_norm_int, y3Major]
  calc
    (n.natAbs : ℝ)^k * ‖z‖^(y3Exp m n) ≤
        (n.natAbs : ℝ)^k * (2^1 * (1/2 : ℝ)^n.natAbs) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

private theorem y3_deriv_bound (z : ℂ) (hz : ‖z‖ ≤ 1/2)
    (m : ℤ) (hm : m = 0 ∨ m = 1) (k : ℕ) (n : ℤ) :
    ‖(-1 : ℂ)^n * (n : ℂ)^k *
      (y3Exp m n : ℂ) * z^(y3Exp m n-1)‖ ≤
        4 * (y3Major (k+2) n + y3Major (k+1) n) := by
  have hB := y3_exp_bounds m n hm
  have hN : n.natAbs ≤ (y3Exp m n-1)+2 := by omega
  have hp := y3_pow_bound z hz (y3Exp m n-1) n.natAbs 2 hN
  have he : (y3Exp m n : ℝ) ≤ (n.natAbs : ℝ)^2 + (n.natAbs : ℝ) := by
    exact_mod_cast hB.2.2
  simp only [norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul,
    norm_pow, y3_norm_int, Complex.norm_natCast]
  calc
    _ ≤ (n.natAbs : ℝ)^k * ((n.natAbs : ℝ)^2+(n.natAbs : ℝ)) *
        (2^2 * (1/2 : ℝ)^n.natAbs) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left he (by positivity)
      · exact hp
      · positivity
      · positivity
    _ = _ := by simp only [y3Major, pow_add]; ring

/-- Termwise differentiation on the open disk of radius 1/2. -/
private theorem y3_hasDeriv (z : ℂ) (hz : ‖z‖ < 1/2)
    (m : ℤ) (hm : m = 0 ∨ m = 1) (k : ℕ) :
    HasDerivAt (y3Moment m k)
      (∑' n : ℤ, (-1 : ℂ)^n * (n : ℂ)^k *
        (y3Exp m n : ℂ) * z^(y3Exp m n-1)) z := by
  have hs : z ∈ Metric.ball (0 : ℂ) (1/2 : ℝ) := by
    simpa [Metric.mem_ball, dist_zero_right] using hz
  unfold y3Moment
  refine hasDerivAt_tsum_of_isPreconnected
    (g := fun n : ℤ => y3Term m k n)
    (g' := fun (n : ℤ) (w : ℂ) => (-1 : ℂ)^n * (n : ℂ)^k *
      (y3Exp m n : ℂ) * w^(y3Exp m n-1))
    (((y3_major_summable (k+2)).add (y3_major_summable (k+1))).mul_left 4)
    Metric.isOpen_ball (convex_ball (0 : ℂ) (1/2 : ℝ)).isPreconnected
    ?_ ?_ hs (y3_summable z hz.le m hm k) hs
  · intro n w hw
    change HasDerivAt (fun y : ℂ => (-1 : ℂ)^n * (n : ℂ)^k * y^(y3Exp m n))
      ((-1 : ℂ)^n * (n : ℂ)^k * (y3Exp m n : ℂ) * w^(y3Exp m n-1)) w
    simpa only [mul_assoc] using
      (hasDerivAt_pow (y3Exp m n) w).const_mul ((-1 : ℂ)^n * (n : ℂ)^k)
  · intro n w hw
    have hw' : ‖w‖ ≤ 1/2 := by
      exact le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hw)
    exact y3_deriv_bound w hw' m hm k n

private theorem y3_mul_deriv (z : ℂ) (hz : ‖z‖ < 1/2)
    (m : ℤ) (hm : m = 0 ∨ m = 1) (k : ℕ) :
    z * deriv (y3Moment m k) z =
      (∑' n : ℤ, (-1 : ℂ)^n *
        ((n : ℂ)^k * ((n : ℂ)^2+(m : ℂ)*(n : ℂ))) * z^(y3Exp m n)) := by
  rw [(y3_hasDeriv z hz m hm k).deriv, ← tsum_mul_left]
  apply tsum_congr
  intro n
  have he : (y3Exp m n : ℂ) = (n : ℂ)^2+(m : ℂ)*(n : ℂ) := by
    have h : (y3Exp m n : ℤ) = n*n+m*n :=
      Int.toNat_of_nonneg (y3_exp_bounds m n hm).1
    have h' := congrArg (fun x : ℤ => (x : ℂ)) h
    push_cast at h'
    simpa [pow_two] using h'
  rw [← he]
  by_cases h0 : y3Exp m n = 0
  · simp [h0]
  · have hp : z^(y3Exp m n-1)*z = z^(y3Exp m n) := by
      rw [← pow_succ]
      congr 1
      omega
    calc
      _ = (-1 : ℂ)^n * ((n : ℂ)^k * (y3Exp m n : ℂ)) *
          (z^(y3Exp m n-1)*z) := by ring
      _ = _ := by rw [hp]

/-- Linearity for polynomials of degree at most three, with convergence
    supplied by the common moment estimate. -/
private theorem y3_poly (z : ℂ) (hz : ‖z‖ ≤ 1/2)
    (m : ℤ) (hm : m = 0 ∨ m = 1) (a b c d : ℂ) :
    (∑' n : ℤ, (-1 : ℂ)^n *
      (a+b*(n : ℂ)+c*(n : ℂ)^2+d*(n : ℂ)^3) * z^(y3Exp m n)) =
        a*y3Moment m 0 z+b*y3Moment m 1 z+
          c*y3Moment m 2 z+d*y3Moment m 3 z := by
  have h0 := (y3_summable z hz m hm 0).mul_left a
  have h1 := (y3_summable z hz m hm 1).mul_left b
  have h2 := (y3_summable z hz m hm 2).mul_left c
  have h3 := (y3_summable z hz m hm 3).mul_left d
  calc
    _ = ∑' n : ℤ, (a*y3Term m 0 n z+b*y3Term m 1 n z+
        c*y3Term m 2 n z+d*y3Term m 3 n z) := by
      apply tsum_congr
      intro n
      simp only [y3Term, pow_zero, pow_one]
      ring
    _ = _ := by
      rw [((h0.add h1).add h2).tsum_add h3, (h0.add h1).tsum_add h2,
        h0.tsum_add h1]
      simp only [tsum_mul_left, y3Moment]

private theorem y3_sign_neg (n : ℤ) :
    (-1 : ℂ)^(-n) = (-1 : ℂ)^n := by
  rw [zpow_neg, ← inv_zpow]
  norm_num

private theorem y3_anti (m : ℤ) (f : ℤ → ℂ)
    (hf : ∀ n, f (-m-n) = -f n) : (∑' n : ℤ, f n) = 0 := by
  let e : ℤ ≃ ℤ :=
    { toFun := fun n => -m-n
      invFun := fun n => -m-n
      left_inv := by
        intro n
        change -m-(-m-n) = n
        ring
      right_inv := by
        intro n
        change -m-(-m-n) = n
        ring }
  have h := e.tsum_eq f
  change (∑' n : ℤ, f (-m-n)) = (∑' n : ℤ, f n) at h
  simp_rw [hf] at h
  rw [tsum_neg] at h
  linear_combination (-1/2 : ℂ)*h

private theorem y3_reflect_exp (m n : ℤ) :
    y3Exp m (-m-n) = y3Exp m n := by
  unfold y3Exp
  congr 1
  ring

private theorem y3_M01 (z : ℂ) : y3Moment 0 1 z = 0 := by
  unfold y3Moment
  apply y3_anti 0
  intro n
  simp only [y3Term, neg_zero, zero_sub, y3_sign_neg, Int.cast_neg, pow_one]
  have he : y3Exp 0 (-n) = y3Exp 0 n := by simpa using y3_reflect_exp 0 n
  rw [he]
  ring

private theorem y3_M10 (z : ℂ) : y3Moment 1 0 z = 0 := by
  unfold y3Moment
  apply y3_anti 1
  intro n
  have hs : (-1 : ℂ)^(-1-n : ℤ) = -((-1 : ℂ)^n) := by
    rw [sub_eq_add_neg, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), y3_sign_neg n]
    norm_num
  simp only [y3Term, y3_reflect_exp, hs, pow_zero]
  ring

private theorem y3_M12 (z : ℂ) (hz : ‖z‖ ≤ 1/2) :
    y3Moment 1 2 z = -y3Moment 1 1 z := by
  have h : (∑' n : ℤ, (-1 : ℂ)^n *
      (0+1*(n : ℂ)+1*(n : ℂ)^2+0*(n : ℂ)^3) * z^(y3Exp 1 n)) = 0 := by
    apply y3_anti 1
    intro n
    have hs : (-1 : ℂ)^(-1-n : ℤ) = -((-1 : ℂ)^n) := by
      rw [sub_eq_add_neg, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), y3_sign_neg n]
      norm_num
    simp only [y3_reflect_exp, hs, Int.cast_sub, Int.cast_neg, Int.cast_one]
    ring
  rw [y3_poly z hz 1 (Or.inr rfl)] at h
  simp only [zero_mul, one_mul, zero_add, add_zero] at h
  linear_combination h

/-- The shift n ↦ n-s reduces every theta sum needed below to
    a polynomial moment of the square or forward triangular exponent. -/
private theorem y3_shift_poly (z : ℂ) (hz : ‖z‖ ≤ 1/2)
    (m b s : ℤ) (k e d : ℕ) (hb : b = 0 ∨ b = 1)
    (hm : m = b+2*s) (he : (e : ℤ) = s*s+b*s+(d : ℤ))
    (a0 a1 a2 a3 : ℂ)
    (hpoly : ∀ n : ℤ, ch13Falling (n-s) k =
      a0+a1*(n : ℂ)+a2*(n : ℂ)^2+a3*(n : ℂ)^3) :
    ch13ThetaScaled m k e z =
      (-1 : ℂ)^(-s) * z^d *
        (a0*y3Moment b 0 z+a1*y3Moment b 1 z+
          a2*y3Moment b 2 z+a3*y3Moment b 3 z) := by
  let S : ℤ ≃ ℤ :=
    { toFun := fun n => n-s
      invFun := fun n => n+s
      left_inv := by intro n; change n-s+s = n; ring
      right_inv := by intro n; change n+s-s = n; ring }
  unfold ch13ThetaScaled
  calc
    _ = ∑' n : ℤ, (-1 : ℂ)^(n-s)*ch13Falling (n-s) k *
        z^((n-s)*(n-s)+m*(n-s)+(e : ℤ)).toNat := by
      exact (S.tsum_eq (fun n : ℤ => (-1 : ℂ)^n*ch13Falling n k *
        z^(n*n+m*n+(e : ℤ)).toNat)).symm
    _ = ∑' n : ℤ, (((-1 : ℂ)^(-s)*z^d) *
        ((-1 : ℂ)^n*(a0+a1*(n : ℂ)+a2*(n : ℂ)^2+a3*(n : ℂ)^3) *
          z^(y3Exp b n))) := by
      apply tsum_congr
      intro n
      have hc : (y3Exp b n : ℤ) = n*n+b*n :=
        Int.toNat_of_nonneg (y3_exp_bounds b n hb).1
      have hI : (n-s)*(n-s)+m*(n-s)+(e : ℤ) =
          ((y3Exp b n+d : ℕ) : ℤ) := by
        push_cast
        rw [hc, hm, he]
        ring
      have hN := (congrArg Int.toNat hI).trans (Int.toNat_natCast _)
      change ((n-s)*(n-s)+m*(n-s)+(e : ℤ)).toNat = y3Exp b n+d at hN
      rw [hN, pow_add, hpoly, sub_eq_add_neg,
        zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
      ring
    _ = _ := by rw [tsum_mul_left, y3_poly z hz b hb]

private theorem y3_T20 (z : ℂ) (hz : ‖z‖ ≤ 1/2) :
    ch13ThetaScaled 2 0 1 z = -y3Moment 0 0 z := by
  have h := y3_shift_poly z hz 2 0 1 0 1 0 (Or.inl rfl)
    (by norm_num) (by norm_num) 1 0 0 0 (by
      intro n
      norm_num [ch13Falling])
  simpa [zpow_neg] using h

private theorem y3_T30 (z : ℂ) (hz : ‖z‖ ≤ 1/2) :
    ch13ThetaScaled 3 0 3 z = 0 := by
  have h := y3_shift_poly z hz 3 1 1 0 3 1 (Or.inr rfl)
    (by norm_num) (by norm_num) 1 0 0 0 (by
      intro n
      norm_num [ch13Falling])
  simpa [y3_M10, zpow_neg] using h

private theorem y3_T21 (z : ℂ) (hz : ‖z‖ ≤ 1/2) :
    ch13ThetaScaled 2 1 1 z = y3Moment 0 0 z := by
  have h := y3_shift_poly z hz 2 0 1 1 1 0 (Or.inl rfl)
    (by norm_num) (by norm_num) (-1) 1 0 0 (by
      intro n
      simp [ch13Falling, Finset.prod_range_succ, Int.cast_sub] <;> ring)
  simpa [y3_M01, zpow_neg] using h

private theorem y3_T11 (z : ℂ) (hz : ‖z‖ ≤ 1/2) :
    ch13ThetaScaled 1 1 0 z = y3Moment 1 1 z := by
  have h := y3_shift_poly z hz 1 1 0 1 0 0 (Or.inr rfl)
    (by norm_num) (by norm_num) 0 1 0 0 (by
      intro n
      simp [ch13Falling, Finset.prod_range_succ])
  simpa using h

private theorem y3_T12 (z : ℂ) (hz : ‖z‖ ≤ 1/2) :
    ch13ThetaScaled 1 2 0 z = -2*y3Moment 1 1 z := by
  have h := y3_shift_poly z hz 1 1 0 2 0 0 (Or.inr rfl)
    (by norm_num) (by norm_num) 0 (-1) 1 0 (by
      intro n
      norm_num [ch13Falling, Finset.prod_range_succ, Int.cast_sub] <;> ring)
  rw [y3_M12 z hz] at h
  simp only [neg_zero, zpow_zero, pow_zero, mul_one, one_mul, zero_mul,
    zero_add, add_zero] at h
  rw [h]
  ring

private theorem y3_T40 (z : ℂ) (hz : ‖z‖ ≤ 1/2) :
    ch13ThetaScaled 4 0 6 z = z^2*y3Moment 0 0 z := by
  have h := y3_shift_poly z hz 4 0 2 0 6 2 (Or.inl rfl)
    (by norm_num) (by norm_num) 1 0 0 0 (by
      intro n
      norm_num [ch13Falling])
  simpa [zpow_neg] using h

private theorem y3_T31 (z : ℂ) (hz : ‖z‖ ≤ 1/2) :
    ch13ThetaScaled 3 1 3 z = -z*y3Moment 1 1 z := by
  have h := y3_shift_poly z hz 3 1 1 1 3 1 (Or.inr rfl)
    (by norm_num) (by norm_num) (-1) 1 0 0 (by
      intro n
      simp [ch13Falling, Finset.prod_range_succ, Int.cast_sub] <;> ring)
  simpa [y3_M10, zpow_neg] using h

private theorem y3_T22 (z : ℂ) (hz : ‖z‖ ≤ 1/2) :
    ch13ThetaScaled 2 2 1 z = -(y3Moment 0 2 z+2*y3Moment 0 0 z) := by
  have h := y3_shift_poly z hz 2 0 1 2 1 0 (Or.inl rfl)
    (by norm_num) (by norm_num) 2 (-3) 1 0 (by
      intro n
      norm_num [ch13Falling, Finset.prod_range_succ, Int.cast_sub] <;> ring)
  rw [y3_M01] at h
  norm_num [zpow_neg] at h
  rw [h]
  ring

private theorem y3_T13 (z : ℂ) (hz : ‖z‖ ≤ 1/2) :
    ch13ThetaScaled 1 3 0 z =
      y3Moment 1 3 z+y3Moment 1 2 z+6*y3Moment 1 1 z := by
  have h := y3_shift_poly z hz 1 1 0 3 0 0 (Or.inr rfl)
    (by norm_num) (by norm_num) 0 2 (-3) 1 (by
      intro n
      norm_num [ch13Falling, Finset.prod_range_succ, Int.cast_sub] <;> ring)
  simp only [neg_zero, zpow_zero, pow_zero, mul_one, one_mul,
    zero_mul, zero_add] at h
  rw [h, y3_M12 z hz]
  ring

private theorem y3_D_product (z : ℂ) (hz : ‖z‖ < 1) :
    y3Moment 1 1 z = RNotes.qPochhammerInfinity (z^2) (z^2)^3 := by
  have hz2 : ‖z^2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg z) hz (by decide)
  change y3Moment 1 1 z = RNotes.eulerFunction (z^2)^3
  rw [RNotes.JacobiWeightedCube.eulerFunction_cube_bilateral (z^2) hz2]
  unfold y3Moment
  apply tsum_congr
  intro n
  have ht : (2 : ℤ)*(RNotes.thetaForwardExponent n : ℤ) = n*(n+1) := by
    rw [RNotes.thetaForwardExponent_cast, RNotes.thetaForwardInteger, mul_comm]
    exact Int.ediv_mul_cancel (Int.two_dvd_mul_add_one n)
  have he : y3Exp 1 n = 2*RNotes.thetaForwardExponent n := by
    have he' : n*n+1*n = ((2*RNotes.thetaForwardExponent n : ℕ) : ℤ) := by
      push_cast
      nlinarith only [ht]
    exact (congrArg Int.toNat he').trans (Int.toNat_natCast _)
  simp only [y3Term, pow_one, he, pow_mul,
    RNotes.JacobiWeightedCube.weightedTerm, Int.cast_negOnePow]

private theorem y3_B_product (z : ℂ) (hz0 : z ≠ 0) (hz : ‖z‖ < 1) :
    y3Moment 0 0 z =
      RNotes.qPochhammerInfinity z (z^2) * RNotes.qPochhammerInfinity z (z^2) *
        RNotes.qPochhammerInfinity (z^2) (z^2) := by
  have hr : z^2 = (-z)*(-z) := by ring
  have hz2 : ‖z^2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg z) hz (by decide)
  have hb : ‖(-z)*(-z)‖ < 1 := by rwa [← hr]
  have hh : y3Moment 0 0 z = RNotes.ramanujanTheta (-z) (-z) := by
    unfold y3Moment RNotes.ramanujanTheta
    apply tsum_congr
    intro n
    rw [RNotes.thetaTerm_eq_jacobiTerm_of_sq (-z) (-z) z
      (neg_ne_zero.mpr hz0) (neg_ne_zero.mpr hz0) hr n]
    have hd : -z/z = (-1 : ℂ) := by field_simp [hz0]
    rw [hd]
    have he : (y3Exp 0 n : ℤ) = n^2 := by
      unfold y3Exp
      rw [Int.toNat_of_nonneg (y3_exp_bounds 0 n (Or.inl rfl)).1]
      ring
    simp only [y3Term, pow_zero, mul_one]
    rw [← zpow_natCast, he]
  rw [hh, RNotes.ramanujanTheta_eq_thetaProduct (-z) (-z)
    (neg_ne_zero.mpr hz0) (neg_ne_zero.mpr hz0) hb]
  unfold RNotes.ramanujanThetaProduct
  rw [neg_neg, ← hr]

private theorem y3_psi (z : ℂ) :
    thetaPsi z = RNotes.PartII.Chapter01.Entry_1_6_6.psi z := by
  unfold thetaPsi RNotes.PartII.Chapter01.Entry_1_6_6.psi
    RNotes.PartII.Chapter01.Entry_1_6_6.psiTerm
  apply tsum_congr
  intro n
  have ht := RNotesQseries.two_mul_triangular n
  have he : n*(n+1)/2 = RNotesQseries.triangular n := by omega
  rw [he]

private theorem y3_lambert (z : ℂ) :
    z * RNotes.PartI.Chapter02.ProductDerivative.movingLambertSum 1 2 z =
      ch13OddLambert z := by
  rw [RNotes.PartI.Chapter02.ProductDerivative.mul_movingLambertSum 1 2 (by decide)]
  unfold ch13OddLambert
  apply tsum_congr
  intro n
  unfold RNotes.PartI.Chapter02.ProductDerivative.weightedLambertTerm
  have he : 1+2*n = 2*n+1 := by omega
  rw [he]
  push_cast
  ring

private def y3p0 : Fin 0 → Fin 1 := fun _ => 0
private def y3p1 : Fin 1 → Fin 2 := fun _ => 1
private def y3p20 : Fin 2 → Fin 3 := fun i => if i=0 then 2 else 0
private def y3p01 : Fin 2 → Fin 3 := fun i => if i=0 then 0 else 1
private def y3p300 : Fin 3 → Fin 4 := fun i => if i=0 then 3 else 0
private def y3p110 : Fin 3 → Fin 4 := fun i => if i=2 then 0 else 1
private def y3p001 : Fin 3 → Fin 4 := fun i => if i=2 then 1 else 0

private theorem y3_parts0 : ch13Partitions 0 = {y3p0} := by
  classical
  ext t
  constructor
  · intro _
    apply Finset.mem_singleton.mpr
    funext i
    exact Fin.elim0 i
  · intro _
    rw [ch13Partitions]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.sum_univ_zero _⟩

private theorem y3_parts1 : ch13Partitions 1 = {y3p1} := by
  classical
  ext t
  constructor
  · intro ht
    rw [ch13Partitions] at ht
    have hv : (t 0).val = 1 := by
      simpa only [Fin.sum_univ_one, Fin.val_zero, zero_add, one_mul] using
        (Finset.mem_filter.mp ht).2
    apply Finset.mem_singleton.mpr
    funext i
    have hi : i = 0 := Subsingleton.elim _ _
    subst i
    apply Fin.ext
    simpa [y3p1] using hv
  · intro ht
    rw [Finset.mem_singleton] at ht
    subst t
    norm_num [ch13Partitions, Fin.sum_univ_one, y3p1]

private theorem y3_parts2 : ch13Partitions 2 = {y3p20, y3p01} := by
  first
  | decide
  | classical
    ext t
    simp only [ch13Partitions, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton, Fin.sum_univ_two]
    constructor
    · intro h
      have h' : (t 0).val+2*(t 1).val = 2 := by simpa using h
      have hc : ((t 0).val=2 ∧ (t 1).val=0) ∨
          ((t 0).val=0 ∧ (t 1).val=1) := by omega
      rcases hc with ⟨h0,h1⟩ | ⟨h0,h1⟩
      · left
        funext i
        fin_cases i <;> apply Fin.ext <;> simp [y3p20, h0, h1]
      · right
        funext i
        fin_cases i <;> apply Fin.ext <;> simp [y3p01, h0, h1]
    · rintro (rfl | rfl) <;> norm_num [y3p20, y3p01]

private theorem y3_parts3 : ch13Partitions 3 = {y3p300, y3p110, y3p001} := by
  first
  | decide
  | classical
    ext t
    simp only [ch13Partitions, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton, Fin.sum_univ_three]
    constructor
    · intro h
      have h' : (t 0).val+2*(t 1).val+3*(t 2).val = 3 := by simpa using h
      have hc : ((t 0).val=3 ∧ (t 1).val=0 ∧ (t 2).val=0) ∨
          ((t 0).val=1 ∧ (t 1).val=1 ∧ (t 2).val=0) ∨
          ((t 0).val=0 ∧ (t 1).val=0 ∧ (t 2).val=1) := by omega
      rcases hc with ⟨h0,h1,h2⟩ | ⟨h0,h1,h2⟩ | ⟨h0,h1,h2⟩
      · left
        funext i
        fin_cases i <;> apply Fin.ext <;> simp [y3p300, h0, h1, h2]
      · right
        left
        funext i
        fin_cases i <;> apply Fin.ext <;> simp [y3p110, h0, h1, h2]
      · right
        right
        funext i
        fin_cases i <;> apply Fin.ext <;> simp [y3p001, h0, h1, h2]
    · rintro (rfl | rfl | rfl) <;> norm_num [y3p300, y3p110, y3p001]

private theorem y3_p20_ne : y3p20 ≠ y3p01 := by
  intro h
  have hh := congrArg (fun t : Fin 2 → Fin 3 => (t 0).val) h
  change (2 : ℕ) = 0 at hh
  omega

private theorem y3_p300_ne110 : y3p300 ≠ y3p110 := by
  intro h
  have hh := congrArg (fun t : Fin 3 → Fin 4 => (t 0).val) h
  change (3 : ℕ) = 1 at hh
  omega

private theorem y3_p300_ne001 : y3p300 ≠ y3p001 := by
  intro h
  have hh := congrArg (fun t : Fin 3 → Fin 4 => (t 0).val) h
  change (3 : ℕ) = 0 at hh
  omega

private theorem y3_p110_ne001 : y3p110 ≠ y3p001 := by
  intro h
  have hh := congrArg (fun t : Fin 3 → Fin 4 => (t 0).val) h
  change (1 : ℕ) = 0 at hh
  omega

private theorem y3_p300_notMem : y3p300 ∉ ({y3p110,y3p001} : Finset (Fin 3 → Fin 4)) := by
  simp [y3_p300_ne110, y3_p300_ne001]

private theorem y3_rec1 (z : ℂ) :
    ch13Rec z (fun _ => 0) 1 = -ch13ThetaScaled 2 0 1 z/(1-z) := by
  classical
  norm_num [ch13Rec, Finset.sum_range_succ, y3_parts0, y3_parts1, y3p1,
    Fin.sum_univ_zero, Fin.sum_univ_one, Fin.prod_univ_zero, Fin.prod_univ_one,
    qPoch, Finset.prod_range_succ, Nat.factorial] <;> ring

private theorem y3_rec2 (z : ℂ) (y : ℕ → ℂ) (h2 : y 2 = 0) :
    ch13Rec z y 2 =
      ch13ThetaScaled 3 0 3 z/((1-z)*(1-z^2))+
      y 1*ch13ThetaScaled 2 1 1 z/(1-z)+
      y 1^2*ch13ThetaScaled 1 2 0 z/2 := by
  classical
  norm_num [ch13Rec, Finset.sum_range_succ, y3_parts0, y3_parts1, y3_parts2,
    Finset.sum_pair, y3_p20_ne, y3p1, y3p20, y3p01,
    Fin.sum_univ_zero, Fin.sum_univ_one, Fin.sum_univ_two,
    Fin.prod_univ_zero, Fin.prod_univ_one, Fin.prod_univ_two,
    qPoch, Finset.prod_range_succ, Nat.factorial, h2, pow_succ] <;> ring_nf

private theorem y3_rec3 (z : ℂ) (y : ℕ → ℂ) (h2 : y 2 = 0) (h3 : y 3 = 0) :
    ch13Rec z y 3 =
      -ch13ThetaScaled 4 0 6 z/((1-z)*(1-z^2)*(1-z^3))-
      y 1*ch13ThetaScaled 3 1 3 z/((1-z)*(1-z^2))-
      y 1^2*ch13ThetaScaled 2 2 1 z/(2*(1-z))-
      y 1^3*ch13ThetaScaled 1 3 0 z/6 := by
  classical
  have h3000 : y3p300 0 = 3 := by decide
  have h3001 : y3p300 1 = 0 := by decide
  have h3002 : y3p300 2 = 0 := by decide
  have h1100 : y3p110 0 = 1 := by decide
  have h1101 : y3p110 1 = 1 := by decide
  have h1102 : y3p110 2 = 0 := by decide
  have h0010 : y3p001 0 = 0 := by decide
  have h0011 : y3p001 1 = 0 := by decide
  have h0012 : y3p001 2 = 1 := by decide
  norm_num [ch13Rec, Finset.sum_range_succ, y3_parts0, y3_parts1, y3_parts2,
    y3_parts3, Finset.sum_insert y3_p300_notMem, Finset.sum_pair,
    y3_p20_ne, y3_p110_ne001, y3p1, y3p20, y3p01,
    h3000, h3001, h3002, h1100, h1101, h1102, h0010, h0011, h0012,
    Fin.sum_univ_zero, Fin.sum_univ_one, Fin.sum_univ_two, Fin.sum_univ_three,
    Fin.prod_univ_zero, Fin.prod_univ_one, Fin.prod_univ_two, Fin.prod_univ_three,
    qPoch, Finset.prod_range_succ, Nat.factorial, h2, h3, pow_succ] <;> ring_nf

private theorem y3_main (z : ℂ) (hz0 : z ≠ 0) (hz : ‖z‖ < 1/2) :
    thetaPsi z ≠ 0 ∧
      ch13Y z 3 = (z+z^3)/((1-z)*(1-z^2)*(1-z^3)*thetaPsi z^2)-
        ch13OddLambert z/((1-z)^3*thetaPsi z^6) := by
  have hz1 : ‖z‖ < 1 := by linarith
  have hz2 : ‖z^2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg z) hz1 (by decide)
  let E : ℂ := RNotes.qPochhammerInfinity (z^2) (z^2)
  let O : ℂ := RNotes.qPochhammerInfinity z (z^2)
  let U : ℂ := RNotes.PartI.Chapter02.ProductDerivative.movingLambertSum 1 2 z
  let V : ℂ := RNotes.PartI.Chapter02.ProductDerivative.movingLambertSum 2 2 z
  have hE : E ≠ 0 := RNotes.eulerPochhammerInfinity_ne_zero (z^2) hz2
  have hO : O ≠ 0 := RNotes.PartII.Chapter04.Entry_4_2_7.oddProduct_ne_zero z hz1
  have hP (k : ℕ) (hk : 0 < k) : 1-z^k ≠ 0 := by
    intro h
    have he : z^k = 1 := (sub_eq_zero.mp h).symm
    have hh : ‖z^k‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg z) hz1 (by omega)
    rw [he, norm_one] at hh
    exact (lt_irrefl (1 : ℝ)) hh
  have hP1 : 1-z ≠ 0 := by simpa using hP 1 (by decide)
  have hP2 := hP 2 (by decide)
  have hP3 := hP 3 (by decide)
  have hpsi : thetaPsi z = E/O := by
    rw [y3_psi]
    exact (RNotes.PartII.Chapter04.Entry_4_2_7.specializedProductQuotient_eq_psi z hz1).symm
  have hB : y3Moment 0 0 z = O*O*E := y3_B_product z hz0 hz1
  have hD : y3Moment 1 1 z = E^3 := y3_D_product z hz1
  have hD0 : y3Moment 1 1 z ≠ 0 := by rw [hD]; exact pow_ne_zero _ hE
  have hED : HasDerivAt (fun w : ℂ => RNotes.qPochhammerInfinity (w^2) (w^2))
      (-E*V) z :=
    RNotes.PartI.Chapter02.ProductDerivative.hasDerivAt_qPochhammerInfinity_moving
      2 2 (by decide) (by decide) hz1
  have hOD : HasDerivAt (fun w : ℂ => RNotes.qPochhammerInfinity w (w^2))
      (-O*U) z := by
    have h : HasDerivAt
        (fun w : ℂ => RNotes.qPochhammerInfinity (w^1) (w^2))
        (-RNotes.qPochhammerInfinity (z^1) (z^2)*U) z :=
      RNotes.PartI.Chapter02.ProductDerivative.hasDerivAt_qPochhammerInfinity_moving
        1 2 (by decide) (by decide) hz1
    change HasDerivAt (fun w : ℂ => RNotes.qPochhammerInfinity w (w^2))
      (-RNotes.qPochhammerInfinity z (z^2)*U) z
    simpa only [pow_one] using h
  have hnear : ∀ᶠ w : ℂ in 𝓝 z, ‖w‖ < 1 :=
    (isOpen_lt continuous_norm continuous_const).mem_nhds hz1
  have hnear0 : ∀ᶠ w : ℂ in 𝓝 z, w ≠ 0 := by
    apply isOpen_compl_singleton.mem_nhds
    simpa using hz0
  have hdD : HasDerivAt (y3Moment 1 1) (3*E^2*(-E*V)) z := by
    have h' : HasDerivAt (fun w : ℂ =>
        RNotes.qPochhammerInfinity (w^2) (w^2)^3) (3*E^2*(-E*V)) z := by
      have h := hED.pow 3
      change HasDerivAt (fun w : ℂ =>
        RNotes.qPochhammerInfinity (w^2) (w^2)^3)
        ((3 : ℂ)*E^(3-1 : ℕ)*(-E*V)) z at h
      simpa only [show (3 : ℕ)-1=2 by decide] using h
    apply h'.congr_of_eventuallyEq
    filter_upwards [hnear] with w hw using y3_D_product w hw
  have hdB : HasDerivAt (y3Moment 0 0)
      (((-O*U)*O+O*(-O*U))*E+O*O*(-E*V)) z := by
    have h' : HasDerivAt (fun w : ℂ =>
        RNotes.qPochhammerInfinity w (w^2)*RNotes.qPochhammerInfinity w (w^2)*
          RNotes.qPochhammerInfinity (w^2) (w^2))
        (((-O*U)*O+O*(-O*U))*E+O*O*(-E*V)) z :=
      (hOD.mul hOD).mul hED
    apply h'.congr_of_eventuallyEq
    filter_upwards [hnear, hnear0] with w hw hw0 using y3_B_product w hw0 hw
  have hC : y3Moment 0 2 z = -(O*O*E)*(2*z*U+z*V) := by
    have h := y3_mul_deriv z hz 0 (Or.inl rfl) 0
    have hp := y3_poly z hz.le 0 (Or.inl rfl) 0 0 1 0
    simp only [Int.cast_zero, pow_zero, zero_mul, add_zero, one_mul] at h
    simp only [zero_mul, zero_add, one_mul, add_zero] at hp
    rw [hp, hdB.deriv] at h
    rw [← h]
    ring
  have hF : y3Moment 1 3 z+y3Moment 1 2 z = -3*E^3*z*V := by
    have h := y3_mul_deriv z hz 1 (Or.inr rfl) 1
    have hp := y3_poly z hz.le 1 (Or.inr rfl) 0 0 1 1
    simp only [zero_mul, zero_add, one_mul, add_zero] at hp
    have hpol : (∑' n : ℤ, (-1 : ℂ)^n *
        ((n : ℂ)^1*((n : ℂ)^2+((1 : ℤ) : ℂ)*(n : ℂ))) * z^(y3Exp 1 n)) =
        (∑' n : ℤ, (-1 : ℂ)^n*((n : ℂ)^2+(n : ℂ)^3)*z^(y3Exp 1 n)) := by
      apply tsum_congr
      intro n
      simp only [pow_one, Int.cast_one, one_mul]
      ring
    rw [hpol, hp, hdD.deriv] at h
    linear_combination -h
  have hT11 := y3_T11 z hz.le
  have hT20 := y3_T20 z hz.le
  have hT21 := y3_T21 z hz.le
  have hT30 := y3_T30 z hz.le
  have hT12 := y3_T12 z hz.le
  have hT40 := y3_T40 z hz.le
  have hT31 := y3_T31 z hz.le
  have hT22 := y3_T22 z hz.le
  have hT13 := y3_T13 z hz.le
  have hv1 : ch13YVec z 1 1 = (O*O*E)/((1-z)*E^3) := by
    change ch13Rec z (fun _ => 0) 1 / ch13ThetaScaled 1 1 0 z = _
    rw [y3_rec1, hT20, hT11, hB, hD, neg_neg]
    field_simp [hP1,hE] <;> ring
  have hv12 : ch13YVec z 1 2 = 0 := by simp [ch13YVec]
  have hv2 : ch13YVec z 2 2 = 0 := by
    change ch13Rec z (ch13YVec z 1) 2 / ch13ThetaScaled 1 1 0 z = 0
    rw [y3_rec2 _ _ hv12, hv1, hT30, hT21, hT12, hT11, hB, hD]
    field_simp [hP1,hP2,hE] <;> ring
  have hv21 : ch13YVec z 2 1 = (O*O*E)/((1-z)*E^3) := by
    change ch13YVec z 1 1 = _
    exact hv1
  have hv23 : ch13YVec z 2 3 = 0 := by simp [ch13YVec]
  constructor
  · rw [hpsi]
    exact div_ne_zero hE hO
  · change ch13Rec z (ch13YVec z 2) 3 / ch13ThetaScaled 1 1 0 z = _
    rw [y3_rec3 _ _ hv2 hv23, hv21, hT40, hT31, hT22, hT13, hT11,
      hF, hC, hB, hD, hpsi, ← y3_lambert]
    change _ = (z+z^3)/((1-z)*(1-z^2)*(1-z^3)*(E/O)^2)-
      (z*U)/((1-z)^3*(E/O)^6)
    field_simp [hP1,hP2,hP3,hE,hO] <;> ring


end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
open scoped BigOperators Topology
open Filter
theorem solution (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1 / 4) :
    thetaPsi (q : ℂ) ≠ 0 ∧
    ch13Y (q : ℂ) 3 = ((q : ℂ) + (q : ℂ) ^ 3) / ((1 - (q : ℂ)) * (1 - (q : ℂ) ^ 2) * (1 - (q : ℂ) ^ 3) * thetaPsi (q : ℂ) ^ 2) -
      ch13OddLambert (q : ℂ) / ((1 - (q : ℂ)) ^ 3 * thetaPsi (q : ℂ) ^ 6) := by
  have hq0C : (q : ℂ) ≠ 0 := by exact_mod_cast (ne_of_gt hq0)
  have hqC : ‖(q : ℂ)‖ < 1/2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq0]
    linarith
  exact y3_main (q : ℂ) hq0C hqC
