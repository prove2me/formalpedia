-- Prove2me | Definitions.hex_cc.hex_d8.Def_RecoveryStorage3SUM_W2Bnd
-- name    : RecoveryStorage3SUM_W2Bnd
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T06:54:24.117778+00:00
-- url     : https://prove2.me/theorems/ccd82294-65f4-41dc-b643-ed6afb19b2fd
-- title:
--   A priori magnitude bounds for the fixed-point FFT pipeline
-- statement:
--   Norm bounds on the intermediate values of the fixed-point FFT pipeline that hold without any correctness argument. The half-angle root has Euclidean norm at most $S$, since $c'^2+s'^2\le S^2$. Twiddles are at most $S+2m$, each stage at most doubles magnitudes up to additive slack, and so on.
--
--   This is part of the machine-level proof of Lemma 2.1 (the fixed-point FFT program); it contains program fragments together with their verified run specifications.
-- source:
--   Carmel, Kosoburd, Krauthgamer, STOC 2027 submission #561, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/561.pdf

import Mathlib
import Definitions.hex_4c.hex_c0.Def_RecoveryStorage3SUM_FFT

section
set_option autoImplicit false

namespace RS3_W2B

open RecoveryStorage3SUM.FFT

def toC (x : Fx) : ℂ := ⟨x.1, x.2⟩

noncomputable def nm (x : Fx) : ℝ := ‖toC x‖

theorem nm_nonneg (x : Fx) : 0 ≤ nm x := norm_nonneg _

theorem abs1_le (x : Fx) : |(x.1 : ℝ)| ≤ nm x := Complex.abs_re_le_norm (toC x)
theorem abs2_le (x : Fx) : |(x.2 : ℝ)| ≤ nm x := Complex.abs_im_le_norm (toC x)

theorem toC_add (x y : Fx) : toC (x + y) = toC x + toC y := by
  apply Complex.ext <;> simp [toC]
theorem toC_sub (x y : Fx) : toC (x - y) = toC x - toC y := by
  apply Complex.ext <;> simp [toC]

theorem nm_add (x y : Fx) : nm (x + y) ≤ nm x + nm y := by
  unfold nm; rw [toC_add]; exact norm_add_le _ _
theorem nm_sub (x y : Fx) : nm (x - y) ≤ nm x + nm y := by
  unfold nm; rw [toC_sub]; exact norm_sub_le _ _

theorem nm_le_of_sq (x : Fx) (B : ℝ) (hB : 0 ≤ B) (h : (x.1 : ℝ) ^ 2 + (x.2 : ℝ) ^ 2 ≤ B ^ 2) :
    nm x ≤ B := by
  unfold nm
  have h2 : ‖toC x‖ ^ 2 ≤ B ^ 2 := by
    rw [Complex.sq_norm, toC, Complex.normSq_mk]; nlinarith
  by_contra hc; push Not at hc
  nlinarith [norm_nonneg (toC x)]

theorem ediv_lo (n : ℤ) (S : ℕ) (hS : 0 < S) : (n : ℝ) / S - 1 < ((n / (S : ℤ) : ℤ) : ℝ) := by
  have hSz : (0 : ℤ) < S := by exact_mod_cast hS
  have h1 : n < (n / S + 1) * S := Int.lt_ediv_add_one_mul_self n hSz
  have hSr : (0 : ℝ) < S := by exact_mod_cast hS
  rw [div_sub_one hSr.ne', div_lt_iff₀ hSr]
  have : (n : ℝ) < ((n / (S : ℤ) : ℤ) + 1) * ((S : ℤ) : ℝ) := by exact_mod_cast h1
  push_cast at this
  linarith

theorem ediv_hi (n : ℤ) (S : ℕ) (hS : 0 < S) : ((n / (S : ℤ) : ℤ) : ℝ) ≤ (n : ℝ) / S := by
  have hSz : (0 : ℤ) < S := by exact_mod_cast hS
  have h1 : n / S * S ≤ n := Int.ediv_mul_le n hSz.ne'
  have hSr : (0 : ℝ) < S := by exact_mod_cast hS
  rw [le_div_iff₀ hSr]
  have : ((n / (S : ℤ) : ℤ) : ℝ) * ((S : ℤ) : ℝ) ≤ n := by exact_mod_cast h1
  push_cast at this
  exact this

theorem nm_fmul (S : ℕ) (hS : 0 < S) (x y : Fx) : nm (fmul S x y) ≤ nm x * nm y / S + 2 := by
  have hSz : (0 : ℤ) < S := by exact_mod_cast hS
  have hSr : (0 : ℝ) < S := by exact_mod_cast hS
  set z : ℂ := toC x * toC y / (S : ℂ) with hz
  have hzn : ‖z‖ = nm x * nm y / S := by
    rw [hz, norm_div, norm_mul]; simp [nm]
  have hre : z.re = ((x.1 * y.1 - x.2 * y.2 : ℤ) : ℝ) / S := by
    rw [hz]; simp [toC, Complex.div_ofReal_re]
  have him : z.im = ((x.1 * y.2 + x.2 * y.1 : ℤ) : ℝ) / S := by
    rw [hz]; simp [toC, Complex.div_ofReal_im]
  have hd : ‖toC (fmul S x y) - z‖ ≤ 2 := by
    refine le_trans (Complex.norm_le_abs_re_add_abs_im _) ?_
    have a1 := ediv_lo (x.1 * y.1 - x.2 * y.2) S hS
    have a2 := ediv_hi (x.1 * y.1 - x.2 * y.2) S hS
    have b1 := ediv_lo (x.1 * y.2 + x.2 * y.1) S hS
    have b2 := ediv_hi (x.1 * y.2 + x.2 * y.1) S hS
    simp only [Complex.sub_re, Complex.sub_im, hre, him, toC, fmul]
    have e1 : |(((x.1 * y.1 - x.2 * y.2) / (S : ℤ) : ℤ) : ℝ) -
        ((x.1 * y.1 - x.2 * y.2 : ℤ) : ℝ) / S| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith
    have e2 : |(((x.1 * y.2 + x.2 * y.1) / (S : ℤ) : ℤ) : ℝ) -
        ((x.1 * y.2 + x.2 * y.1 : ℤ) : ℝ) / S| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith
    push_cast at e1 e2 ⊢
    linarith
  calc nm (fmul S x y) = ‖(toC (fmul S x y) - z) + z‖ := by simp [nm]
    _ ≤ ‖toC (fmul S x y) - z‖ + ‖z‖ := norm_add_le _ _
    _ ≤ nm x * nm y / S + 2 := by rw [hzn]; linarith

theorem halfAngle_bd (S : ℕ) : ∀ s, -(S : ℤ) ≤ (halfAngle S s).1 ∧ (halfAngle S s).1 ≤ S ∧
    (halfAngle S s).1 ^ 2 + (halfAngle S s).2 ^ 2 ≤ (S : ℤ) ^ 2 := by
  intro s
  induction s with
  | zero => simp [halfAngle]
  | succ s ih =>
    obtain ⟨h1, h2, -⟩ := ih
    set c := (halfAngle S s).1 with hc
    have hA : ∀ u : ℤ, 0 ≤ u → ((u.toNat : ℕ) : ℤ) = u := fun u hu => Int.toNat_of_nonneg hu
    set a := ((S : ℤ) + c).toNat with ha
    set b := ((S : ℤ) - c).toNat with hb
    have hab : a + b = 2 * S := by
      have e1 : (a : ℤ) = S + c := hA _ (by omega)
      have e2 : (b : ℤ) = S - c := hA _ (by omega)
      omega
    have hsq : Nat.sqrt (S * a / 2) ^ 2 + Nat.sqrt (S * b / 2) ^ 2 ≤ S ^ 2 := by
      have q1 := Nat.sqrt_le' (S * a / 2)
      have q2 := Nat.sqrt_le' (S * b / 2)
      have : S * a / 2 + S * b / 2 ≤ S ^ 2 := by
        have : S * a / 2 + S * b / 2 ≤ (S * a + S * b) / 2 := Nat.div_add_div_le_add_div
        have e : S * a + S * b = 2 * S ^ 2 := by rw [← mul_add, hab]; ring
        omega
      omega
    have hs1 : Nat.sqrt (S * a / 2) ≤ S := by
      by_contra hh; push Not at hh
      have : (S + 1) ^ 2 ≤ Nat.sqrt (S * a / 2) ^ 2 := Nat.pow_le_pow_left hh 2
      nlinarith
    simp only [halfAngle]
    refine ⟨(neg_nonpos.mpr (Nat.cast_nonneg _)).trans (Nat.cast_nonneg _), by exact_mod_cast hs1, ?_⟩
    rw [← ha, ← hb]
    exact_mod_cast hsq

theorem nm_halfAngle (S : ℕ) (s : ℕ) : nm (halfAngle S s) ≤ S := by
  obtain ⟨-, -, h⟩ := halfAngle_bd S s
  apply nm_le_of_sq _ _ (by positivity)
  exact_mod_cast h

theorem nm_tw (S : ℕ) (hS : 0 < S) (ω : Fx) (hω : nm ω ≤ S) :
    ∀ m, nm (tw S ω m) ≤ S + 2 * m := by
  have hSr : (0 : ℝ) < S := by exact_mod_cast hS
  intro m
  induction m with
  | zero =>
    simp only [tw]
    apply nm_le_of_sq _ _ (by positivity); simp
  | succ m ih =>
    simp only [tw]
    refine le_trans (nm_fmul S hS _ _) ?_
    have h1 : nm (tw S ω m) * nm ω / S ≤ nm (tw S ω m) := by
      rw [div_le_iff₀ hSr]
      exact mul_le_mul_of_nonneg_left hω (nm_nonneg _)
    push_cast; linarith

theorem stage_idx (k s q : ℕ) (hs : s < k) (hq : q < 2 ^ k) :
    let m := 2 ^ s
    let h := 2 ^ (k - s - 1)
    let r := q / (2 * m)
    let j := q % (2 * m) % m
    r * m + j < 2 ^ k ∧ (r + h) * m + j < 2 ^ k ∧ j * h < 2 ^ k / 2 ∧ r < h ∧ j < m ∧
      h * (2 * m) = 2 ^ k := by
  intro m h r j
  have hm : 0 < m := by positivity
  have hhm : h * (2 * m) = 2 ^ k := by
    simp only [h, m]; rw [← pow_succ', ← pow_add]; congr 1; omega
  have hr : r < h := by
    simp only [r]; rw [Nat.div_lt_iff_lt_mul (by positivity)]; omega
  have hj : j < m := Nat.mod_lt _ hm
  have hL2 : 2 ^ k / 2 = h * m := by rw [← hhm]; rw [show h * (2 * m) = (h * m) * 2 by ring]; simp
  refine ⟨?_, ?_, ?_, hr, hj, hhm⟩
  · have : r * m + j < (r + 1) * m := by nlinarith
    have : (r + 1) * m ≤ h * m := Nat.mul_le_mul_right _ hr
    nlinarith
  · have : (r + h) * m + j < (r + h + 1) * m := by nlinarith
    have : (r + h + 1) * m ≤ (2 * h) * m := Nat.mul_le_mul_right _ (by omega)
    nlinarith
  · rw [hL2, mul_comm h m]; exact Nat.mul_lt_mul_of_pos_right hj (pow_pos two_pos _)

theorem nm_stage (S k : ℕ) (hS : 0 < S) (W X : ℕ → Fx) (s : ℕ) (hs : s < k) (M : ℝ)
    (hX : ∀ q < 2 ^ k, nm (X q) ≤ M) (hW : ∀ j < 2 ^ k / 2, nm (W j) ≤ 2 * S) :
    ∀ q < 2 ^ k, nm (stage S k W s X q) ≤ 3 * M + 2 := by
  intro q hq
  have hSr : (0 : ℝ) < S := by exact_mod_cast hS
  obtain ⟨i1, i2, i3, -, -, -⟩ := stage_idx k s q hs hq
  have hM : 0 ≤ M := le_trans (nm_nonneg _) (hX 0 (pow_pos two_pos k))
  have ht : nm (fmul S (W (q % (2 * 2 ^ s) % 2 ^ s * 2 ^ (k - s - 1)))
      (X ((q / (2 * 2 ^ s) + 2 ^ (k - s - 1)) * 2 ^ s + q % (2 * 2 ^ s) % 2 ^ s))) ≤ 2 * M + 2 := by
    refine le_trans (nm_fmul S hS _ _) ?_
    have hw := hW _ i3
    have hx := hX _ i2
    have : nm (W (q % (2 * 2 ^ s) % 2 ^ s * 2 ^ (k - s - 1))) *
        nm (X ((q / (2 * 2 ^ s) + 2 ^ (k - s - 1)) * 2 ^ s + q % (2 * 2 ^ s) % 2 ^ s)) / S
        ≤ 2 * M := by
      rw [div_le_iff₀ hSr]
      calc _ ≤ (2 * S) * M := mul_le_mul hw hx (nm_nonneg _) (by positivity)
        _ = 2 * M * S := by ring
    linarith
  have hx1 := hX _ i1
  unfold stage
  simp only
  split_ifs
  · exact le_trans (nm_add _ _) (by linarith)
  · exact le_trans (nm_sub _ _) (by linarith)

theorem nm_fftAux (S k : ℕ) (hS : 0 < S) (W X : ℕ → Fx) (M : ℝ)
    (hX : ∀ q < 2 ^ k, nm (X q) ≤ M) (hW : ∀ j < 2 ^ k / 2, nm (W j) ≤ 2 * S) :
    ∀ s ≤ k, ∀ q < 2 ^ k, nm (fftAux S k W X s q) + 1 ≤ 3 ^ s * (M + 1) := by
  intro s
  induction s with
  | zero => intro _ q hq; simp only [fftAux, pow_zero, one_mul]; linarith [hX q hq]
  | succ s ih =>
    intro hs q hq
    have h1 := nm_stage S k hS W (fftAux S k W X s) s (by omega) (3 ^ s * (M + 1) - 1)
      (fun q hq => by linarith [ih (by omega) q hq]) hW q hq
    simp only [fftAux]
    rw [pow_succ]; linarith

end RS3_W2B
end

section
set_option autoImplicit false

namespace RS3_W2B

open RecoveryStorage3SUM.FFT

theorem num_le (a b : Fx) : |((a.1 * b.1 - a.2 * b.2 : ℤ) : ℝ)| ≤ nm a * nm b ∧
    |((a.1 * b.2 + a.2 * b.1 : ℤ) : ℝ)| ≤ nm a * nm b := by
  have hre : (toC a * toC b).re = ((a.1 * b.1 - a.2 * b.2 : ℤ) : ℝ) := by
    simp [toC]
  have him : (toC a * toC b).im = ((a.1 * b.2 + a.2 * b.1 : ℤ) : ℝ) := by
    simp [toC]
  have hn : ‖toC a * toC b‖ = nm a * nm b := by rw [norm_mul]; rfl
  constructor
  · rw [← hre, ← hn]; exact Complex.abs_re_le_norm _
  · rw [← him, ← hn]; exact Complex.abs_im_le_norm _

theorem nm_real (x : ℤ) : nm (x, 0) = |(x : ℝ)| := by
  have : toC (x, 0) = ((x : ℝ) : ℂ) := by apply Complex.ext <;> simp [toC]
  unfold nm; rw [this, Complex.norm_real, Real.norm_eq_abs]

theorem nm_conj (c : Fx) : nm (c.1, -c.2) = nm c := by
  unfold nm toC
  rw [← Complex.norm_conj]; congr 1; apply Complex.ext <;> simp

theorem int_abs_lt {z : ℤ} {B : ℝ} {w : ℕ} (h : |(z : ℝ)| ≤ B) (hB : B < 2 ^ (w - 1)) :
    |z| < 2 ^ (w - 1) := by
  have : |(z : ℝ)| < ((2 ^ (w - 1) : ℤ) : ℝ) := by push_cast; linarith
  exact_mod_cast this

theorem fft_num (S k : ℕ) (hS : 0 < S) (W X : ℕ → Fx) (M : ℝ)
    (hX : ∀ q < 2 ^ k, nm (X q) ≤ M) (hW : ∀ j < 2 ^ k / 2, nm (W j) ≤ 2 * S) :
    ∀ s < k, ∀ j < 2 ^ k / 2, ∀ l < 2 ^ k,
      |(((W j).1 * (fftAux S k W X s l).1 - (W j).2 * (fftAux S k W X s l).2 : ℤ) : ℝ)| ≤
        2 * S * (3 ^ k * (M + 1)) ∧
      |(((W j).1 * (fftAux S k W X s l).2 + (W j).2 * (fftAux S k W X s l).1 : ℤ) : ℝ)| ≤
        2 * S * (3 ^ k * (M + 1)) := by
  intro s hs j hj l hl
  have hM : 0 ≤ M := le_trans (nm_nonneg _) (hX 0 (pow_pos two_pos k))
  have h1 := nm_fftAux S k hS W X M hX hW s hs.le l hl
  have h3 : (3 : ℝ) ^ s ≤ 3 ^ k := pow_le_pow_right₀ (by norm_num) hs.le
  have hx : nm (fftAux S k W X s l) ≤ 3 ^ k * (M + 1) := by nlinarith
  have hw := hW j hj
  have key : nm (W j) * nm (fftAux S k W X s l) ≤ 2 * S * (3 ^ k * (M + 1)) :=
    mul_le_mul hw hx (nm_nonneg _) (by positivity)
  obtain ⟨n1, n2⟩ := num_le (W j) (fftAux S k W X s l)
  exact ⟨le_trans n1 key, le_trans n2 key⟩

theorem fft_out (S k : ℕ) (hS : 0 < S) (W X : ℕ → Fx) (M : ℝ)
    (hX : ∀ q < 2 ^ k, nm (X q) ≤ M) (hW : ∀ j < 2 ^ k / 2, nm (W j) ≤ 2 * S) :
    ∀ q < 2 ^ k, nm (fft S k W X q) ≤ 3 ^ k * (M + 1) := by
  intro q hq
  have := nm_fftAux S k hS W X M hX hW k le_rfl q hq
  unfold fft; linarith

theorem three_pow_le (k : ℕ) : (3 : ℝ) ^ k ≤ ((2 ^ k : ℕ) : ℝ) ^ 2 := by
  push_cast; rw [← pow_mul, mul_comm, pow_mul]; norm_num
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) k

theorem real_bounds (S L n' k : ℕ) (hL : L = 2 ^ k) (hL2 : 2 ≤ L) (hLS6 : L ^ 8 * (n' + 2) ^ 8 ≤ S)
    (hS20 : 2 ^ 20 ≤ S) :
    (3 : ℝ) ^ k * ((n' : ℝ) * S + 1) ≤ (L : ℝ) ^ 2 * ((n' : ℝ) + 1) * S ∧
    2 * (S : ℝ) * ((L : ℝ) ^ 2 * ((n' : ℝ) + 1) * S) ≤ 2 * (S : ℝ) ^ 3 ∧
    ((L : ℝ) ^ 2 * ((n' : ℝ) + 1) * S) ^ 2 ≤ (S : ℝ) ^ 3 ∧
    (L : ℝ) ^ 2 * (((L : ℝ) ^ 2 * ((n' : ℝ) + 1) * S) ^ 2 / S + 2 + 1) ≤ 2 * (S : ℝ) ^ 2 ∧
    (L : ℝ) * S ≤ (S : ℝ) ^ 2 ∧ (3 : ℝ) ^ k ≤ (L : ℝ) ^ 2 := by
  have h3k : (3 : ℝ) ^ k ≤ (L : ℝ) ^ 2 := by rw [hL]; exact three_pow_le k
  have hLr : (2 : ℝ) ≤ L := by exact_mod_cast hL2
  have hSr : (2 : ℝ) ^ 20 ≤ S := by exact_mod_cast hS20
  have hN : (0 : ℝ) ≤ n' := by positivity
  have h6 : (L : ℝ) ^ 8 * ((n' : ℝ) + 2) ^ 8 ≤ S := by exact_mod_cast hLS6
  have hL1 : (1 : ℝ) ≤ L := by linarith
  have hN1 : (1 : ℝ) ≤ (n' : ℝ) + 1 := by linarith
  have hp1 : (L : ℝ) ^ 6 * ((n' : ℝ) + 1) ^ 2 ≤ (L : ℝ) ^ 8 * ((n' : ℝ) + 2) ^ 8 := by
    apply mul_le_mul (pow_le_pow_right₀ hL1 (by norm_num))
    · calc ((n' : ℝ) + 1) ^ 2 ≤ ((n' : ℝ) + 2) ^ 2 := by gcongr; linarith
        _ ≤ ((n' : ℝ) + 2) ^ 8 := pow_le_pow_right₀ (by linarith) (by norm_num)
    · positivity
    · positivity
  have hA6 : (L : ℝ) ^ 6 * ((n' : ℝ) + 1) ^ 2 ≤ S := le_trans hp1 h6
  have hL2N : (L : ℝ) ^ 2 * ((n' : ℝ) + 1) ≤ S := by
    have : (L : ℝ) ^ 2 * ((n' : ℝ) + 1) ≤ (L : ℝ) ^ 6 * ((n' : ℝ) + 1) ^ 2 := by
      apply mul_le_mul (pow_le_pow_right₀ hL1 (by norm_num)) _ (by positivity) (by positivity)
      nlinarith
    linarith
  have hS0 : (0 : ℝ) < S := by linarith [show (0 : ℝ) < 2 ^ 20 by norm_num]
  have hLS : (L : ℝ) ≤ S := by
    have : (L : ℝ) ≤ (L : ℝ) ^ 2 * ((n' : ℝ) + 1) := by nlinarith
    linarith
  have hNS : (n' : ℝ) * S + 1 ≤ ((n' : ℝ) + 1) * S := by nlinarith
  refine ⟨?_, ?_, ?_, ?_, ?_, h3k⟩
  · calc (3 : ℝ) ^ k * ((n' : ℝ) * S + 1) ≤ (L : ℝ) ^ 2 * (((n' : ℝ) + 1) * S) :=
          mul_le_mul h3k hNS (by positivity) (by positivity)
      _ = _ := by ring
  · have : (L : ℝ) ^ 2 * ((n' : ℝ) + 1) * S ≤ (S : ℝ) * S := mul_le_mul_of_nonneg_right hL2N hS0.le
    nlinarith
  · have e : ((L : ℝ) ^ 2 * ((n' : ℝ) + 1) * S) ^ 2 = ((L : ℝ) ^ 4 * ((n' : ℝ) + 1) ^ 2) * S ^ 2 := by
      ring
    have : (L : ℝ) ^ 4 * ((n' : ℝ) + 1) ^ 2 ≤ S := by
      have : (L : ℝ) ^ 4 ≤ (L : ℝ) ^ 6 := pow_le_pow_right₀ hL1 (by norm_num)
      nlinarith
    rw [e]; nlinarith
  · have e : ((L : ℝ) ^ 2 * ((n' : ℝ) + 1) * S) ^ 2 / S = (L : ℝ) ^ 4 * ((n' : ℝ) + 1) ^ 2 * S := by
      field_simp
    rw [e]
    have e2 : (L : ℝ) ^ 2 * ((L : ℝ) ^ 4 * ((n' : ℝ) + 1) ^ 2 * S + 2 + 1) =
        (L : ℝ) ^ 6 * ((n' : ℝ) + 1) ^ 2 * S + 3 * (L : ℝ) ^ 2 := by ring
    rw [e2]
    have : (L : ℝ) ^ 2 ≤ S := by nlinarith
    nlinarith
  · nlinarith

end RS3_W2B
end


