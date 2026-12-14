-- Prove2me | Definitions.hex_cb.hex_70.Def_DSubmissionAdaptiveNativeLinearMiddleWidth2
-- name    : DSubmissionAdaptiveNativeLinearMiddleWidth2
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T08:15:10.106574+00:00
-- url     : https://prove2.me/theorems/cb705078-4f66-5f86-98c1-28be1ba86510
-- title:
--   D module Submission.AdaptiveNative.LinearMiddleWidth
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_4b.hex_86.Def_DSubmissionAdaptiveNativeAdaptiveWalshRecurrence
import Definitions.hex_5f.hex_f0.Def_DSubmissionAdaptiveNativeLinearBundleAxesRAM
import Definitions.hex_f8.hex_d2.Def_DSubmissionEngineClassSetup
import Definitions.hex_76.hex_33.Def_DSubmissionCompilerJudgment

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Width of a bundled repair-free Walsh call

The packed arity is at least `2 ^ (Nat.log 2 k / 3)`, so dividing by it
leaves at most two thirds of the input log width in the column count, up to
rounding. For large widths the alphabet and label bits together fit inside
the margin between two thirds and `67/100`.
-/

namespace AdaptiveDFT.AdaptiveWalshRecurrence

open Filter

theorem label_sqrt_lower {u j m : ℕ} (h : 2 * (u * u) ≤ j)
    (hm : 2 ^ j ≤ m) : u ≤ (Nat.log 3 m).sqrt := by
  apply Nat.le_sqrt.mpr
  apply Nat.le_log_of_pow_le (by decide)
  calc
    3 ^ (u*u) ≤ (2^2) ^ (u*u) := Nat.pow_le_pow_left (by decide) _
    _ = 2 ^ (2 * (u*u)) := (pow_mul _ _ _).symm
    _ ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) h
    _ ≤ m := hm

theorem linear_parameter_bits {k : ℕ} (hT : 10^9 ≤ Nat.log 2 k) :
    1000 * linearLabelWidth (linearQueryCount k) ≤ Nat.log 2 k ∧
    1000 * linearAlphabetBits (linearQueryCount k) ≤ Nat.log 2 k := by
  let T := Nat.log 2 k
  let j := T / 3
  let m := linearQueryCount k
  let L := linearLabelWidth m
  let g := linearLabelGap m
  let b := linearAlphabetBits m
  change 10^9 ≤ T at hT
  change 1000 * L ≤ T ∧ 1000 * b ≤ T
  have hj : 1 ≤ j := by dsimp only [j]; omega
  have hjT : j < T := by dsimp only [j]; omega
  have hpow : 2 ≤ (2:ℕ)^j := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) hj
  have hm : m = 2^j + 1 := max_eq_right (by change 3 ≤ 2^j+1; omega)
  have hk : k ≠ 0 := by
    intro heq
    subst k
    simp [T] at hT
  have hmk : m ≤ k := by
    rw [hm]
    exact (Nat.pow_lt_pow_right (by decide : 1 < 2) hjT).trans_le
      (Nat.pow_log_le_self 2 hk)
  have hlog : Nat.log 3 m ≤ T :=
    (Nat.log_anti_left (by decide : 1 < 2) (by decide : 2 ≤ 3)).trans (Nat.log_mono_right hmk)
  have hlarge : 4000 ≤ (Nat.log 3 m).sqrt :=
    label_sqrt_lower (j := j) (by dsimp only [j]; omega) (by omega)
  have hL : L = (Nat.log 3 m).sqrt := max_eq_right (by omega)
  have hLlarge : 4000 ≤ L := by omega
  have hLsq : L * L ≤ T := by rw [hL]; exact (Nat.sqrt_le _).trans hlog
  have hLc : 1000 * L ≤ T :=
    (Nat.mul_le_mul_right L (by omega : 1000 ≤ L)).trans hLsq
  have hg : g = L - L / 2 := rfl
  have hgl : 2000 ≤ g := by omega
  have hw : widthBits (m-1) = j+1 := by
    rw [widthBits, hm, Nat.add_sub_cancel, Nat.log_pow (by decide)]
  have hb : b = (j+g)/g := by
    dsimp only [b, linearAlphabetBits]
    rw [hw]
    congr 1
    change j+1+g-1 = j+g
    omega
  have hbmul : b*g ≤ j+g := by rw [hb]; exact Nat.div_mul_le_self _ _
  have hbc : 2000*b ≤ j+g := (Nat.mul_le_mul_right b hgl).trans (by simpa [Nat.mul_comm] using hbmul)
  exact ⟨hLc, by omega⟩

/-- Largest bundle dimension per half of the packed linear cover. -/
def linearMiddleDimension (m : ℕ) : ℕ :=
  2 + linearLabelWidth m * (2^linearAlphabetBits m - 2)

/-- Columns left after reserving `r` middle-slot bits and the dyadic label bits. -/
def linearMiddleColumns (k r : ℕ) : ℕ :=
  let m := linearQueryCount k
  (k - (r + linearLabelWidth m * linearAlphabetBits m)) / (2*(m+linearMiddleDimension m-1))

theorem linear_dimension_le_pow__m6b13cc (m : ℕ) :
    linearMiddleDimension m ≤ 2^(linearLabelWidth m + linearAlphabetBits m + 1) := by
  let L := linearLabelWidth m
  let b := linearAlphabetBits m
  have hL : 2 ≤ L := le_max_left _ _
  have h2 : 2 ≤ (2:ℕ)^(L+b) := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega : 1 ≤ L+b)
  have hmul : L*(2^b-2) ≤ 2^(L+b) := by
    rw [pow_add]
    exact Nat.mul_le_mul ((Nat.lt_two_pow_self (n:=L)).le) (Nat.sub_le ..)
  change 2 + L*(2^b-2) ≤ 2^(L+b+1)
  rw [pow_succ]
  omega

theorem linear_columns_le_pow__m6b13cc (k r : ℕ) :
    linearMiddleColumns k r ≤ 2^(Nat.log 2 k + 1 - Nat.log 2 k / 3) := by
  let T := Nat.log 2 k
  let j := T/3
  let m := linearQueryCount k
  let d := linearMiddleDimension m
  let A := 2*(m+d-1)
  let f := linearMiddleColumns k r
  have hm : 2^j + 1 ≤ m := le_max_right _ _
  have hd : 2 ≤ d := Nat.le_add_right _ _
  have hA : 2^j ≤ A := by dsimp only [A]; omega
  have hAf : f*A ≤ k := (Nat.div_mul_le_self _ A).trans (Nat.sub_le ..)
  have hfj : 2^j*f ≤ k := (Nat.mul_le_mul_right f hA).trans (by simpa [Nat.mul_comm] using hAf)
  have ht : k ≤ 2^(T+1) := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) k).le
  have hsplit : 2^(T+1) = 2^j * (2:ℕ)^(T+1-j) := by
    rw [← pow_add]
    congr 1
    dsimp only [j]
    omega
  rw [hsplit] at ht
  exact Nat.le_of_mul_le_mul_left (hfj.trans ht) (by positivity)

theorem width_power_of_log_bits {k r child : ℕ}
    (hT : 10^9 ≤ Nat.log 2 k)
    (hc : child ≤ 2 * linearMiddleDimension (linearQueryCount k) * linearMiddleColumns k r) :
    (child+1)^100 ≤ (k+1)^67 := by
  let T := Nat.log 2 k
  let j := T/3
  let m := linearQueryCount k
  let L := linearLabelWidth m
  let b := linearAlphabetBits m
  let a := L+b+1
  let c := T+1-j
  have hbits := linear_parameter_bits hT
  change 1000*L ≤ T ∧ 1000*b ≤ T at hbits
  change 10^9 ≤ T at hT
  have he : (a+c+2)*100 ≤ T*67 := by
    dsimp only [a,c,j]
    omega
  have hdf : linearMiddleDimension m * linearMiddleColumns k r ≤ 2^(a+c) := by
    rw [pow_add]
    exact Nat.mul_le_mul (linear_dimension_le_pow__m6b13cc m) (linear_columns_le_pow__m6b13cc k r)
  have hdoub : child ≤ 2^(a+c+1) := by
    rw [pow_succ, Nat.mul_comm]
    exact hc.trans (by simpa [Nat.mul_assoc] using Nat.mul_le_mul_left 2 hdf)
  have hpos : 0 < (2:ℕ)^(a+c+1) := by positivity
  have hchild : child+1 ≤ 2^(a+c+2) := by
    rw [show a+c+2 = (a+c+1)+1 by omega, pow_succ]
    omega
  have hk : k ≠ 0 := fun h => by subst k; simp [T] at hT
  calc
    (child+1)^100 ≤ (2^(a+c+2))^100 := Nat.pow_le_pow_left hchild _
    _ = 2^((a+c+2)*100) := (pow_mul _ _ _).symm
    _ ≤ 2^(T*67) := Nat.pow_le_pow_right (by decide) he
    _ = (2^T)^67 := pow_mul _ _ _
    _ ≤ (k+1)^67 := Nat.pow_le_pow_left ((Nat.pow_log_le_self 2 hk).trans (Nat.le_succ k)) _

theorem eventually_log_bits_ge (t : ℕ) :
    ∀ᶠ k : ℕ in atTop, t ≤ Nat.log 2 k :=
  (eventually_ge_atTop ((2:ℕ)^t)).mono fun _ hk => Nat.le_log_of_pow_le (by decide) hk

theorem logWidth_contract_of_pow {k child : ℕ} (h : (child+1)^100 ≤ (k+1)^67) :
    logWidth child ≤ (67/100 : ℝ) * logWidth k := by
  have hcast := Nat.cast_le (α := ℝ) |>.mpr h
  push_cast at hcast
  have hpos : 0 < (child : ℝ) + 1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one
  have hlog := Real.log_le_log (pow_pos hpos 100) hcast
  rw [Real.log_pow, Real.log_pow] at hlog
  unfold logWidth
  norm_num at hlog
  linarith only [hlog]

/-- Every linear bundle, including both halves of the largest auxiliary
bundle, contracts log width by the factor required by the seven-coefficient
recurrence. The reserve can vary freely with the input. -/
theorem eventually_linearMiddle_logWidth :
    ∀ᶠ k : ℕ in atTop, ∀ r child : ℕ,
      child ≤ 2 * linearMiddleDimension (linearQueryCount k) * linearMiddleColumns k r →
      logWidth child ≤ (67 / 100 : ℝ) * logWidth k := by
  filter_upwards [eventually_log_bits_ge (10^9)] with k hk
  intro r child hc
  exact logWidth_contract_of_pow (width_power_of_log_bits hk hc)

open OAI.PowerSaving OAI.PowerSaving.RAM LinearBundleRAM LinearBundleAxesRAM AdaptiveAxisPassRAM

/-- Actual child tapes of the free and charged routers both satisfy strict
descent and the contracted logarithmic width at the chosen column count. -/
theorem eventually_linearMiddle_gathered_logWidth :
    ∀ᶠ k : ℕ in atTop, ∀ (r h q b : ℕ) (v : Tape ℂ),
      let m := linearQueryCount k
      let d := linearMiddleDimension m
      let H := m+d-1
      let f := linearMiddleColumns k r
      let bits := fun a => Nat.log 2
        (gathered (bitOffsets (selected (table H m h a)) (f*(2*H)),v) b).len
      h < d → q < m →
        (bits H < k ∧ logWidth (bits H) ≤ (67/100 : ℝ) * logWidth k) ∧
        (bits q < k ∧ logWidth (bits q) ≤ (67/100 : ℝ) * logWidth k) := by
  filter_upwards [eventually_linearMiddle_logWidth, eventually_ge_atTop 1] with k hk hkpos
  intro r h q b v m d H f bits hh hq
  have hp : 0 < H := by dsimp only [H]; omega
  have hspan : m+h ≤ H := by dsimp only [H]; omega
  have hfree : bits H = f*(2*h) := by
    dsimp only [bits]
    rw [auxiliary_child hp hspan, Nat.log_pow (by decide)]
  have hcharged : bits q = f*(2*(h+1)) := by
    dsimp only [bits]
    rw [charged_child hq hspan, Nat.log_pow (by decide)]
  have hbound (e : ℕ) (he : e ≤ d) :
      f*(2*e) < k ∧ logWidth (f*(2*e)) ≤ (67/100 : ℝ)*logWidth k := by
    have hc := hk r (f*(2*e)) (by
      rw [Nat.mul_comm f]
      exact Nat.mul_le_mul_right f (Nat.mul_le_mul_left 2 he))
    refine ⟨?_, hc⟩
    have hpos : 0 < logWidth k := Real.log_pos (by
      have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
      linarith)
    by_contra! hn
    have hmono : logWidth k ≤ logWidth (f*(2*e)) := by
      unfold logWidth
      apply Real.log_le_log (add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one)
      exact_mod_cast Nat.add_le_add_right hn 1
    linarith
  rw [hfree, hcharged]
  exact ⟨hbound _ hh.le, hbound _ hh⟩


end AdaptiveDFT.AdaptiveWalshRecurrence


