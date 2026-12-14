-- Prove2me | Definitions.hex_9d.hex_92.Def_DSubmissionMultiscaleWidthPlan
-- name    : DSubmissionMultiscaleWidthPlan
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T14:12:59.967293+00:00
-- url     : https://prove2.me/theorems/9d927b49-bb05-5765-b9b5-097e74621805
-- title:
--   D module Submission.Multiscale.WidthPlan
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_6d.hex_9c.Def_DSubmissionMultiscalePolicy
import Definitions.hex_9c.hex_f9.Def_DSubmissionMultiscalePlanTrees2
import Definitions.hex_b3.hex_11.Def_DSubmissionMultiscaleBanksGreedy2
import Definitions.hex_11.hex_50.Def_DSubmissionAdaptiveNativeFlatMiddleSchedulerRAM
import Definitions.hex_4b.hex_86.Def_DSubmissionAdaptiveNativeAdaptiveWalshRecurrence
import Definitions.hex_4c.hex_54.Def_DSubmissionAdaptiveNativeLinearMiddleTightMargin

set_option autoImplicit false

/-! # The concrete multiscale width plan

From the Walsh width `k` this file fixes every parameter of the multiscale
step, following `Multiscale.Policy`:

* the label shape `shape k`: `L k` positions split into `d k` consecutive
  blocks of sizes `Policy.blockSize`, position `p` of block `blk p` carrying an
  alphabet of `Policy.blockBits (beta k) (blk p)` bits;
* `m k` real queries, `t k = (m k+1)/2`, `a k = auxDim`, `R k = C(2t,t)` rows,
  `reserve k = ⌈log₂ R k⌉`, `slots k = 2^reserve k`, `W k = 2^labelBits`;
* the fold count `f k = (k - reserve - labelBits)/(2(m+a))`, the low width
  `low k = 2(m+a)f`, `tail k = k - low k`, `groups k = 2^(tail - reserve - labelBits)`.

The arithmetic facts consumed by `GenericStepRAM.step_ok_at` and
`PreparedPhysicalWalsh.scheduler_rows` are proved here: `low + tail = k` always,
and eventually `f > 0`, `Odd m`, `2t = m+1`, `R ≤ slots` and
`2^k = groups · capacity W (2^low) slots`. -/

namespace Multiscale.WidthPlan
open Finset Filter
open Policy (beta L d)
open AdaptiveDFT.AdaptiveWalshRecurrence (logWidth squareRootEnvelope)
noncomputable section

/-! ## Blocks -/

theorem sum_ite_lt' (r d : ℕ) (h : r ≤ d) :
    ∑ i ∈ range d, (if i < r then 1 else 0) = r := by
  induction d generalizing r with
  | zero => simp at h; simp [h]
  | succ d ih =>
    rw [Finset.sum_range_succ]
    rcases Nat.lt_or_ge r (d + 1) with h' | h'
    · rw [ih r (by omega)]; simp; omega
    · have hr : r = d + 1 := by omega
      subst hr
      have : ∑ i ∈ range d, (if i < d + 1 then 1 else 0) =
          ∑ i ∈ range d, (if i < d then 1 else 0) := by
        apply Finset.sum_congr rfl; intro i hi; simp at hi; simp [hi, show i < d + 1 by omega]
      rw [this, ih d le_rfl]; simp

theorem sum_blockSize (L d : ℕ) (hd : 0 < d) : ∑ i ∈ range d, Policy.blockSize L d i = L := by
  unfold Policy.blockSize
  rw [Finset.sum_add_distrib, sum_ite_lt' _ _ (Nat.mod_lt _ hd).le]
  simp [Nat.div_add_mod]

theorem L_pos (k : ℕ) : 1 ≤ L k := (Policy.beta_feasible k).1

theorem L_odd (k : ℕ) : Odd (L k) := by
  have h := L_pos k
  revert h
  unfold L Policy.oddL; dsimp only; split_ifs with h
  · intro _; exact Nat.odd_iff.2 h
  · intro h'; rw [Nat.odd_iff]; omega

theorem d_pos (k : ℕ) : 0 < d k := by
  unfold d Policy.blocks; omega

theorem prefix_last (k : ℕ) : Policy.prefixSize (L k) (d k) (d k - 1) = L k := by
  unfold Policy.prefixSize
  rw [Nat.sub_add_cancel (d_pos k)]
  exact sum_blockSize _ _ (d_pos k)

theorem exists_block (k : ℕ) (p : Fin (L k)) : ∃ i, p.val < Policy.prefixSize (L k) (d k) i :=
  ⟨d k - 1, by rw [prefix_last]; exact p.2⟩

/-- The block of a position: the first block whose prefix contains it. -/
def blk (k : ℕ) (p : Fin (L k)) : ℕ := Nat.find (exists_block k p)

theorem blk_lt (k : ℕ) (p : Fin (L k)) : blk k p < d k := by
  have h : blk k p ≤ d k - 1 := Nat.find_min' _ (by rw [prefix_last]; exact p.2)
  have := d_pos k
  omega

/-- The label shape at width `k`. -/
def shape (k : ℕ) : Shape where
  L := L k
  r p := Policy.blockBits (beta k) (blk k p)
  blk := blk k
  d := d k
  blk_lt := blk_lt k
  p₀ := ⟨0, L_pos k⟩

theorem shape_L (k : ℕ) : (shape k).L = L k := rfl

theorem hL (k : ℕ) : Odd (shape k).L := L_odd k

theorem r_pos (k : ℕ) (p : Fin (shape k).L) : 0 < (shape k).r p :=
  (Policy.beta_feasible k).2.1 _ (blk_lt k p)

/-- The concrete banks: greedy covers for the shape of width `k`. -/
def banks (k : ℕ) : (shape k).Banks := (shape k).greedyBanks

theorem banks_cover (k : ℕ) :
    ∀ v w : (shape k).Label, Odd ((shape k).diff v w).card → (banks k).Covered v w :=
  (shape k).greedyBanks_covered (r_pos k)

/-! ## Parameters -/

def m (k : ℕ) : ℕ := Policy.m k
def t (k : ℕ) : ℕ := (m k + 1) / 2
def a (k : ℕ) : ℕ := (shape k).auxDim
def labelBits (k : ℕ) : ℕ := (shape k).labelBits
def W (k : ℕ) : ℕ := 2 ^ labelBits k
def R (k : ℕ) : ℕ := (2 * t k).choose (t k)
def reserve (k : ℕ) : ℕ := Nat.clog 2 (R k)
def slots (k : ℕ) : ℕ := 2 ^ reserve k
def f (k : ℕ) : ℕ := (k - (reserve k + labelBits k)) / (2 * (m k + a k))
def low (k : ℕ) : ℕ := 2 * (m k + a k) * f k
def tail (k : ℕ) : ℕ := k - low k
def groups (k : ℕ) : ℕ := 2 ^ (tail k - (reserve k + labelBits k))
/-- The gauge exponent `(m+a)f`, half of `low`. -/
def e (k : ℕ) : ℕ := (m k + a k) * f k

theorem m_pos (k : ℕ) : 0 < m k := by unfold m Policy.m; exact Nat.succ_pos _

theorem R_pos (k : ℕ) : 0 < R k := Nat.choose_pos (by omega)

theorem W_pos (k : ℕ) : 0 < W k := Nat.two_pow_pos _

theorem R_le_slots (k : ℕ) : R k ≤ slots k := Nat.le_pow_clog (by norm_num) _

theorem low_le (k : ℕ) : low k ≤ k - (reserve k + labelBits k) := by
  unfold low f; exact Nat.mul_div_le _ _

theorem split (k : ℕ) : low k + tail k = k := by
  have := low_le k; unfold tail; omega

theorem tail_ge (k : ℕ) : k - low k ≥ k - (k - (reserve k + labelBits k)) := by
  have := low_le k; omega

theorem f_le (k : ℕ) : f k ≤ k / m k := by
  unfold f
  exact Nat.div_le_div (Nat.sub_le _ _) (by omega) (m_pos k).ne'

theorem e_le (k : ℕ) : e k ≤ low k := by unfold e low; nlinarith [Nat.zero_le ((m k + a k) * f k)]

theorem m_odd (k : ℕ) (hz : 1 ≤ Policy.z k) : Odd (m k) := Policy.m_odd k hz

theorem twice_t (k : ℕ) (hz : 1 ≤ Policy.z k) : 2 * t k = m k + 1 := by
  obtain ⟨j, hj⟩ := m_odd k hz
  unfold t; omega

theorem f_pos_imp (k : ℕ) (hf : 0 < f k) : reserve k + labelBits k < k := by
  by_contra h
  have : k - (reserve k + labelBits k) = 0 := by omega
  unfold f at hf; rw [this, Nat.zero_div] at hf; omega

theorem twice_t_le (k : ℕ) : 2 * t k ≤ m k + 1 := by unfold t; omega

theorem t_le_low (k : ℕ) (hf : 0 < f k) : 2 * t k ≤ low k := by
  have := twice_t_le k
  have h1 : 2 * (m k + a k) ≤ 2 * (m k + a k) * f k := Nat.le_mul_of_pos_right _ hf
  have := m_pos k
  unfold low
  omega

theorem low_le_k (k : ℕ) : low k ≤ k := (low_le k).trans (Nat.sub_le _ _)

/-- `2^k` is filled exactly by `groups` packed banks. -/
theorem fill (k : ℕ) (hf : 0 < f k) :
    2 ^ k = groups k * AdaptiveDFT.FlatMiddleSchedulerRAM.capacity (W k) (2 ^ low k) (slots k) := by
  have h1 := f_pos_imp k hf
  have h2 := low_le k
  unfold AdaptiveDFT.FlatMiddleSchedulerRAM.capacity groups W slots
  rw [← pow_add, ← pow_add, ← pow_add]
  congr 1
  unfold tail
  omega

/-! ## Eventual positivity of the fold count -/

theorem bitsAt_le' (β S : ℕ) : Policy.bitsAt β S ≤ 2 * β := by
  unfold Policy.bitsAt
  have h : 2 ^ (2 * β) * 8 ^ (2 * S) / 17 ^ (2 * S) ≤ 2 ^ (2 * β) := by
    apply Nat.div_le_of_le_mul
    rw [Nat.mul_comm]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by norm_num) _)
  rcases Nat.eq_zero_or_pos (2 ^ (2 * β) * 8 ^ (2 * S) / 17 ^ (2 * S)) with h0 | h0
  · rw [h0]; simp
  · exact (Nat.log_mono_right h).trans (Nat.log_pow (by norm_num) _).le

theorem r_le (k : ℕ) (p : Fin (shape k).L) : (shape k).r p ≤ 2 * beta k := bitsAt_le' _ _

theorem L_le_beta (k : ℕ) : L k ≤ beta k := by
  have h3 : 3 ^ L k ≤ 2 ^ beta k := by
    have : L k ≤ Nat.log 3 (2 ^ beta k) := by
      unfold L Policy.oddL; dsimp only; split_ifs <;> omega
    exact (Nat.pow_le_pow_right (by norm_num) this).trans (Nat.pow_log_le_self 3 (by positivity))
  have h2 : 2 ^ L k ≤ 3 ^ L k := Nat.pow_le_pow_left (by norm_num) _
  exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).1 (h2.trans h3)

theorem labelBits_le (k : ℕ) : labelBits k ≤ L k * (2 * beta k) := by
  unfold labelBits Shape.labelBits
  calc ∑ p : Fin (shape k).L, (shape k).r p ≤ ∑ _p : Fin (shape k).L, 2 * beta k :=
        Finset.sum_le_sum fun p _ => r_le k p
    _ = L k * (2 * beta k) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]; rfl

theorem a_le (k : ℕ) : a k ≤ L k * 4 ^ beta k + L k := by
  unfold a Shape.auxDim Shape.outTotal
  have : ∑ q : Fin (shape k).L, (2 ^ (shape k).r q - 1) ≤ ∑ _q : Fin (shape k).L, 4 ^ beta k := by
    apply Finset.sum_le_sum; intro q _
    have h : 2 ^ (shape k).r q ≤ 4 ^ beta k := by
      calc 2 ^ (shape k).r q ≤ 2 ^ (2 * beta k) := Nat.pow_le_pow_right (by norm_num) (r_le k q)
        _ = 4 ^ beta k := by rw [pow_mul]; norm_num
    exact (Nat.sub_le _ _).trans h
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
  calc _ ≤ (shape k).L * 4 ^ beta k + (shape k).L := by omega
    _ = _ := rfl

theorem reserve_le (k : ℕ) : reserve k ≤ m k + 1 := by
  unfold reserve
  have h : R k ≤ 2 ^ (2 * t k) := Nat.choose_le_two_pow _ _
  exact (Nat.clog_mono_right 2 h).trans ((Nat.clog_pow 2 _ (by norm_num)).le.trans (twice_t_le k))

/-- The combined demand of the fold count. -/
theorem demand_le (k : ℕ) :
    reserve k + labelBits k + 2 * (m k + a k) ≤ 3 * m k + 1 + 6 * 8 ^ beta k := by
  have h1 := reserve_le k
  have h2 := labelBits_le k
  have h3 := a_le k
  have hLb := L_le_beta k
  have hb : beta k ≤ 2 ^ beta k := (Nat.lt_two_pow_self).le
  have h4 : L k * 4 ^ beta k ≤ 8 ^ beta k := by
    calc L k * 4 ^ beta k ≤ 2 ^ beta k * 4 ^ beta k := Nat.mul_le_mul_right _ (hLb.trans hb)
      _ = 8 ^ beta k := by rw [← mul_pow]; norm_num
  have h5 : L k * (2 * beta k) ≤ 2 * 8 ^ beta k := by
    have : beta k ≤ 4 ^ beta k :=
      hb.trans (Nat.pow_le_pow_left (by norm_num) _)
    calc L k * (2 * beta k) ≤ 2 * (L k * 4 ^ beta k) := by nlinarith
      _ ≤ 2 * 8 ^ beta k := by omega
  have h6 : L k ≤ 8 ^ beta k :=
    hLb.trans (hb.trans (Nat.pow_le_pow_left (by norm_num) _))
  omega

theorem eventually_z : ∀ᶠ k : ℕ in atTop, 2 ≤ Policy.z k :=
  Policy.z_tendsto.eventually_ge_atTop 2

theorem m_small (k : ℕ) (hz : 2 ≤ Policy.z k) : 6 * m k + 4 ≤ k := by
  have h3 : 3 * Policy.z k ≤ Policy.u k := by unfold Policy.z; omega
  have hk : 2 ^ (3 * Policy.z k) ≤ k + 1 :=
    (Nat.pow_le_pow_right (by norm_num) h3).trans (Nat.pow_log_le_self 2 (by omega))
  have h16 : 16 ≤ 4 ^ Policy.z k :=
    (show 16 = 4 ^ 2 by norm_num) ▸ Nat.pow_le_pow_right (by norm_num) hz
  have he : 2 ^ (3 * Policy.z k) = 2 ^ Policy.z k * 4 ^ Policy.z k := by
    rw [show 3 * Policy.z k = Policy.z k + 2 * Policy.z k by ring, pow_add, pow_mul]; norm_num
  have hpos : 4 ≤ 2 ^ Policy.z k :=
    (show 4 = 2 ^ 2 by norm_num) ▸ Nat.pow_le_pow_right (by norm_num) hz
  have h16' : 16 * 2 ^ Policy.z k ≤ 2 ^ Policy.z k * 4 ^ Policy.z k := by
    rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ h16
  unfold m Policy.m
  omega

theorem sqrt_log_large (T : ℝ) : ∀ᶠ k : ℕ in atTop, T ≤ Real.sqrt (logWidth k) := by
  filter_upwards [eventually_ge_atTop ⌈Real.exp (T ^ 2)⌉₊] with k hk
  have hk' : Real.exp (T ^ 2) ≤ (k : ℝ) + 1 := by
    have := Nat.ceil_le.mp hk; linarith
  have hl : T ^ 2 ≤ logWidth k := by
    unfold logWidth
    rw [Real.le_log_iff_exp_le (by positivity)]
    exact hk'
  calc T ≤ |T| := le_abs_self T
    _ = Real.sqrt (T ^ 2) := (Real.sqrt_sq_eq_abs T).symm
    _ ≤ Real.sqrt (logWidth k) := Real.sqrt_le_sqrt hl

theorem beta_small : ∀ᶠ k : ℕ in atTop, 12 * 8 ^ beta k ≤ k := by
  set a' : ℝ := Policy.axisLimit + 1
  have hwm := Policy.weight_margin 0 (show Policy.axisLimit < a' by linarith)
  have ha' : 0 < a' := by
    have : 0 < Policy.axisLimit := by
      unfold Policy.axisLimit; have := Policy.Finf_pos; positivity
    linarith
  filter_upwards [hwm, sqrt_log_large (Real.log 24 + 3 * a' + 1)] with k h1 h2
  simp only [zero_mul, pow_zero, one_mul] at h1
  set s := Real.sqrt (logWidth k)
  have hl24 : 0 < Real.log 24 := Real.log_pos (by norm_num)
  have hs1 : 1 ≤ s := by linarith
  have hss : s ^ 2 = logWidth k := Real.sq_sqrt (by unfold logWidth; exact Real.log_nonneg (by
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith))
  have h8 : ((8 ^ beta k : ℕ) : ℝ) ≤ Real.exp (3 * a' * s) := by
    have : ((8 ^ beta k : ℕ) : ℝ) = ((2 : ℝ) ^ beta k) ^ 3 := by
      push_cast; rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [this]
    have h0 : (0 : ℝ) ≤ 2 ^ beta k := by positivity
    calc ((2 : ℝ) ^ beta k) ^ 3 ≤ (squareRootEnvelope a' k) ^ 3 := pow_le_pow_left₀ h0 h1 3
      _ = Real.exp (3 * a' * s) := by
        unfold squareRootEnvelope; rw [← Real.exp_nat_mul]; congr 1; simp only [s]; push_cast; ring
  have hexp : Real.log 24 + 3 * a' * s ≤ logWidth k := by
    rw [← hss]; nlinarith
  have hk1 : (24 : ℝ) * Real.exp (3 * a' * s) ≤ (k : ℝ) + 1 := by
    have := Real.exp_le_exp.mpr hexp
    rw [Real.exp_add, Real.exp_log (by norm_num)] at this
    unfold logWidth at this
    rwa [Real.exp_log (by positivity)] at this
  have hk0 : (1 : ℝ) ≤ k := by
    have : (24 : ℝ) ≤ 24 * Real.exp (3 * a' * s) := by
      have := Real.one_le_exp (show 0 ≤ 3 * a' * s by positivity); linarith
    linarith
  have : ((12 * 8 ^ beta k : ℕ) : ℝ) ≤ k := by
    push_cast at h8 ⊢; nlinarith
  exact_mod_cast this

/-- Eventually the fold count is positive. -/
theorem eventually_f_pos : ∀ᶠ k : ℕ in atTop, 0 < f k := by
  filter_upwards [eventually_z, beta_small] with k hz hb
  have h1 := demand_le k
  have h2 := m_small k hz
  have hpos : 0 < 2 * (m k + a k) := by have := m_pos k; omega
  unfold f
  apply Nat.div_pos _ hpos
  omega

/-! ## Caps -/

/-- Every small cap used by the step is below `(2^k+2)^2` once `k ≥ 4`. -/
theorem small_le_peak (k deg : ℕ) (hk : 4 ≤ k) (hd : 2 ≤ deg) :
    12 * 2 ^ k + 20 ≤ (2 ^ k + 2) ^ deg := by
  have h8 : 16 ≤ 2 ^ k := (show 16 = 2 ^ 4 by norm_num) ▸ Nat.pow_le_pow_right (by norm_num) hk
  calc 12 * 2 ^ k + 20 ≤ (2 ^ k + 2) ^ 2 := by nlinarith
    _ ≤ (2 ^ k + 2) ^ deg := Nat.pow_le_pow_right (by omega) hd

theorem W_le (k : ℕ) (hf : 0 < f k) :
    W k * slots k * 2 ^ low k ≤ 2 ^ k := by
  rw [fill k hf]
  unfold AdaptiveDFT.FlatMiddleSchedulerRAM.capacity groups
  exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)

theorem peak_le (k : ℕ) (hf : 0 < f k) :
    AdaptiveDFT.FlatMiddleSchedulerRAM.peak (W k) (R k) (2 ^ low k) (slots k) (2 ^ k) ≤
      12 * 2 ^ k + 20 := by
  have hc := W_le k hf
  have hW := W_pos k
  have hS : 0 < slots k := Nat.two_pow_pos _
  have hV : 0 < 2 ^ low k := Nat.two_pow_pos _
  have hRS := R_le_slots k
  have hWS : W k * slots k ≤ 2 ^ k :=
    le_trans (Nat.le_mul_of_pos_right _ hV) hc
  have hWl : W k ≤ 2 ^ k := le_trans (Nat.le_mul_of_pos_right _ hS) hWS
  have hSl : slots k ≤ 2 ^ k := le_trans (Nat.le_mul_of_pos_left _ hW) hWS
  have hVl : 2 ^ low k ≤ 2 ^ k := le_trans (Nat.le_mul_of_pos_left _ (Nat.mul_pos hW hS)) hc
  have hWR : W k * R k ≤ W k * slots k := Nat.mul_le_mul_left _ hRS
  have hWRV : W k * R k * 2 ^ low k ≤ W k * slots k * 2 ^ low k := Nat.mul_le_mul_right _ hWR
  have hch : AdaptiveDFT.FlatMiddleSchedulerRAM.chunks (R k) (slots k) ≤ slots k := by
    unfold AdaptiveDFT.FlatMiddleSchedulerRAM.chunks
    have := Nat.div_le_self (slots k - 1) (R k)
    omega
  unfold AdaptiveDFT.FlatMiddleSchedulerRAM.peak AdaptiveDFT.FlatMiddleSchedulerRAM.capacity
  omega

theorem final_le (k : ℕ) : 2 ^ k + 2 ^ low k * 2 ^ tail k + tail k + 4 ≤ 12 * 2 ^ k + 20 := by
  have h : 2 ^ low k * 2 ^ tail k = 2 ^ k := by rw [← pow_add, split]
  have ht : tail k ≤ 2 ^ k := (Nat.sub_le _ _).trans Nat.lt_two_pow_self.le
  omega

end
end Multiscale.WidthPlan


