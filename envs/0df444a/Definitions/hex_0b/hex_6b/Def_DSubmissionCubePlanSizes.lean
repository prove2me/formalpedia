-- Prove2me | Definitions.hex_0b.hex_6b.Def_DSubmissionCubePlanSizes
-- name    : DSubmissionCubePlanSizes
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T14:47:29.434173+00:00
-- url     : https://prove2.me/theorems/0b6bf2b7-49e2-5793-abc7-4e5c93586220
-- title:
--   D module Submission.Cube.PlanSizes
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_73.hex_19.Def_DSubmissionCubeTopLevel
import Definitions.hex_e0.hex_6b.Def_DSubmissionMultiscaleInputsWidth
import Definitions.hex_4b.hex_86.Def_DSubmissionAdaptiveNativeAdaptiveWalshRecurrence
import Definitions.hex_4c.hex_54.Def_DSubmissionAdaptiveNativeLinearMiddleTightMargin
import Definitions.hex_ab.hex_3e.Def_DSubmissionCubePolicy
import Definitions.hex_c7.hex_68.Def_DSubmissionCubeWidthPlan
import Definitions.hex_52.hex_97.Def_DSubmissionMultiscaleBank
import Definitions.hex_49.hex_c9.Def_DSubmissionMultiscaleBoundaryOK
import Definitions.hex_b8.hex_e0.Def_DSubmissionMultiscaleSignature3
import Definitions.hex_3a.hex_fa.Def_DSubmissionMultiscaleAmbient2

set_option autoImplicit false

/-! # Sizes of the cube planner and their counting facts

The size measures of the cube planner (`Cube/PlannerSpec.lean`), with the two counting facts
proved here:

* `small k = 2^(2(m+a) + 2·labelBits + 2L + 2t) + k` dominates every non-chart table of the
  planner (labels `W`, keys `≤ W²`, local labels `2^ell ≤ W`, groups `≤ 2^L·W`, the grade
  tables and the event tables of size `2^{O(m)}`, the parameter search `poly(k)`).
  **`small_dom`**: `(small k + 2)^D ≤ V k` eventually, for every `D`, where
  `V = 2^{f·2(m+a)} = 2^low` is the chart length. Here `m = 2^z + 1 ≤ 2√(k+1)` (a power
  `k^{1/2-o(1)}`, much larger than the multiscale `k^{1/3}`), so the domination is checked
  with care: with `Z = 2^z`, `X = 8^β`,
  `smallExp ≤ 5Z + 14X + 6`, `u ≤ 4Z + 4200`, and the fold loss
  `k - low ≤ reserve + labelBits + 2(m+a) ≤ 3Z + 6X + 3` (`WidthPlan.demand_le`). Eventually
  `4(14D+6)·X ≤ k` (`beta_pow_small`, from `Policy.weight_margin`) and `4(9D+3)·Z ≤ Z² ≤ k+1`
  (`z → ∞`, `Policy.two_pow_z_sq_le`), so `D·(smallExp + u + 2) ≤ low`. In particular
  `small = 2^{O(√k)} = 2^{o(k)}` while `V ≥ 2^{k - O(√k)}`.
* **`planSize_le`**: `planSize k = (chartCount k + 1)·V k ≤ 2^k` eventually. The charts are
  `chartCount ≤ 9·m·W³ - 1` tapes (`nK ≤ W²`, `2^ell ≤ W`), and `2^k ≥ W·2^m·V`
  (`WidthPlan.W_le`), so it suffices that `9·m·W² ≤ 2^m`. This holds since `W = 2^labelBits`
  with `labelBits ≤ 2β²` is only `2^{O(β²)}` while `m` beats every power of `2^β`
  (`m_large`, from `Policy.width_margin` at `ρ = 3/4` and `beta_pow_small`).
  So the planner's work `C·(planSize + 1)` is at most `ordinaryForm (2C) 0 k`
  (`prepare_le_form`) without any comparison with the bank's work (contrast with the
  multiscale `plan_le_bank`). -/

namespace Cube.PlannerSpec
open Finset Filter
open Cube.WidthPlan
open Cube.Policy (beta L d)
open Multiscale (Shape)
open AdaptiveDFT.AdaptiveWalshRecurrence (logWidth squareRootEnvelope)
noncomputable section

/-! ## Sizes -/

abbrev Sh (k : ℕ) : Shape := shape k
abbrev Bk (k : ℕ) : (Sh k).Banks := banks k

/-- The chart volume `2^{f·2(m+a)}` (length of every chart tape; `= 2^low`). -/
def V (k : ℕ) : ℕ := 2 ^ (f k * (2 * (m k + a k)))

/-- Exponent of the small measure. -/
def smallExp (k : ℕ) : ℕ := 2 * (m k + a k) + 2 * labelBits k + 2 * L k + 2 * t k

/-- The small measure: dominates every non-chart table, `2^{O(√k)}`. -/
def small (k : ℕ) : ℕ := 2 ^ smallExp k + k

theorem le_small (k : ℕ) : k ≤ small k := Nat.le_add_left _ _

theorem V_eq (k : ℕ) : V k = 2 ^ low k := by unfold V low; rw [Nat.mul_comm]

/-- The realized keys, in plan order. -/
def keys (k : ℕ) : List (Sh k).Key := (Sh k).keyList (Bk k)
def nK (k : ℕ) : ℕ := (keys k).length
/-- Key `e` (with the default of `Shape.freePrepared`). -/
def key (k e : ℕ) : (Sh k).Key := (keys k).getD e ⟨∅, fun _ => 0, fun _ => 0, fun _ => 0⟩
/-- Local label bits of key `e`. -/
def ell (k e : ℕ) : ℕ := (Sh k).ell (key k e)

/-- Endpoint charts: two per local label of every key. -/
def nEnds (k : ℕ) : ℕ := ∑ e ∈ range (nK k), 2 * 2 ^ ell k e
/-- Route charts: two per query and local label of every key. -/
def nRoutes (k : ℕ) : ℕ := ∑ e ∈ range (nK k), 2 * m k * 2 ^ ell k e
/-- Charged charts: two per query and label. -/
def nLabel (k : ℕ) : ℕ := 2 * m k * W k

/-- Number of chart tapes of length `V` the planner writes (`2` = chirp chart, gauge table). -/
def chartCount (k : ℕ) : ℕ := 2 + nEnds k + nRoutes k + nLabel k

/-- The plan size measure: `(chartCount + 1)` tapes of length `V`. -/
def planSize (k : ℕ) : ℕ := (chartCount k + 1) * V k

/-! ## Asymptotics of `beta`, `z` and `u` -/

/-- Copied from `WidthPlan` (private there). -/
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

/-- Eventually `c·(2^β)^e ≤ k` (the argument of `WidthPlan.beta_small`, any `c`, `e`). -/
theorem beta_pow_small (c e : ℕ) : ∀ᶠ k : ℕ in atTop, c * (2 ^ beta k) ^ e ≤ k := by
  set a' : ℝ := Policy.axisLimit + 1
  have hwm := Policy.weight_margin 0 (show Policy.axisLimit < a' by linarith)
  have ha' : 0 < a' := by
    have : 0 ≤ Policy.axisLimit := by unfold Policy.axisLimit; exact Real.sqrt_nonneg _
    linarith
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have hea : (0 : ℝ) ≤ (e : ℝ) * a' := by positivity
  filter_upwards [hwm, sqrt_log_large (Real.log (2 * c + 2) + e * a' + 1)] with k h1 h2
  simp only [zero_mul, pow_zero, one_mul] at h1
  set s := Real.sqrt (logWidth k)
  have hl24 : 0 < Real.log (2 * c + 2) := Real.log_pos (by linarith)
  have hs1 : 1 ≤ s := by linarith
  have hss : s ^ 2 = logWidth k := Real.sq_sqrt (by unfold logWidth; exact Real.log_nonneg (by
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith))
  have h8 : (((2 ^ beta k) ^ e : ℕ) : ℝ) ≤ Real.exp (e * a' * s) := by
    push_cast
    have h0 : (0 : ℝ) ≤ 2 ^ beta k := by positivity
    calc ((2 : ℝ) ^ beta k) ^ e ≤ (squareRootEnvelope a' k) ^ e := pow_le_pow_left₀ h0 h1 e
      _ = Real.exp (e * a' * s) := by
        unfold squareRootEnvelope; rw [← Real.exp_nat_mul]; congr 1; simp only [s]; ring
  have hexp : Real.log (2 * c + 2) + e * a' * s ≤ logWidth k := by
    rw [← hss]
    have hs0 : 0 ≤ s := by linarith
    have := mul_le_mul_of_nonneg_left h2 hs0
    nlinarith
  have hk1 : (2 * c + 2 : ℝ) * Real.exp (e * a' * s) ≤ (k : ℝ) + 1 := by
    have := Real.exp_le_exp.mpr hexp
    rw [Real.exp_add, Real.exp_log (by positivity)] at this
    unfold logWidth at this
    rwa [Real.exp_log (by positivity)] at this
  have hE : 1 ≤ Real.exp (e * a' * s) := Real.one_le_exp (by positivity)
  have hcE := mul_le_mul_of_nonneg_left h8 hc0
  have : ((c * (2 ^ beta k) ^ e : ℕ) : ℝ) ≤ k := by
    push_cast at hcE ⊢
    nlinarith
  exact_mod_cast this

theorem z_large (c : ℕ) : ∀ᶠ k : ℕ in atTop, c ≤ 2 ^ Policy.z k := by
  filter_upwards [Policy.eventually_z c] with k hk
  exact hk.trans Nat.lt_two_pow_self.le

/-- `u ≤ 4·2^z + 4200` (from `z = ⌊u/2⌋ - 16⌊√u⌋`). -/
theorem u_le (k : ℕ) : Policy.u k ≤ 4 * 2 ^ Policy.z k + 4200 := by
  have hz : Policy.z k = Policy.u k / 2 - 16 * Nat.sqrt (Policy.u k) := rfl
  have hzl : Policy.z k < 2 ^ Policy.z k := Nat.lt_two_pow_self
  have hss : Nat.sqrt (Policy.u k) * Nat.sqrt (Policy.u k) ≤ Policy.u k := Nat.sqrt_le _
  generalize Policy.u k = u at hz hss ⊢
  generalize Nat.sqrt u = s at hz hss ⊢
  by_cases hs : 64 ≤ s
  · have h64 : 64 * s ≤ s * s := Nat.mul_le_mul_right s hs
    generalize s * s = q at hss h64
    omega
  · omega

theorem k_lt (k : ℕ) : k + 1 < 2 ^ (Policy.u k + 1) := Nat.lt_pow_succ_log_self (by norm_num) _

/-! ## Bounds on the exponents -/

theorem L_le_X (k : ℕ) : L k ≤ 8 ^ beta k := by
  have h1 := L_le_beta k
  have h2 : beta k < 2 ^ beta k := Nat.lt_two_pow_self
  have h3 : 2 ^ beta k ≤ 8 ^ beta k := Nat.pow_le_pow_left (by norm_num) _
  omega

theorem eight_eq (k : ℕ) : (2 ^ beta k) ^ 3 = 8 ^ beta k := by
  rw [← pow_mul, mul_comm, pow_mul]; norm_num

theorem smallExp_le (k : ℕ) : smallExp k ≤ 5 * 2 ^ Policy.z k + 14 * 8 ^ beta k + 6 := by
  have h1 := demand_le k
  have h2 := L_le_X k
  have h3 := twice_t_le k
  have hm : m k = 2 ^ Policy.z k + 1 := rfl
  have hr : reserve k = m k := rfl
  unfold smallExp
  omega

theorem loss_le (k : ℕ) :
    reserve k + labelBits k + 2 * (m k + a k) ≤ 3 * 2 ^ Policy.z k + 6 * 8 ^ beta k + 3 := by
  have h1 := demand_le k
  have hm : m k = 2 ^ Policy.z k + 1 := rfl
  omega

/-- The fold count loses less than one fold: `k ≤ low + reserve + labelBits + 2(m+a)`. -/
theorem k_le_low (k : ℕ) : k ≤ low k + (reserve k + labelBits k + 2 * (m k + a k)) := by
  have hpos : 0 < 2 * (m k + a k) := by have := m_pos k; omega
  have h : k - (reserve k + labelBits k) < 2 * (m k + a k) * (f k + 1) := by
    unfold f; exact Nat.lt_mul_div_succ _ hpos
  have hl : low k = 2 * (m k + a k) * f k := rfl
  rw [Nat.mul_add, Nat.mul_one] at h
  omega

theorem small_two_le (k : ℕ) : small k + 2 ≤ 2 ^ (smallExp k + Policy.u k + 2) := by
  have h1 := k_lt k
  have hx : 1 ≤ 2 ^ smallExp k := Nat.one_le_two_pow
  have hy : 1 ≤ 2 ^ (Policy.u k + 1) := Nat.one_le_two_pow
  have he : 2 ^ (smallExp k + Policy.u k + 2) = 2 * (2 ^ smallExp k * 2 ^ (Policy.u k + 1)) := by
    rw [← pow_add, ← pow_succ']; ring_nf
  have h2 : 2 ^ smallExp k ≤ 2 ^ smallExp k * 2 ^ (Policy.u k + 1) := Nat.le_mul_of_pos_right _ hy
  have h3 : 2 ^ (Policy.u k + 1) ≤ 2 ^ smallExp k * 2 ^ (Policy.u k + 1) :=
    Nat.le_mul_of_pos_left _ hx
  unfold small
  omega

/-! ## `small_dom` -/

/-- The arithmetic core of `small_dom`. -/
theorem budget (D X Z k S u loss low : ℕ) (hX : 4 * ((14 * D + 6) * X) ≤ k)
    (hZ : 4 * (9 * D + 3) ≤ Z) (hsq : Z * Z ≤ k + 1) (hk : 4 * (4208 * D + 3) ≤ k)
    (hS : S ≤ 5 * Z + 14 * X + 6) (hu : u ≤ 4 * Z + 4200) (hloss : loss ≤ 3 * Z + 6 * X + 3)
    (hlow : k ≤ low + loss) : D * (S + u + 2) ≤ low := by
  have hZZ : 4 * ((9 * D + 3) * Z) ≤ Z * Z := by
    rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right Z hZ
  have h1 : D * (S + u + 2) ≤ D * (9 * Z + 14 * X + 4208) :=
    Nat.mul_le_mul_left D (by omega)
  have e : D * (9 * Z + 14 * X + 4208) + (3 * Z + 6 * X + 3) =
      (9 * D + 3) * Z + (14 * D + 6) * X + (4208 * D + 3) := by ring
  omega

/-- **`small_dom`**: the small measure is eventually below every power-of-`V` budget. -/
theorem small_dom (D : ℕ) : ∀ᶠ k in atTop, (small k + 2) ^ D ≤ V k := by
  filter_upwards [beta_pow_small (4 * (14 * D + 6)) 3, z_large (4 * (9 * D + 3)),
    eventually_ge_atTop (4 * (4208 * D + 3))] with k hX hZ hk
  rw [eight_eq, Nat.mul_assoc] at hX
  have hb := budget D (8 ^ beta k) (2 ^ Policy.z k) k (smallExp k) (Policy.u k)
    (reserve k + labelBits k + 2 * (m k + a k)) (low k) hX hZ (Policy.two_pow_z_sq_le k) hk
    (smallExp_le k) (u_le k) (loss_le k) (k_le_low k)
  rw [V_eq]
  calc (small k + 2) ^ D ≤ (2 ^ (smallExp k + Policy.u k + 2)) ^ D :=
        Nat.pow_le_pow_left (small_two_le k) D
    _ = 2 ^ (D * (smallExp k + Policy.u k + 2)) := by rw [← pow_mul, Nat.mul_comm]
    _ ≤ 2 ^ low k := Nat.pow_le_pow_right (by norm_num) hb

/-! ## `m` beats every power of `2^β` -/

theorem Q_pos (k : ℕ) : 1 ≤ Policy.Q k := (aux_succ_le k).trans' (Nat.le_add_left _ _)

/-- `log(w+1) ≤ (3/4)·log(k+1)` gives `(w+1)^4 ≤ (k+1)^3`. -/
theorem pow_of_logWidth {w k : ℕ} (h : logWidth w ≤ 3 / 4 * logWidth k) :
    (w + 1) ^ 4 ≤ (k + 1) ^ 3 := by
  unfold logWidth at h
  have hw : (0 : ℝ) < (w : ℝ) + 1 := by positivity
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have h' : Real.log (((w : ℝ) + 1) ^ 4) ≤ Real.log (((k : ℝ) + 1) ^ 3) := by
    rw [Real.log_pow, Real.log_pow]; push_cast; linarith
  have := (Real.log_le_log_iff (by positivity) (by positivity)).1 h'
  exact_mod_cast this

/-- **`m` is eventually larger than `C·(2^β)^e`**, for all constants `C`, `e`: if `m ≤ E` then
the child width `Q·⌊k/m⌋ ≥ ⌊k/E⌋` of `Policy.width_margin` (at `ρ = 3/4`) forces
`k^4 < E^4·(k+1)^3`, against `8E^4 ≤ k` (`beta_pow_small`). -/
theorem m_large (C e : ℕ) : ∀ᶠ k : ℕ in atTop, C * (2 ^ beta k) ^ e < m k := by
  filter_upwards [Policy.width_margin 1 (show (1 / 2 : ℝ) < 3 / 4 by norm_num),
    beta_pow_small (8 * C ^ 4) (4 * e), eventually_ge_atTop 1] with k hw hb hk1
  set E := C * (2 ^ beta k) ^ e with hE
  by_contra hcon
  have hmE : m k ≤ E := Nat.le_of_not_lt hcon
  have hm0 := m_pos k
  have hE0 : 0 < E := lt_of_lt_of_le hm0 hmE
  set w := 1 * Policy.Q k * (k / m k) with hwdef
  have hlog := hw w le_rfl
  have hpow := pow_of_logWidth hlog
  have hdiv : k / E ≤ k / m k := Nat.div_le_div_left hmE hm0
  have hwge : k / E ≤ w := by
    have : k / m k ≤ w := by
      rw [hwdef, one_mul]; exact Nat.le_mul_of_pos_left _ (Q_pos k)
    omega
  have hlt : k < E * (w + 1) :=
    (Nat.lt_mul_div_succ k hE0).trans_le (Nat.mul_le_mul_left E (by omega))
  have h4 : k ^ 4 < E ^ 4 * (w + 1) ^ 4 := by
    rw [← mul_pow]; exact Nat.pow_lt_pow_left hlt (by norm_num)
  have hE4 : 8 * E ^ 4 ≤ k := by
    have e1 : E ^ 4 = C ^ 4 * (2 ^ beta k) ^ (4 * e) := by
      rw [hE, mul_pow, ← pow_mul, Nat.mul_comm e 4]
    rw [e1, ← Nat.mul_assoc]; exact hb
  have hk3 : (k + 1) ^ 3 ≤ 8 * k ^ 3 := by
    have : k + 1 ≤ 2 * k := by omega
    calc (k + 1) ^ 3 ≤ (2 * k) ^ 3 := Nat.pow_le_pow_left this 3
      _ = 8 * k ^ 3 := by ring
  have h5 : E ^ 4 * (w + 1) ^ 4 ≤ E ^ 4 * (8 * k ^ 3) :=
    Nat.mul_le_mul_left _ (hpow.trans hk3)
  have h6 : E ^ 4 * (8 * k ^ 3) ≤ k * k ^ 3 := by
    rw [show E ^ 4 * (8 * k ^ 3) = (8 * E ^ 4) * k ^ 3 by ring]
    exact Nat.mul_le_mul_right _ hE4
  have h7 : k * k ^ 3 = k ^ 4 := by ring
  omega

/-! ## `planSize ≤ 2^k` -/

theorem two_mul_le_two_pow (j : ℕ) : 2 * j ≤ 2 ^ j := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  · have h : j - 1 < 2 ^ (j - 1) := Nat.lt_two_pow_self
    have e : 2 ^ j = 2 * 2 ^ (j - 1) := by
      rw [← pow_succ']; congr 1; omega
    omega

/-- `m·2^A ≤ 2^m` once `2A ≤ m`. -/
theorem mul_two_pow_le {A n : ℕ} (h : 2 * A ≤ n) : n * 2 ^ A ≤ 2 ^ n := by
  have hj := two_mul_le_two_pow (n - A)
  have e : 2 ^ n = 2 ^ (n - A) * 2 ^ A := by rw [← pow_add]; congr 1; omega
  rw [e]
  exact Nat.mul_le_mul_right _ (by omega)

theorem W_eq (k : ℕ) : W k = 2 ^ labelBits k := rfl

theorem ell_le (k e : ℕ) : ell k e ≤ labelBits k := Multiscale.InputsWidth.ell_le (Sh k) (key k e)

theorem nK_le (k : ℕ) : nK k ≤ W k * W k :=
  Multiscale.InputsWidth.keyList_length_le (Sh k) (Bk k)

theorem two_pow_ell_le (k e : ℕ) : 2 ^ ell k e ≤ W k :=
  Nat.pow_le_pow_right (by norm_num) (ell_le k e)

theorem nEnds_le (k : ℕ) : nEnds k ≤ 2 * (W k * W k * W k) := by
  unfold nEnds
  calc ∑ e ∈ range (nK k), 2 * 2 ^ ell k e ≤ ∑ _e ∈ range (nK k), 2 * W k :=
        sum_le_sum fun e _ => Nat.mul_le_mul_left 2 (two_pow_ell_le k e)
    _ = nK k * (2 * W k) := by rw [sum_const, card_range, smul_eq_mul]
    _ ≤ (W k * W k) * (2 * W k) := Nat.mul_le_mul_right _ (nK_le k)
    _ = 2 * (W k * W k * W k) := by ring

theorem nRoutes_le (k : ℕ) : nRoutes k ≤ 2 * m k * (W k * W k * W k) := by
  unfold nRoutes
  calc ∑ e ∈ range (nK k), 2 * m k * 2 ^ ell k e ≤ ∑ _e ∈ range (nK k), 2 * m k * W k :=
        sum_le_sum fun e _ => Nat.mul_le_mul_left _ (two_pow_ell_le k e)
    _ = nK k * (2 * m k * W k) := by rw [sum_const, card_range, smul_eq_mul]
    _ ≤ (W k * W k) * (2 * m k * W k) := Nat.mul_le_mul_right _ (nK_le k)
    _ = 2 * m k * (W k * W k * W k) := by ring

theorem chartCount_le (k : ℕ) : chartCount k + 1 ≤ 9 * m k * (W k * W k * W k) := by
  have h1 := nEnds_le k
  have h2 := nRoutes_le k
  have hW : 1 ≤ W k := W_pos k
  have hm : 1 ≤ m k := m_pos k
  have hW3 : W k ≤ W k * W k * W k := by
    have : 1 ≤ W k * W k := Nat.one_le_iff_ne_zero.2 (by positivity)
    calc W k = 1 * W k := (one_mul _).symm
      _ ≤ W k * W k * W k := Nat.mul_le_mul_right _ this
  have hP : 1 ≤ W k * W k * W k := hW.trans hW3
  have hmP : W k * W k * W k ≤ m k * (W k * W k * W k) := Nat.le_mul_of_pos_left _ hm
  have hmW : m k * W k ≤ m k * (W k * W k * W k) := Nat.mul_le_mul_left _ hW3
  have hmP1 : 1 ≤ m k * (W k * W k * W k) := hP.trans hmP
  unfold chartCount nLabel
  have e1 : 2 * m k * (W k * W k * W k) = 2 * (m k * (W k * W k * W k)) := by ring
  have e2 : 9 * m k * (W k * W k * W k) = 9 * (m k * (W k * W k * W k)) := by ring
  have e3 : 2 * m k * W k = 2 * (m k * W k) := by ring
  rw [e1] at h2; rw [e2, e3]
  omega

/-- `9·m·W² ≤ 2^m` eventually (`W = 2^labelBits`, `labelBits ≤ 2β²`, `m > 16·4^β`). -/
theorem labels_small : ∀ᶠ k : ℕ in atTop, 9 * m k * (W k * W k) ≤ 2 ^ m k := by
  filter_upwards [m_large 16 2] with k hm
  have hlb : labelBits k ≤ 2 * (beta k * beta k) := by
    have h1 := labelBits_le k
    have h2 := L_le_beta k
    have : L k * (2 * beta k) ≤ beta k * (2 * beta k) := Nat.mul_le_mul_right _ h2
    have e : beta k * (2 * beta k) = 2 * (beta k * beta k) := by ring
    omega
  have hbb : beta k * beta k ≤ (2 ^ beta k) ^ 2 := by
    have h : beta k ≤ 2 ^ beta k := Nat.lt_two_pow_self.le
    rw [sq]; exact Nat.mul_le_mul h h
  have hone : 1 ≤ (2 ^ beta k) ^ 2 := Nat.one_le_pow _ _ (Nat.two_pow_pos _)
  have hA : 2 * (2 * labelBits k + 4) ≤ m k := by omega
  have hW2 : 9 * (W k * W k) ≤ 2 ^ (2 * labelBits k + 4) := by
    have e : 2 ^ (2 * labelBits k + 4) = 16 * (W k * W k) := by
      rw [W_eq, pow_add, two_mul, pow_add]; ring
    rw [e]; exact Nat.mul_le_mul_right _ (by norm_num)
  calc 9 * m k * (W k * W k) = m k * (9 * (W k * W k)) := by ring
    _ ≤ m k * 2 ^ (2 * labelBits k + 4) := Nat.mul_le_mul_left _ hW2
    _ ≤ 2 ^ m k := mul_two_pow_le hA

/-- **`planSize_le`**: the planner writes at most `2^k` chart cells__m2fee64, eventually. -/
theorem planSize_le : ∀ᶠ k : ℕ in atTop, planSize k ≤ 2 ^ k := by
  filter_upwards [labels_small, eventually_f_pos] with k hl hf
  have hc := chartCount_le k
  have hWl := W_le k hf
  have hs : slots k = 2 ^ m k := rfl
  unfold planSize
  rw [V_eq]
  calc (chartCount k + 1) * 2 ^ low k ≤ 9 * m k * (W k * W k * W k) * 2 ^ low k :=
        Nat.mul_le_mul_right _ hc
    _ = W k * (9 * m k * (W k * W k)) * 2 ^ low k := by ring
    _ ≤ W k * 2 ^ m k * 2 ^ low k :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hl)
    _ = W k * slots k * 2 ^ low k := by rw [hs]
    _ ≤ 2 ^ k := hWl

/-- **The planner work in `ordinaryForm`**: `C·(planSize + 1) ≤ ordinaryForm (2C) 0`. -/
theorem prepare_le_form (C : ℕ) :
    ∀ᶠ k : ℕ in atTop, ((C * (planSize k + 1) : ℕ) : ℝ) ≤ TopLevel.ordinaryForm (2 * C) 0 k := by
  filter_upwards [planSize_le] with k hk
  have h1 : C * (planSize k + 1) ≤ 2 * C * 2 ^ k := by
    have : planSize k + 1 ≤ 2 * 2 ^ k := by have := Nat.one_le_two_pow (n := k); omega
    calc C * (planSize k + 1) ≤ C * (2 * 2 ^ k) := Nat.mul_le_mul_left _ this
      _ = 2 * C * 2 ^ k := by ring
  have hm : (1 : ℝ) ≤ m k := by exact_mod_cast m_pos k
  have hD : (1 : ℝ) ≤ (2 : ℝ) ^ (Policy.D0 * Policy.L k) := one_le_pow₀ (by norm_num)
  have h2 : ((C * (planSize k + 1) : ℕ) : ℝ) ≤ ((2 * C : ℕ) : ℝ) * ((2 ^ k : ℕ) : ℝ) := by
    exact_mod_cast h1
  unfold TopLevel.ordinaryForm
  simp only [zero_mul, pow_zero, mul_one]
  have h0 : (0 : ℝ) ≤ ((2 * C : ℕ) : ℝ) * ((2 ^ k : ℕ) : ℝ) := by positivity
  calc ((C * (planSize k + 1) : ℕ) : ℝ) ≤ ((2 * C : ℕ) : ℝ) * ((2 ^ k : ℕ) : ℝ) := h2
    _ = ((2 * C : ℕ) : ℝ) * ((2 ^ k : ℕ) : ℝ) * 1 * 1 := by ring
    _ ≤ ((2 * C : ℕ) : ℝ) * ((2 ^ k : ℕ) : ℝ) * (m k : ℝ) * (2 : ℝ) ^ (Policy.D0 * Policy.L k) := by
        gcongr

end
end Cube.PlannerSpec


