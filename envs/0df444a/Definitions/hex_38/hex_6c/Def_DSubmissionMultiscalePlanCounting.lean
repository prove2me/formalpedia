-- Prove2me | Definitions.hex_38.hex_6c.Def_DSubmissionMultiscalePlanCounting
-- name    : DSubmissionMultiscalePlanCounting
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T16:22:28.438207+00:00
-- url     : https://prove2.me/theorems/386c26c8-0e06-52d9-87c3-0a99022c2f39
-- title:
--   D module Submission.Multiscale.PlanCounting
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_44.hex_3b.Def_DSubmissionMultiscalePlannerSpec
import Definitions.hex_4c.hex_54.Def_DSubmissionAdaptiveNativeLinearMiddleTightMargin
import Definitions.hex_10.hex_6f.Def_DSubmissionAdaptiveNativeLinearMiddleOptimalEnvelope3
import Definitions.hex_9d.hex_92.Def_DSubmissionMultiscaleWidthPlan

set_option autoImplicit false

/-! # Planner counting facts (work item D4 of `PlannerSpec`)

* `small_dom (D) : ∀ᶠ k, (small k + 2)^D ≤ V k`. With `X = 8^β` and `Z = 2^z`:
  `smallExp ≤ 7Z + 10 + 14X` (from `WidthPlan.demand_le`, `L ≤ β`, `2t ≤ m+1`),
  `k + 2 ≤ 2^(u+1)` with `u ≤ 3Z + 2`, and the fold loss
  `k ≤ low + reserve + labelBits + 2(m+a)` with `reserve + labelBits + 2(m+a) ≤ 3Z + 4 + 6X`.
  Eventually `28(D+1)·X ≤ k` (`beta_small'`, the argument of `WidthPlan.beta_small` with a
  general constant) and `60(D+1)·Z ≤ Z³ ≤ k+1` (`z → ∞`), so
  `D·(smallExp + u + 2) ≤ low`, i.e. `(small+2)^D ≤ 2^low = V`.
* `plan_le_bank : ∃ c, ∀ᶠ k, planSize k ≤ c · bankOrd k`, with `c = 1` and for every `k`.
  `bankOrd` contains the boundary `(0, 1)`; its `freeWork` has per key the query mixing
  work `1800·(2^ell+1)(Rd+1)(V+1)(m+1)(ell+1) ≥ (2+2m)·2^ell·V` (the endpoint and route
  charts of the key), and its last term `150·(W+1)(Rd+1)(V+1)` with `Rd = 2t ≥ m` covers
  `(3 + 2mW)·V` (the label charts, the two volume tapes and the `+1`). -/

namespace Multiscale.PlanCounting
open Finset Filter
open Policy (beta L d)
open AdaptiveDFT.AdaptiveWalshRecurrence (logWidth squareRootEnvelope)
open Multiscale.WidthPlan Multiscale.PlannerSpec
noncomputable section

/-! ## Asymptotics of `beta` and `z` -/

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

/-- `WidthPlan.beta_small` with an arbitrary constant: eventually `c·8^β ≤ k`. -/
theorem beta_small' (c : ℕ) : ∀ᶠ k : ℕ in atTop, c * 8 ^ beta k ≤ k := by
  set a' : ℝ := Policy.axisLimit + 1
  have hwm := Policy.weight_margin 0 (show Policy.axisLimit < a' by linarith)
  have ha' : 0 < a' := by
    have : 0 < Policy.axisLimit := by
      unfold Policy.axisLimit; have := Policy.Finf_pos; positivity
    linarith
  have hc0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  filter_upwards [hwm, sqrt_log_large (Real.log (2 * c + 2) + 3 * a' + 1)] with k h1 h2
  simp only [zero_mul, pow_zero, one_mul] at h1
  set s := Real.sqrt (logWidth k)
  have hl24 : 0 < Real.log (2 * c + 2) := Real.log_pos (by linarith)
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
  have hexp : Real.log (2 * c + 2) + 3 * a' * s ≤ logWidth k := by
    rw [← hss]; nlinarith
  have hk1 : (2 * c + 2 : ℝ) * Real.exp (3 * a' * s) ≤ (k : ℝ) + 1 := by
    have := Real.exp_le_exp.mpr hexp
    rw [Real.exp_add, Real.exp_log (by positivity)] at this
    unfold logWidth at this
    rwa [Real.exp_log (by positivity)] at this
  have hE : 1 ≤ Real.exp (3 * a' * s) := Real.one_le_exp (by positivity)
  have hcE := mul_le_mul_of_nonneg_left h8 hc0
  have : ((c * 8 ^ beta k : ℕ) : ℝ) ≤ k := by
    push_cast at hcE ⊢
    nlinarith
  exact_mod_cast this

theorem z_large (c : ℕ) : ∀ᶠ k : ℕ in atTop, c ≤ 2 ^ Policy.z k := by
  filter_upwards [Policy.z_tendsto.eventually_ge_atTop c] with k hk
  exact hk.trans Nat.lt_two_pow_self.le

theorem cube_le (k : ℕ) : 2 ^ Policy.z k * (2 ^ Policy.z k * 2 ^ Policy.z k) ≤ k + 1 := by
  have h3 : 3 * Policy.z k ≤ Policy.u k := by unfold Policy.z; omega
  have hk : 2 ^ (3 * Policy.z k) ≤ k + 1 :=
    (Nat.pow_le_pow_right (by norm_num) h3).trans (Nat.pow_log_le_self 2 (by omega))
  have he : 2 ^ (3 * Policy.z k) = 2 ^ Policy.z k * (2 ^ Policy.z k * 2 ^ Policy.z k) := by
    rw [← pow_add, ← pow_add]; ring_nf
  omega

theorem u_le (k : ℕ) : Policy.u k ≤ 3 * 2 ^ Policy.z k + 2 := by
  have : Policy.z k < 2 ^ Policy.z k := Nat.lt_two_pow_self
  unfold Policy.z at this ⊢
  omega

theorem k_lt (k : ℕ) : k + 1 < 2 ^ (Policy.u k + 1) := Nat.lt_pow_succ_log_self (by norm_num) _

/-! ## Bounds on the exponents -/

theorem X_ge (k : ℕ) : L k ≤ 8 ^ beta k := by
  have h1 := L_le_beta k
  have h2 : beta k < 2 ^ beta k := Nat.lt_two_pow_self
  have h3 : 2 ^ beta k ≤ 8 ^ beta k := Nat.pow_le_pow_left (by norm_num) _
  omega

theorem smallExp_le (k : ℕ) : smallExp k ≤ 7 * 2 ^ Policy.z k + 10 + 14 * 8 ^ beta k := by
  have h1 := demand_le k
  have h2 := X_ge k
  have h3 := twice_t_le k
  have hm : m k = 2 ^ Policy.z k + 1 := rfl
  have hL : Policy.L k = L k := rfl
  unfold smallExp
  omega

theorem loss_le (k : ℕ) :
    reserve k + labelBits k + 2 * (m k + a k) ≤ 3 * 2 ^ Policy.z k + 4 + 6 * 8 ^ beta k := by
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
theorem budget (D X Z k S u loss low : ℕ) (hX : 28 * (D + 1) * X ≤ k) (hZ : 60 * (D + 1) ≤ Z)
    (hZ2 : 2 ≤ Z) (hcube : Z * (Z * Z) ≤ k + 1) (hS : S ≤ 7 * Z + 10 + 14 * X)
    (hu : u ≤ 3 * Z + 2) (hloss : loss ≤ 3 * Z + 4 + 6 * X) (hlow : k ≤ low + loss) :
    D * (S + u + 2) ≤ low := by
  have h1 : 60 * (D + 1) * Z ≤ Z * Z := Nat.mul_le_mul_right Z hZ
  have h2 : Z * Z ≤ Z * (Z * Z) := Nat.le_mul_of_pos_left (Z * Z) (by omega)
  have h3 : (D + 1) * 2 ≤ (D + 1) * Z := Nat.mul_le_mul_left (D + 1) hZ2
  have h4 : D * (S + u + 2) ≤ D * (10 * Z + 14 + 14 * X) := Nat.mul_le_mul_left D (by omega)
  have e1 : 60 * (D + 1) * Z = 60 * (D * Z) + 60 * Z := by ring
  have e2 : 28 * (D + 1) * X = 28 * (D * X) + 28 * X := by ring
  have e3 : (D + 1) * 2 = 2 * D + 2 := by ring
  have e4 : (D + 1) * Z = D * Z + Z := by ring
  have e5 : D * (10 * Z + 14 + 14 * X) = 10 * (D * Z) + 14 * D + 14 * (D * X) := by ring
  omega

/-- **D4 (domination).** Eventually every fixed power of `small + 2` is below `V`. -/
theorem small_dom (D : ℕ) : ∀ᶠ k in atTop, (small k + 2) ^ D ≤ V k := by
  filter_upwards [beta_small' (28 * (D + 1)), z_large (60 * (D + 1)), z_large 2] with k hX hZ hZ2
  have hDE : D * (smallExp k + Policy.u k + 2) ≤ low k :=
    budget D _ _ k _ _ _ _ hX hZ hZ2 (cube_le k) (smallExp_le k) (u_le k) (loss_le k) (k_le_low k)
  calc (small k + 2) ^ D ≤ (2 ^ (smallExp k + Policy.u k + 2)) ^ D :=
        Nat.pow_le_pow_left (small_two_le k) D
    _ = 2 ^ (D * (smallExp k + Policy.u k + 2)) := by rw [← pow_mul, Nat.mul_comm]
    _ ≤ 2 ^ low k := Nat.pow_le_pow_right (by norm_num) hDE
    _ = V k := by unfold V low; rw [Nat.mul_comm]

/-! ## `plan_le_bank` -/

theorem sum_getD {α : Type*} (l : List α) (z : α) (g : α → ℕ) :
    ∑ i ∈ range l.length, g (l.getD i z) = (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons]
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    rw [ih, add_comm]

theorem list_sum_le {α : Type*} (l : List α) (g h : α → ℕ) (H : ∀ x, g x ≤ h x) :
    (l.map g).sum ≤ (l.map h).sum := by
  induction l with
  | nil => simp
  | cons x l ih => simp only [List.map_cons, List.sum_cons]; exact Nat.add_le_add (H x) ih

theorem mix_ge (m E V Rd ell : ℕ) :
    (2 + 2 * m) * E * V ≤ 1800 * (E + 1) * (Rd + 1) * (V + 1) * (m + 1) * (ell + 1) := by
  have h1 : E * V ≤ (E + 1) * (V + 1) := Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)
  have h2 : (2 + 2 * m) * E * V = (2 + 2 * m) * (E * V) := by ring
  have h3 : (2 + 2 * m) * (E * V) ≤ (1800 * (m + 1)) * ((E + 1) * (V + 1)) :=
    Nat.mul_le_mul (by omega) h1
  have h4 : (1800 * (m + 1)) * ((E + 1) * (V + 1)) * 1 * 1 ≤
      (1800 * (m + 1)) * ((E + 1) * (V + 1)) * (Rd + 1) * (ell + 1) :=
    Nat.mul_le_mul (Nat.mul_le_mul le_rfl (by omega)) (by omega)
  have h5 : (1800 * (m + 1)) * ((E + 1) * (V + 1)) * (Rd + 1) * (ell + 1) =
      1800 * (E + 1) * (Rd + 1) * (V + 1) * (m + 1) * (ell + 1) := by ring
  omega

/-- **Per key**: the `2·2^e` endpoint and `2m·2^e` route charts of one key (`e` its local
label bits; any exponent, so this ports verbatim when `ell` is replaced by a smaller count)
are paid by the key's free rectangle work `FreeRectangleBoundaryRAM.ordinary … + 18`, through
its query mixing term `FreeQueryMixingRAM.Work e 2^e V Rd m`. -/
theorem key_charts_le (H V e Rs Rd m : ℕ) :
    (2 + 2 * m) * 2 ^ e * V ≤
      AdaptiveDFT.FreeRectangleBoundaryRAM.ordinary H V e (2 ^ e) (2 ^ e) Rs Rd m (2 ^ e) + 18 := by
  unfold AdaptiveDFT.FreeRectangleBoundaryRAM.ordinary AdaptiveDFT.FreeQueryMixingRAM.Work
  have := mix_ge m (2 ^ e) V Rd e
  refine le_trans this ?_
  generalize 1800 * (2 ^ e + 1) * (Rd + 1) * (V + 1) * (m + 1) * (e + 1) = X
  exact le_trans (Nat.le_add_left _ _) (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))

/-- Summed over the keys: the free work pays for all endpoint and route charts. -/
theorem freeWork_ge (S : Shape) (B : S.Banks) (m f t src dst : ℕ) :
    ((S.keyList B).map fun σ => (2 + 2 * m) * 2 ^ S.ell σ * 2 ^ (f * (2 * (m + S.auxDim)))).sum ≤
      Shape.freeWork B m f t src dst := by
  unfold Shape.freeWork
  dsimp only
  exact le_trans (list_sum_le _ _ _ fun σ => key_charts_le _ _ _ _ _ _) (Nat.le_add_left _ _)

theorem boundaryWork_ge (S : Shape) (B : S.Banks) (m f t src dst : ℕ) :
    Shape.freeWork B m f t src dst +
      150 * (2 ^ S.labelBits + 1) * ((2 * t).choose dst + 1) * (2 ^ (f * (2 * (m + S.auxDim))) + 1) ≤
      Shape.boundaryWork B m f t src dst := by
  unfold Shape.boundaryWork
  dsimp only
  omega

theorem bankOrd_ge (k : ℕ) :
    Shape.boundaryWork (banks k) (m k) (f k) (t k) 0 1 ≤ TopLevel.bankOrd k := by
  unfold TopLevel.bankOrd
  have ht : 0 < t k := by unfold t; have := m_pos k; omega
  have := Finset.single_le_sum
    (f := fun i => Shape.boundaryWork (banks k) (m k) (f k) (t k) (t k - i) (t k - i - 1) + 22 +
      (Shape.boundaryWork (banks k) (m k) (f k) (t k) i (i + 1) + 22))
    (fun _ _ => Nat.zero_le _) (mem_range.2 ht)
  simp only [zero_add] at this
  omega

theorem ends_routes (k : ℕ) :
    nEnds k + nRoutes k = ((keys k).map fun σ => (2 + 2 * m k) * 2 ^ (Sh k).ell σ).sum := by
  unfold nEnds nRoutes nK
  rw [← Finset.sum_add_distrib]
  rw [← sum_getD (keys k) ⟨∅, fun _ => 0, fun _ => 0, fun _ => 0⟩]
  refine Finset.sum_congr rfl fun e _ => ?_
  unfold ell key
  ring

/-- **D4 (bank).** The plan size is at most one boundary's ordinary work, for every `k`. -/
theorem plan_le_bank : ∃ c : ℕ, ∀ᶠ k in atTop, planSize k ≤ c * TopLevel.bankOrd k := by
  refine ⟨1, Eventually.of_forall fun k => ?_⟩
  rw [one_mul]
  have hb := bankOrd_ge k
  have hw := boundaryWork_ge (shape k) (banks k) (m k) (f k) (t k) 0 1
  have hfw : ((keys k).map fun σ => (2 + 2 * m k) * 2 ^ (Sh k).ell σ * V k).sum ≤
      Shape.freeWork (banks k) (m k) (f k) (t k) 0 1 := freeWork_ge (shape k) (banks k) (m k) (f k) (t k) 0 1
  have her := ends_routes k
  have hsum : ((keys k).map fun σ => (2 + 2 * m k) * 2 ^ (Sh k).ell σ).sum * V k =
      ((keys k).map fun σ => (2 + 2 * m k) * 2 ^ (Sh k).ell σ * V k).sum :=
    (List.sum_map_mul_right ..).symm
  have hRd : (2 * t k).choose 1 = 2 * t k := Nat.choose_one_right _
  have htm : m k ≤ 2 * t k := by unfold t; omega
  -- the label charts, the two volume tapes and the `+1`
  have hlab : (3 + 2 * m k * W k) * V k ≤
      150 * (2 ^ labelBits k + 1) * ((2 * t k).choose 1 + 1) * (V k + 1) := by
    rw [hRd]
    have h1 : 3 + 2 * m k * W k ≤ 150 * (W k + 1) * (2 * t k + 1) := by
      have : m k * W k ≤ (2 * t k + 1) * (W k + 1) :=
        Nat.mul_le_mul (by omega) (Nat.le_succ _)
      have e : 150 * (W k + 1) * (2 * t k + 1) = 150 * ((2 * t k + 1) * (W k + 1)) := by ring
      have : 1 ≤ (2 * t k + 1) * (W k + 1) := Nat.mul_pos (by omega) (by omega)
      have e2 : 2 * m k * W k = 2 * (m k * W k) := by ring
      omega
    exact Nat.mul_le_mul h1 (Nat.le_succ _)
  have hps : planSize k = (3 + nLabel k) * V k + (nEnds k + nRoutes k) * V k := by
    unfold planSize chartCount; ring
  have hVe : 2 ^ (f k * (2 * (m k + (shape k).auxDim))) = V k := rfl
  have hWe : 2 ^ (shape k).labelBits = W k := rfl
  rw [hVe, hWe] at hw
  unfold nLabel at hps
  rw [hps, her, hsum]
  change _ ≤ 150 * (W k + 1) * ((2 * t k).choose 1 + 1) * (V k + 1) at hlab
  omega

end
end Multiscale.PlanCounting


