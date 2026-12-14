-- Prove2me | Definitions.hex_08.hex_9e.Def_DSubmissionCubeCountingWork
-- name    : DSubmissionCubeCountingWork
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T15:58:10.378488+00:00
-- url     : https://prove2.me/theorems/089e10f1-8e08-5308-b9c0-a26861d70d5e
-- title:
--   D module Submission.Cube.CountingWork
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_20.hex_c1.Def_DSubmissionCubeCountingStageWork
import Definitions.hex_33.hex_34.Def_DSubmissionCubeCountingLabels
import Definitions.hex_02.hex_94.Def_DSubmissionCubeCountingWeight
import Definitions.hex_73.hex_19.Def_DSubmissionCubeTopLevel
import Definitions.hex_a6.hex_9b.Def_DSubmissionMultiscaleInputsWorkCount
import Definitions.hex_ab.hex_96.Def_DSubmissionAdaptiveNativeRectangleBankAccumulationRAM
import Definitions.hex_c7.hex_68.Def_DSubmissionCubeWidthPlan
import Definitions.hex_09.hex_cf.Def_DSubmissionMultiscaleTreeKernel
import Definitions.hex_71.hex_99.Def_DSubmissionMultiscaleBoundaryExec
import Definitions.hex_cc.hex_71.Def_DSubmissionMultiscaleKeyFacts3

set_option autoImplicit false
set_option maxHeartbeats 4000000

/-! # The bank-work field of `Cube.TopLevel.Inputs`

Target (`Inputs.bank_work_le`): eventually `groups · bankOrd ≤ ordinaryForm K c k`, with
`ordinaryForm K c k = K · 2^k · m · 2^(16 L) · poly^(c(d+1))`.

* `dom k`: at the cube plan, `N k = W · P^(7d+2) · 64^L` dominates every plan count and
  `E k = P^3` the key weights (`CountingLabels`, `Multiscale.InputsWorkCount`), so the four
  stage works sum to at most `10^6 · E · N · (V+1)` (`stages_le`).
* `bank_work_le_gen`: for any bank bill of the event-loop shape
  `bankOrd ≤ C0 (W+1)(2^m+1)(V+1) + nOut (prep + C0(2^m+1)) + nEv (mix + add + C0(2^m+1))
   + nIn (fin + C0(2^m+1))`
  and counts with `nOut + nIn ≤ 60 m 2^m`, `nEv ≤ 2 m 2^m`, the field holds with
  `c = 10` and `K = 132·C0 + 124·10^6`. The run multiplicity costs only the one `m` of the
  form (`2^m ≤ V` absorbs the `2^m` tape rebuilds, `E · 64^L · P^(7d+2) ≤ 2^(16L) P^(10(d+1))`
  the label counts). -/

namespace Cube.Counting
open Finset Filter Multiscale Multiscale.Shape
open AdaptiveDFT.RectangleBankAccumulationRAM (incidenceCount)
open Cube.WidthPlan (shape banks)
noncomputable section

/-- The stage works at width `k`. -/
def prepW (k : ℕ) : ℕ := EdgeRAM.prepWork (banks k) (WidthPlan.m k) (WidthPlan.f k) (WidthPlan.t k)
def mixW (k : ℕ) : ℕ := EdgeRAM.mixWork (banks k) (WidthPlan.m k) (WidthPlan.f k) (WidthPlan.t k)
def addW (k : ℕ) : ℕ := EdgeRAM.addWork (banks k) (WidthPlan.m k) (WidthPlan.f k) (WidthPlan.t k)
def finW (k : ℕ) : ℕ := EdgeRAM.finWork (banks k) (WidthPlan.m k) (WidthPlan.f k) (WidthPlan.t k)

/-- The dominating count and the key-weight factor. -/
def Nk (k : ℕ) : ℕ := WidthPlan.W k * CountingLabels.Pn k ^ (7 * Policy.d k + 2) * 64 ^ Policy.L k
def Ek (k : ℕ) : ℕ := CountingLabels.Pn k ^ 3

theorem Pn_pos (k : ℕ) : 1 ≤ CountingLabels.Pn k := by have := CountingLabels.Pn_ge k; omega

theorem W_mul_le (k : ℕ) (X : ℕ) (hX : X ≤ CountingLabels.Pn k ^ (7 * Policy.d k + 2) * 64 ^ Policy.L k) :
    WidthPlan.W k * X ≤ Nk k := by
  unfold Nk; rw [mul_assoc]; exact Nat.mul_le_mul_left _ hX

theorem pow_L_le (k a : ℕ) (ha : a ≤ 64) : a ^ Policy.L k ≤ 64 ^ Policy.L k := Nat.pow_le_pow_left ha _

theorem lvl_le_N (k j : ℕ) (hj : j ≤ Policy.d k) (src : Bool) :
    ((shape k).level (banks k) (if src then Shape.srcOK (shape k) (banks k) else
      Shape.dstOK (shape k) (banks k)) j).length ≤ Nk k := by
  refine (CountingLabels.level_le k j hj src).trans ?_
  rw [mul_assoc]
  apply W_mul_le
  have h1 : CountingLabels.Pn k ^ (7 * Policy.d k) ≤ CountingLabels.Pn k ^ (7 * Policy.d k + 2) :=
    Nat.pow_le_pow_right (Pn_pos k) (by omega)
  exact Nat.mul_le_mul h1 (pow_L_le k 17 (by norm_num))

theorem FV_le_N (k : ℕ) : CountingLabels.FV k ≤ Nk k := by
  refine (CountingLabels.FV_le_nat k).trans ?_
  rw [mul_assoc]
  apply W_mul_le
  have h1 : CountingLabels.Pn k ^ (2 * Policy.d k) ≤ CountingLabels.Pn k ^ (7 * Policy.d k + 2) :=
    Nat.pow_le_pow_right (Pn_pos k) (by omega)
  exact Nat.mul_le_mul h1 (pow_L_le k 3 (by norm_num))

theorem two_L_le_N (k : ℕ) : 2 ^ (shape k).labelBits * 2 ^ (shape k).L ≤ Nk k := by
  apply W_mul_le
  have h1 : 1 ≤ CountingLabels.Pn k ^ (7 * Policy.d k + 2) := Nat.one_le_pow _ _ (Pn_pos k)
  have h2 : 2 ^ Policy.L k ≤ 64 ^ Policy.L k := pow_L_le k 2 (by norm_num)
  calc 2 ^ (shape k).L = 1 * 2 ^ Policy.L k := by rw [one_mul]; rfl
    _ ≤ _ := Nat.mul_le_mul h1 h2

theorem NK_le_FV (k : ℕ) : ((shape k).keyList (banks k)).length ≤ CountingLabels.FV k := by
  unfold CountingLabels.FV Multiscale.InputsWeight.freeVol
  induction ((shape k).keyList (banks k)) with
  | nil => simp
  | cons σ l ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    have : 1 ≤ 2 ^ (shape k).ell σ := Nat.one_le_two_pow
    omega

theorem free_le_NE (k : ℕ) :
    (((shape k).keyList (banks k)).map fun σ => 2 ^ (shape k).ell σ * ((shape k).ell σ + 1)).sum ≤
      Nk k * Ek k := by
  have hlb : (shape k).labelBits + 1 ≤ CountingLabels.Pn k ^ 2 := by
    have h := WidthPlan.labelBits_le k
    have : WidthPlan.labelBits k = (shape k).labelBits := rfl
    rw [CountingLabels.Pn_eq]
    nlinarith
  have h1 : (((shape k).keyList (banks k)).map fun σ => 2 ^ (shape k).ell σ * ((shape k).ell σ + 1)).sum ≤
      CountingLabels.FV k * CountingLabels.Pn k ^ 2 := by
    unfold CountingLabels.FV Multiscale.InputsWeight.freeVol
    rw [← List.sum_map_mul_right]
    exact List.sum_le_sum fun σ _ => Nat.mul_le_mul_left _
      (le_trans (by have := InputsWidth.ell_le _ σ; omega) hlb)
  refine h1.trans ?_
  unfold Ek
  calc CountingLabels.FV k * CountingLabels.Pn k ^ 2 ≤ Nk k * CountingLabels.Pn k ^ 3 :=
        Nat.mul_le_mul (FV_le_N k) (Nat.pow_le_pow_right (Pn_pos k) (by norm_num))
    _ = _ := rfl

/-- **The dominance hypotheses at the cube plan.** -/
theorem dom (k : ℕ) : CountingWork.Dom (banks k) (Nk k) (Ek k) where
  W_le := by
    have := two_L_le_N k
    exact le_trans (Nat.le_mul_of_pos_right _ Nat.one_le_two_pow) this
  lvlS := fun j hj => by simpa using lvl_le_N k j hj true
  lvlD := fun j hj => by simpa using lvl_le_N k j hj false
  fold := fun j hj => (InputsWork.egressFold_inc_le (banks k) j).trans (by
    simpa using lvl_le_N k (j + 1) (by change j < Policy.d k at hj; omega) false)
  dirF := by
    refine (InputsWork.freeDirectory_inc_le (banks k)).trans ?_
    have h := CountingLabels.level_le k (Policy.d k) le_rfl false
    simp only [Bool.false_eq_true, ite_false] at h
    calc ((shape k).level (banks k) (Shape.dstOK (shape k) (banks k)) (shape k).d).length * 2 ^ (shape k).L
        ≤ (WidthPlan.W k * CountingLabels.Pn k ^ (7 * Policy.d k) * 17 ^ Policy.L k) * 2 ^ Policy.L k :=
          Nat.mul_le_mul_right _ h
      _ = WidthPlan.W k * (CountingLabels.Pn k ^ (7 * Policy.d k) * 34 ^ Policy.L k) := by
          rw [show (34 : ℕ) = 17 * 2 by norm_num, mul_pow]; ring
      _ ≤ Nk k := W_mul_le k _ (Nat.mul_le_mul (Nat.pow_le_pow_right (Pn_pos k) (by omega))
          (pow_L_le k 34 (by norm_num)))
  dirC := (InputsWork.chargedDirectory_inc_le (shape k)).trans (two_L_le_N k)
  NG := (InputsWork.chargedGroups_le (shape k)).trans (two_L_le_N k)
  mem := (InputsWork.members_sum_le (shape k)).trans (two_L_le_N k)
  NK := (NK_le_FV k).trans (FV_le_N k)
  free := free_le_NE k
  dE := by
    have h1 := CountingLabels.shape_d_le k
    have h2 := CountingLabels.Pn_ge k
    have : (shape k).L = Policy.L k := rfl
    unfold Ek
    rw [CountingLabels.Pn_eq] at h2 ⊢
    have : (shape k).d + 1 ≤ Policy.L k + 2 * Policy.beta k + 4 := by omega
    exact this.trans (Nat.le_self_pow (by norm_num) _)

theorem stages_le (k : ℕ) (hf : 0 < WidthPlan.f k) :
    prepW k + mixW k + addW k + finW k ≤ 1000000 * (Ek k * Nk k * (Vk k + 1)) :=
  CountingWork.stageWork_le (dom k) hf

theorem two_pow_m_le_V (k : ℕ) (hf : 0 < WidthPlan.f k) : 2 ^ WidthPlan.m k ≤ Vk k := by
  unfold Vk
  apply Nat.pow_le_pow_right (by norm_num)
  nlinarith

theorem fill' (k : ℕ) (hf : 0 < WidthPlan.f k) :
    2 ^ k = WidthPlan.groups k * (WidthPlan.W k * 2 ^ WidthPlan.m k * Vk k) := by
  have h := WidthPlan.fill k hf
  unfold AdaptiveDFT.FlatMiddleSchedulerRAM.capacity at h
  rw [h, Vk_eq]; rfl

/-- **`Inputs.bank_work_le`, parametric in the bank bill and the counts.** -/
theorem bank_work_le_gen (bankOrd nO nE nI : ℕ → ℕ) (C0 : ℕ)
    (hR : ∀ᶠ k : ℕ in atTop, nO k + nI k ≤ 60 * WidthPlan.m k * 2 ^ WidthPlan.m k)
    (hE : ∀ᶠ k : ℕ in atTop, nE k ≤ 2 * WidthPlan.m k * 2 ^ WidthPlan.m k)
    (hb : ∀ᶠ k : ℕ in atTop, bankOrd k ≤
      C0 * ((WidthPlan.W k + 1) * (2 ^ WidthPlan.m k + 1) * (Vk k + 1)) +
        nO k * (prepW k + C0 * (2 ^ WidthPlan.m k + 1)) +
        nE k * (mixW k + addW k + C0 * (2 ^ WidthPlan.m k + 1)) +
        nI k * (finW k + C0 * (2 ^ WidthPlan.m k + 1))) :
    ∀ᶠ k : ℕ in atTop, ((WidthPlan.groups k * bankOrd k : ℕ) : ℝ) ≤
      TopLevel.ordinaryForm (132 * C0 + 124000000) 10 k := by
  filter_upwards [hR, hE, hb, WidthPlan.eventually_f_pos] with k hR hE hb hf
  set M := WidthPlan.m k
  set n := 2 ^ M with hn
  set V := Vk k
  set W := WidthPlan.W k
  set G := WidthPlan.groups k
  set X := CountingLabels.Pn k ^ (7 * Policy.d k + 2) * 64 ^ Policy.L k with hX
  have hNX : Nk k = W * X := by unfold Nk; rw [hX]; ring
  set S4 := prepW k + mixW k + addW k + finW k
  have hS4 := stages_le k hf
  have hM1 : 1 ≤ M := WidthPlan.m_pos k
  have hn1 : 1 ≤ n := Nat.one_le_two_pow
  have hV1 : 1 ≤ V := Nat.one_le_two_pow
  have hW1 : 1 ≤ W := WidthPlan.W_pos k
  have hnV : n ≤ V := two_pow_m_le_V k hf
  have hfill : 2 ^ k = G * (W * n * V) := fill' k hf
  have hE1 : 1 ≤ Ek k := Nat.one_le_pow _ _ (Pn_pos k)
  -- the bill in terms of S4
  have hS4' : S4 ≤ 2000000 * (Ek k * (W * X) * V) := by
    rw [← hNX]
    calc S4 ≤ 1000000 * (Ek k * Nk k * (V + 1)) := hS4
      _ ≤ 1000000 * (Ek k * Nk k * (2 * V)) := by gcongr; omega
      _ = _ := by ring
  set T := nO k + nE k + nI k
  have hT : T ≤ 62 * M * n := by
    have : 60 * M * n + 2 * M * n = 62 * M * n := by ring
    omega
  have hb2 : bankOrd k ≤ C0 * ((W + 1) * (n + 1) * (V + 1)) + T * (S4 + C0 * (n + 1)) := by
    have a1 : nO k * (prepW k + C0 * (n + 1)) ≤ nO k * (S4 + C0 * (n + 1)) :=
      Nat.mul_le_mul_left _ (by omega)
    have a2 : nE k * (mixW k + addW k + C0 * (n + 1)) ≤ nE k * (S4 + C0 * (n + 1)) :=
      Nat.mul_le_mul_left _ (by omega)
    have a3 : nI k * (finW k + C0 * (n + 1)) ≤ nI k * (S4 + C0 * (n + 1)) :=
      Nat.mul_le_mul_left _ (by omega)
    have : T * (S4 + C0 * (n + 1)) = nO k * (S4 + C0 * (n + 1)) + nE k * (S4 + C0 * (n + 1)) +
        nI k * (S4 + C0 * (n + 1)) := by simp only [T]; ring
    omega
  -- three pieces, times G
  have p1 : G * (C0 * ((W + 1) * (n + 1) * (V + 1))) ≤ 8 * C0 * 2 ^ k := by
    rw [hfill]
    have : (W + 1) * (n + 1) * (V + 1) ≤ 8 * (W * n * V) := by
      have := Nat.mul_le_mul (Nat.mul_le_mul (show W + 1 ≤ 2 * W by omega) (show n + 1 ≤ 2 * n by omega))
        (show V + 1 ≤ 2 * V by omega)
      linarith
    calc G * (C0 * ((W + 1) * (n + 1) * (V + 1))) ≤ G * (C0 * (8 * (W * n * V))) := by gcongr
      _ = _ := by ring
  have hEX : Ek k * X = CountingLabels.Pn k ^ (7 * Policy.d k + 5) * 64 ^ Policy.L k := by
    unfold Ek; rw [hX, ← mul_assoc, ← pow_add]; congr 2; ring
  have p2 : G * (T * S4) ≤ 124000000 * M * (Ek k * X) * 2 ^ k := by
    rw [hfill]
    calc G * (T * S4) ≤ G * ((62 * M * n) * (2000000 * (Ek k * (W * X) * V))) := by gcongr
      _ = _ := by ring
  have p3 : G * (T * (C0 * (n + 1))) ≤ 124 * C0 * M * 2 ^ k := by
    rw [hfill]
    have hnn : n * (n + 1) ≤ 2 * (n * (W * V)) := by
      have : n + 1 ≤ 2 * (W * V) := by
        have : V ≤ W * V := Nat.le_mul_of_pos_left _ hW1
        omega
      calc n * (n + 1) ≤ n * (2 * (W * V)) := Nat.mul_le_mul_left _ this
        _ = _ := by ring
    calc G * (T * (C0 * (n + 1))) ≤ G * ((62 * M * n) * (C0 * (n + 1))) := by gcongr
      _ = 62 * C0 * M * (G * (n * (n + 1))) := by ring
      _ ≤ 62 * C0 * M * (G * (2 * (n * (W * V)))) := by gcongr
      _ = _ := by ring
  have hG : G * bankOrd k ≤ 8 * C0 * 2 ^ k + 124000000 * M * (Ek k * X) * 2 ^ k + 124 * C0 * M * 2 ^ k := by
    have := Nat.mul_le_mul_left G hb2
    have e : G * (C0 * ((W + 1) * (n + 1) * (V + 1)) + T * (S4 + C0 * (n + 1))) =
        G * (C0 * ((W + 1) * (n + 1) * (V + 1))) + G * (T * S4) + G * (T * (C0 * (n + 1))) := by ring
    omega
  -- the form
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = 2 ^ (Policy.D0 * Policy.L k) * CountingLabels.Pn k ^ (10 * (Policy.d k + 1)) :=
    ⟨_, rfl⟩
  have hQ1 : 1 ≤ Q := by
    rw [hQ]; exact Nat.mul_le_mul (Nat.one_le_two_pow) (Nat.one_le_pow _ _ (Pn_pos k))
  have hEXQ : Ek k * X ≤ Q := by
    rw [hEX, hQ, mul_comm]
    apply Nat.mul_le_mul
    · rw [show (64 : ℕ) = 2 ^ 6 by norm_num, ← pow_mul]
      exact Nat.pow_le_pow_right (by norm_num) (by unfold Policy.D0; omega)
    · exact Nat.pow_le_pow_right (Pn_pos k) (by omega)
  have hnat : G * bankOrd k ≤ (132 * C0 + 124000000) * 2 ^ k * M * Q := by
    have h2k : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have q1 : 8 * C0 * 2 ^ k ≤ 8 * C0 * 2 ^ k * M * Q := by
      calc 8 * C0 * 2 ^ k = 8 * C0 * 2 ^ k * 1 * 1 := by ring
        _ ≤ _ := by gcongr
    have q2 : 124000000 * M * (Ek k * X) * 2 ^ k ≤ 124000000 * 2 ^ k * M * Q := by
      calc 124000000 * M * (Ek k * X) * 2 ^ k = 124000000 * 2 ^ k * M * (Ek k * X) := by ring
        _ ≤ _ := by gcongr
    have q3 : 124 * C0 * M * 2 ^ k ≤ 124 * C0 * 2 ^ k * M * Q := by
      calc 124 * C0 * M * 2 ^ k = 124 * C0 * 2 ^ k * M * 1 := by ring
        _ ≤ _ := by gcongr
    have e : (132 * C0 + 124000000) * 2 ^ k * M * Q =
        8 * C0 * 2 ^ k * M * Q + 124000000 * 2 ^ k * M * Q + 124 * C0 * 2 ^ k * M * Q := by ring
    omega
  unfold TopLevel.ordinaryForm
  have : (((132 * C0 + 124000000) * 2 ^ k * M * Q : ℕ) : ℝ) =
      ((132 * C0 + 124000000 : ℕ) : ℝ) * ((2 ^ k : ℕ) : ℝ) * (WidthPlan.m k : ℝ) *
        (2 : ℝ) ^ (Policy.D0 * Policy.L k) * ((Policy.poly k : ℕ) : ℝ) ^ (10 * (Policy.d k + 1)) := by
    rw [hQ]; push_cast; ring
  rw [← this]
  exact_mod_cast hnat

end
end Cube.Counting


