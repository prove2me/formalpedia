-- Prove2me | Definitions.hex_20.hex_c1.Def_DSubmissionCubeCountingStageWork
-- name    : DSubmissionCubeCountingStageWork
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T14:59:18.121321+00:00
-- url     : https://prove2.me/theorems/20c1f08c-ad4b-5453-aa70-d7ac6193028b
-- title:
--   D module Submission.Cube.CountingStageWork
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_af.hex_b1.Def_DSubmissionCubeEdgeRAMContracts
import Definitions.hex_19.hex_39.Def_DSubmissionAdaptiveNativeGradeBoundaryLinkRAM
import Definitions.hex_ec.hex_20.Def_DSubmissionAdaptiveNativeWidthRectanglePlansRAM2
import Definitions.hex_ab.hex_96.Def_DSubmissionAdaptiveNativeRectangleBankAccumulationRAM
import Definitions.hex_b8.hex_e0.Def_DSubmissionMultiscaleSignature3
import Definitions.hex_64.hex_9f.Def_DSubmissionMultiscaleTreeValue
import Definitions.hex_95.hex_19.Def_DSubmissionMultiscaleBoundaryExecFree
import Definitions.hex_7b.hex_92.Def_DSubmissionMultiscaleEndpointHalves2

set_option autoImplicit false
set_option maxHeartbeats 4000000

/-! # The ordinary work of the four cube stages, in closed form

With `V = 2^(2Hf)` (`H = m + a`, `f > 0`): if `N` dominates the label count, the tree level
sizes, the free/charged directory and egress-fold incidences, the charged group and member
counts and the key count, and `Σ_σ 2^ell (ell+1) ≤ N·E` with `d + 1 ≤ E`, then

    prepWork + mixWork + addWork + finWork ≤ 10^6 · E · N · (V + 1)      (`stageWork_le`).

There is no `m` factor: every stage uses the one-row plan (`R = C(2t,0) = 1`) and the
one-query tapes. The small bounds (`rowWork_le`, `twoH_le`, `chirpWork_le`, `treeWork_le`)
follow the untracked `Multiscale/InputsWorkBdry.lean` (credit to its author). -/

namespace Cube.CountingWork
open Finset
open AdaptiveDFT
open AdaptiveDFT.RectangleBankAccumulationRAM (incidenceCount)
open Multiscale Multiscale.Shape

theorem rowWork_le (V H : ℕ) (hH : 2 * H + 1 ≤ V) :
    FreeRectangleEndpointsRAM.rowWork V H ≤ 2080 * (V + 1) := by
  unfold FreeRectangleEndpointsRAM.rowWork; omega

/-- `Σ (a x · C + D) ≤ (Σ a)·C + len·D`. -/
theorem sum_map_le_lin {α : Type*} (l : List α) (F a : α → ℕ) (C D : ℕ)
    (h : ∀ x ∈ l, F x ≤ a x * C + D) : (l.map F).sum ≤ (l.map a).sum * C + l.length * D := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have h1 := h x (by simp)
    have h2 := ih (fun y hy => h y (by simp [hy]))
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    nlinarith

section Stages
variable {S : Shape} (B : S.Banks) (m f t : ℕ)

theorem twoH_le (hf : 0 < f) : 2 * (m + S.auxDim) + 1 ≤ 2 ^ (f * (2 * (m + S.auxDim))) := by
  have h1 : 2 * (m + S.auxDim) < 2 ^ (2 * (m + S.auxDim)) := Nat.lt_two_pow_self
  have h2 : 2 ^ (2 * (m + S.auxDim)) ≤ 2 ^ (f * (2 * (m + S.auxDim))) :=
    Nat.pow_le_pow_right (by norm_num) (Nat.le_mul_of_pos_left _ hf)
  omega

theorem chirpWork_le (hf : 0 < f) (N : ℕ) (hW : 2 ^ S.labelBits ≤ N) :
    chirpWork (S := S) m f 1 ≤ 2160 * (N * (2 ^ (f * (2 * (m + S.auxDim))) + 1)) := by
  unfold chirpWork
  have hr := rowWork_le _ _ (twoH_le (S := S) m f hf)
  generalize 2 ^ (f * (2 * (m + S.auxDim))) = V at hr ⊢
  generalize FreeRectangleEndpointsRAM.rowWork V (m + S.auxDim) = rw at hr
  have hW1 : 1 ≤ 2 ^ S.labelBits := Nat.one_le_two_pow
  generalize 2 ^ S.labelBits = W at hW hW1 ⊢
  have g : 1 * rw + 68 + 12 ≤ 2160 * (V + 1) := by omega
  calc W * (1 * rw + 68) + 12 ≤ W * (1 * rw + 68 + 12) := by nlinarith
    _ ≤ N * (2160 * (V + 1)) := Nat.mul_le_mul hW g
    _ = _ := by ring

theorem treeWork_le (N' N : ℕ) (hf : 0 < f) (hN : N' ≤ N) (hN1 : 1 ≤ N) :
    treeWork (S := S) m f N' 1 ≤ 16000 * (N * (2 ^ (f * (2 * (m + S.auxDim))) + 1)) := by
  unfold treeWork TreeBundleRAM.cellWork
  have h2 := twoH_le (S := S) m f hf
  generalize 2 ^ (f * (2 * (m + S.auxDim))) = V at h2 ⊢
  have a1 : V + 2 * (m + S.auxDim) + 1 ≤ 2 * (V + 1) := by omega
  have a2 : N' + 1 ≤ 2 * N := by omega
  calc 2000 * (N' + 1) * (1 + 1) * (V + 2 * (m + S.auxDim) + 1)
      = 4000 * ((N' + 1) * (V + 2 * (m + S.auxDim) + 1)) := by ring
    _ ≤ 4000 * ((2 * N) * (2 * (V + 1))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul a2 a1)
    _ = _ := by ring

/-- The hypotheses: `N` dominates every plan count, `Σ 2^ell (ell+1) ≤ N E`, `d + 1 ≤ E`. -/
structure Dom (N E : ℕ) : Prop where
  W_le : 2 ^ S.labelBits ≤ N
  lvlS : ∀ j ≤ S.d, (S.level B (srcOK S B) j).length ≤ N
  lvlD : ∀ j ≤ S.d, (S.level B (dstOK S B) j).length ≤ N
  fold : ∀ j < S.d, incidenceCount (S.egressFold B j) ≤ N
  dirF : incidenceCount (S.freeDirectory B) ≤ N
  dirC : incidenceCount (S.chargedDirectory) ≤ N
  NG : (S.chargedGroups).length ≤ N
  mem : ((S.chargedGroups).map fun g => (S.members g).length).sum ≤ N
  NK : (S.keyList B).length ≤ N
  free : ((S.keyList B).map fun σ => 2 ^ S.ell σ * (S.ell σ + 1)).sum ≤ N * E
  dE : S.d + 1 ≤ E

variable {B m f t}

section
variable {N E : ℕ} (hD : Dom B N E) (hf : 0 < f)
include hD hf

theorem Dom.N_pos : 1 ≤ N := le_trans Nat.one_le_two_pow hD.W_le
theorem Dom.E_pos : 1 ≤ E := by have := hD.dE; omega

/-- The key-indexed works: each is `≤ 2^ell (ell+1) · c (V+1) + c'`. -/
theorem keys_le :
    ((S.keyList B).map fun σ => EdgeRAM.srcEndWork m f t σ).sum +
      ((S.keyList B).map fun σ => EdgeRAM.mixKeyWork m f t σ).sum +
      ((S.keyList B).map fun σ => EdgeRAM.addKeyWork m f t σ).sum +
      ((S.keyList B).map fun σ => EdgeRAM.dstEndWork m f t σ).sum ≤
      20000 * (E * N * (2 ^ (f * (2 * (m + S.auxDim))) + 1)) := by
  have hr := rowWork_le _ _ (twoH_le (S := S) m f hf)
  set V := 2 ^ (f * (2 * (m + S.auxDim))) with hV
  have hV0 : 0 < V := Nat.two_pow_pos _
  set a : S.Key → ℕ := fun σ => 2 ^ S.ell σ * (S.ell σ + 1)
  have hx : ∀ σ : S.Key, 2 ^ S.ell σ ≤ a σ := fun σ => Nat.le_mul_of_pos_right _ (by omega)
  have hx1 : ∀ σ : S.Key, 2 ^ S.ell σ + 1 ≤ 2 * a σ := fun σ => by
    have := hx σ; have : 1 ≤ 2 ^ S.ell σ := Nat.one_le_two_pow; omega
  have hrow : FreeRectangleEndpointsRAM.rowWork (EdgeRAM.Vol S m f) (m + S.auxDim) ≤ 2080 * (V + 1) := hr
  have e1 := sum_map_le_lin (S.keyList B) (fun σ => EdgeRAM.srcEndWork m f t σ) a (2148 * (V + 1)) 100
    (fun σ _ => by
      unfold EdgeRAM.srcEndWork
      rw [Nat.choose_zero_right, one_mul]
      have : 2 ^ S.ell σ * (FreeRectangleEndpointsRAM.rowWork (EdgeRAM.Vol S m f) (m + S.auxDim) + 68) ≤
          a σ * (2148 * (V + 1)) := Nat.mul_le_mul (hx σ) (by omega)
      omega)
  have e2 := sum_map_le_lin (S.keyList B) (fun σ => EdgeRAM.mixKeyWork m f t σ) a (14400 * (V + 1)) 100
    (fun σ _ => by
      unfold EdgeRAM.mixKeyWork FreeQueryMixingRAM.Work
      rw [Nat.choose_zero_right]
      have h := hx1 σ
      have : 1800 * (2 ^ S.ell σ + 1) * (1 + 1) * (EdgeRAM.Vol S m f + 1) * (1 + 1) * (S.ell σ + 1) =
          7200 * ((2 ^ S.ell σ + 1) * (S.ell σ + 1)) * (V + 1) := by rw [hV]; ring
      rw [this]
      have : (2 ^ S.ell σ + 1) * (S.ell σ + 1) ≤ 2 * a σ := by
        simp only [a]; nlinarith [Nat.one_le_two_pow (n := S.ell σ)]
      nlinarith)
  have e3 := sum_map_le_lin (S.keyList B) (fun σ => EdgeRAM.addKeyWork m f t σ) a (600 * (V + 1)) 100
    (fun σ _ => by
      unfold EdgeRAM.addKeyWork
      rw [Nat.choose_zero_right]
      have h := hx1 σ
      have : 150 * (2 ^ S.ell σ + 1) * (1 + 1) * (EdgeRAM.Vol S m f + 1) =
          300 * (2 ^ S.ell σ + 1) * (V + 1) := by rw [hV]; ring
      rw [this]
      nlinarith)
  have e4 := sum_map_le_lin (S.keyList B) (fun σ => EdgeRAM.dstEndWork m f t σ) a (2148 * (V + 1)) 150
    (fun σ _ => by
      unfold EdgeRAM.dstEndWork
      rw [Nat.choose_zero_right, one_mul]
      have : 2 ^ S.ell σ * (FreeRectangleEndpointsRAM.rowWork (EdgeRAM.Vol S m f) (m + S.auxDim) + 68) ≤
          a σ * (2148 * (V + 1)) := Nat.mul_le_mul (hx σ) (by omega)
      omega)
  have hfree : ((S.keyList B).map a).sum ≤ N * E := hD.free
  have hNK := hD.NK
  have hE := hD.E_pos hf
  have h1 : ((S.keyList B).map a).sum * (V + 1) ≤ E * N * (V + 1) := by
    calc ((S.keyList B).map a).sum * (V + 1) ≤ (N * E) * (V + 1) := Nat.mul_le_mul_right _ hfree
      _ = E * N * (V + 1) := by ring
  have h2 : (S.keyList B).length ≤ E * N * (V + 1) :=
    hNK.trans (le_trans (Nat.le_mul_of_pos_left _ hE) (Nat.le_mul_of_pos_right _ (by omega)))
  have q1 : ((S.keyList B).map a).sum * (2148 * (V + 1)) = 2148 * (((S.keyList B).map a).sum * (V + 1)) := by ring
  have q2 : ((S.keyList B).map a).sum * (14400 * (V + 1)) = 14400 * (((S.keyList B).map a).sum * (V + 1)) := by ring
  have q3 : ((S.keyList B).map a).sum * (600 * (V + 1)) = 600 * (((S.keyList B).map a).sum * (V + 1)) := by ring
  rw [q1] at e1 e4; rw [q2] at e2; rw [q3] at e3
  generalize ((S.keyList B).map a).sum * (V + 1) = Z at h1 e1 e2 e3 e4
  generalize E * N * (V + 1) = X at h1 h2 ⊢
  omega

/-- The charged groups of one edge. -/
theorem groups_le :
    ((S.chargedGroups).map fun g => EdgeRAM.chargedGroupWork1 (S := S) m f t (S.members g).length).sum ≤
      13000 * (N * (2 ^ (f * (2 * (m + S.auxDim))) + 1)) := by
  set V := 2 ^ (f * (2 * (m + S.auxDim))) with hV
  have hV0 : 0 < V := Nat.two_pow_pos _
  have e := sum_map_le_lin (S.chargedGroups)
    (fun g => EdgeRAM.chargedGroupWork1 (S := S) m f t (S.members g).length)
    (fun g => (S.members g).length + 1) (6500 * (V + 1)) 0 (fun g _ => by
      unfold EdgeRAM.chargedGroupWork1
      rw [Nat.choose_zero_right]
      have : 1 ≤ V + 1 := by omega
      have hv : EdgeRAM.Vol S m f = V := rfl
      rw [hv]
      nlinarith)
  have hs : ((S.chargedGroups).map fun g => (S.members g).length + 1).sum ≤ 2 * N := by
    rw [List.sum_map_add, List.map_const', List.sum_replicate, smul_eq_mul, mul_one]
    have := hD.mem; have := hD.NG; omega
  calc _ ≤ ((S.chargedGroups).map fun g => (S.members g).length + 1).sum * (6500 * (V + 1)) +
        (S.chargedGroups).length * 0 := e
    _ ≤ (2 * N) * (6500 * (V + 1)) + 0 := by rw [mul_zero]; exact Nat.add_le_add_right (Nat.mul_le_mul_right _ hs) _
    _ = _ := by ring

/-- **The four stages.** -/
theorem stageWork_le :
    EdgeRAM.prepWork B m f t + EdgeRAM.mixWork B m f t + EdgeRAM.addWork B m f t + EdgeRAM.finWork B m f t ≤
      1000000 * (E * N * (2 ^ (f * (2 * (m + S.auxDim))) + 1)) := by
  have hN1 := hD.N_pos hf
  have hE := hD.E_pos hf
  have hK := keys_le (m := m) (t := t) hD hf
  have hG := groups_le (m := m) (t := t) hD hf
  have hC := chirpWork_le (S := S) m f hf N hD.W_le
  set V := 2 ^ (f * (2 * (m + S.auxDim))) with hV
  have hV0 : 0 < V := Nat.two_pow_pos _
  set Y := N * (V + 1) with hY
  have hdY : S.d * Y ≤ E * N * (V + 1) := by
    calc S.d * Y ≤ E * Y := Nat.mul_le_mul_right _ (by have := hD.dE; omega)
      _ = E * N * (V + 1) := by rw [hY]; ring
  have hYX : Y ≤ E * N * (V + 1) := by
    calc Y ≤ E * Y := Nat.le_mul_of_pos_left _ hE
      _ = E * N * (V + 1) := by rw [hY]; ring
  have hNY : N ≤ Y := Nat.le_mul_of_pos_right _ (by omega)
  have hVY : V + 1 ≤ Y := Nat.le_mul_of_pos_left _ hN1
  -- trees
  have hT1 : (∑ i ∈ range S.d, (treeWork (S := S) m f (S.level B (srcOK S B) (i + 1)).length
      ((2 * t).choose 0) + 41)) ≤ 16041 * (S.d * Y) := by
    calc _ ≤ ∑ _i ∈ range S.d, 16041 * Y := sum_le_sum fun i hi => by
          rw [Nat.choose_zero_right]
          have := treeWork_le (S := S) m f _ N hf (hD.lvlS (i + 1) (by simp at hi; omega)) hN1
          rw [← hV] at this
          omega
      _ = _ := by rw [sum_const, card_range, smul_eq_mul]; ring
  have hT2 : (∑ i ∈ range S.d, (treeWork (S := S) m f (S.level B (dstOK S B) (S.d - i)).length
      ((2 * t).choose 0) + foldWork B m f t 0 i + 130)) ≤ 18230 * (S.d * Y) := by
    calc _ ≤ ∑ _i ∈ range S.d, 18230 * Y := sum_le_sum fun i hi => by
          simp only [mem_range] at hi
          rw [Nat.choose_zero_right]
          have h1 := treeWork_le (S := S) m f _ N hf (hD.lvlD (S.d - i) (by omega)) hN1
          rw [← hV] at h1
          have h2 : foldWork B m f t 0 i ≤ 2100 * Y := by
            unfold foldWork
            rw [Nat.choose_zero_right]
            have a := hD.lvlD (S.d - 1 - i) (by omega)
            have b := hD.fold (S.d - 1 - i) (by omega)
            calc 350 * (1 + 1) * (V + 1) * ((S.level B (dstOK S B) (S.d - 1 - i)).length +
                  incidenceCount (S.egressFold B (S.d - 1 - i)) + 1)
                ≤ 700 * (V + 1) * (3 * N) := by
                  rw [show 350 * (1 + 1) * (V + 1) = 700 * (V + 1) by ring]
                  exact Nat.mul_le_mul_left _ (by omega)
              _ = 2100 * Y := by rw [hY]; ring
          omega
      _ = _ := by rw [sum_const, card_range, smul_eq_mul]; ring
  have hW1 : 2 ^ S.labelBits + 1 ≤ 2 * N := by have := hD.W_le; omega
  have hWV : (2 ^ S.labelBits + 1) * (V + 1) ≤ 2 * Y := by
    calc (2 ^ S.labelBits + 1) * (V + 1) ≤ (2 * N) * (V + 1) := Nat.mul_le_mul_right _ hW1
      _ = 2 * Y := by rw [hY]; ring
  -- charged edge work
  have hCE : EdgeRAM.chargedEdgeWork (S := S) m f t ≤ 20000 * Y := by
    unfold EdgeRAM.chargedEdgeWork
    rw [Nat.choose_zero_right]
    have hv : EdgeRAM.Vol S m f = V := rfl
    rw [hv]
    have g1 : 350 * (1 + 1) * (V + 1) * (2 ^ S.labelBits + incidenceCount S.chargedDirectory + 1) ≤
        2100 * Y := by
      calc 350 * (1 + 1) * (V + 1) * (2 ^ S.labelBits + incidenceCount S.chargedDirectory + 1)
          ≤ 700 * (V + 1) * (3 * N) := by
            rw [show 350 * (1 + 1) * (V + 1) = 700 * (V + 1) by ring]
            exact Nat.mul_le_mul_left _ (by have := hD.W_le; have := hD.dirC; omega)
        _ = 2100 * Y := by rw [hY]; ring
    have g2 : 96 * (2 ^ S.labelBits + 1) * (0 + 1) ≤ 192 * Y := by
      have : 2 ^ S.labelBits + 1 ≤ 2 * Y := le_trans hW1 (by omega)
      omega
    have g3 := hD.NG
    omega
  have hegr : EdgeRAM.egressWork B m f t ≤ 10000 * Y + 18230 * (S.d * Y) := by
    unfold EdgeRAM.egressWork
    rw [Nat.choose_zero_right]
    have hv : EdgeRAM.Vol S m f = V := rfl
    rw [hv]
    have g1 : 350 * (1 + 1) * (V + 1) * ((S.level B (dstOK S B) S.d).length +
        incidenceCount (S.freeDirectory B) + 1) ≤ 2100 * Y := by
      calc _ ≤ 700 * (V + 1) * (3 * N) := by
            rw [show 350 * (1 + 1) * (V + 1) = 700 * (V + 1) by ring]
            exact Nat.mul_le_mul_left _ (by have := hD.lvlD S.d le_rfl; have := hD.dirF; omega)
        _ = 2100 * Y := by rw [hY]; ring
    rw [Nat.choose_zero_right] at hT2
    have hC' : chirpWork (S := S) m f 1 ≤ 2160 * Y := hC
    omega
  have hing : EdgeRAM.ingressWork B m f t ≤ 2200 * Y + 16041 * (S.d * Y) := by
    unfold EdgeRAM.ingressWork
    rw [Nat.choose_zero_right] at hT1 ⊢
    have hC' : chirpWork (S := S) m f 1 ≤ 2160 * Y := hC
    omega
  unfold EdgeRAM.prepWork EdgeRAM.mixWork EdgeRAM.addWork EdgeRAM.finWork
  rw [Nat.choose_zero_right]
  have hv : EdgeRAM.Vol S m f = V := rfl
  rw [hv]
  have hNK : 4 * Edge.nKeys B ≤ 4 * N := by unfold Edge.nKeys; have := hD.NK; omega
  have hW2 : 150 * (2 ^ S.labelBits + 1) * (1 + 1) * (V + 1) ≤ 600 * Y := by
    calc 150 * (2 ^ S.labelBits + 1) * (1 + 1) * (V + 1) = 300 * ((2 ^ S.labelBits + 1) * (V + 1)) := by ring
      _ ≤ 300 * (2 * Y) := Nat.mul_le_mul_left _ hWV
      _ = 600 * Y := by ring
  generalize E * N * (V + 1) = X at hK hdY hYX ⊢
  generalize S.d * Y = DY at hdY hing hegr
  omega

end

end Stages

end Cube.CountingWork


