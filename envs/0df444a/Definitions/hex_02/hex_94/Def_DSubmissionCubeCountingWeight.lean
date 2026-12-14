-- Prove2me | Definitions.hex_02.hex_94.Def_DSubmissionCubeCountingWeight
-- name    : DSubmissionCubeCountingWeight
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T15:29:32.467539+00:00
-- url     : https://prove2.me/theorems/02943427-9036-5ee0-ba14-68d64ecbdf14
-- title:
--   D module Submission.Cube.CountingWeight
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_4c.hex_8e.Def_DSubmissionCubeCountingWidth
import Definitions.hex_33.hex_34.Def_DSubmissionCubeCountingLabels
import Definitions.hex_52.hex_b0.Def_DSubmissionAdaptiveNativeAdaptiveRootFreeDriver
import Definitions.hex_10.hex_6f.Def_DSubmissionAdaptiveNativeLinearMiddleOptimalEnvelope3
import Definitions.hex_c7.hex_68.Def_DSubmissionCubeWidthPlan
import Definitions.hex_43.hex_0d.Def_DSubmissionMultiscaleEndpointPlain2
import Definitions.hex_43.hex_20.Def_DSubmissionMultiscaleRectangleAction
import Definitions.hex_15.hex_1a.Def_DSubmissionMultiscaleInputsWeight
import Definitions.hex_95.hex_19.Def_DSubmissionMultiscaleBoundaryExecFree

set_option autoImplicit false
set_option maxHeartbeats 4000000

/-! # The weight field of `Cube.TopLevel.Inputs`

Target (`Inputs.weight_le`): eventually
`groups · Σ_{u ∈ bankCalls} scale u / scale k ≤ poly^(c(d+1)) · 2^β`, with
`scale u = 2^u √(u+1)` and the bank list
`Design.bankCalls nOut nEv nIn srcCalls edgeCalls dstCalls` (`Counting.bankCalls`).

Notation: `H = m + a`, `V = 2^(2Hf)`, `W = 2^labelBits`, `gam k V = V / (2^k √(k+1))`.

1. Every stage list is a flatMap of `replicate c u` blocks with `c·2^u ≤ n·V`
   (`Multiscale.InputsWeight.block_le`, `ingress_le`, `egress_le`, `endpoint_le`):
   `wsum src ≤ gam·(TI + FS)`, `wsum dst ≤ gam·(TO + FS)`, `wsum edge ≤ gam·CH`, with
   `TI = Σ_i |lvl_src(i+1)| √(f·Ab_i+1)`, `FS = FV √(2fL+1)`, `CH = NG √(2f(a+1)+1)`.
2. The bank list weighs `nOut·wsum src + nEv·wsum edge + nIn·wsum dst`, and the packing
   `2^k = groups · W · 2^m · V` gives `groups · gam = 1/(W 2^m √(k+1))`.
3. **Run multiplicity.** `nOut + nIn ≤ 3·2^m(8⌊√m⌋+12) ≤ 60·2^m·√m` and `nEv ≤ 2m·2^m`.
   The width ratio `√(fA+1)/√(k+1) ≤ √(A+1)/√m` (from `2(m+a)f ≤ k`) cancels the `√m`
   of the runs and one `√m` of the events; the other `√m` of the events is paid by the
   capacity test, `NG · √m ≤ W` (`CountingLabels.NG_sq_m_le`, from `W ≥ 2·4^L·m`).
   Result (`weight_norm`): `weight ≤ (60/W)(TI' + TO' + FS') + 2 √(2(a+1)+1)`, with the
   `√(A+1)` forms `TI'`, `TO'`, `FS' = FV √(2L+1)`.
4. The label counts (`CountingLabels`): `TI', TO' ≤ W·P^(8d+1)·2^β`,
   `FV ≤ W·P^(2d)·3^L`, `3^L ≤ 2^β`, `√(2a+3) ≤ P·2^β`. So `weight_le` holds with
   `weightConst = 9`.

The same chain with the sentinels appended once (`bankCalls ++ sentC`) costs
`(2+2NK)/(W 2^m)` more (`weight_le_sent`, constant `10`).

The chain mirrors `Multiscale/InputsWeight.lean` (credit to its authors); the generic
block lemmas are used from there unchanged. -/

namespace Cube.Counting
open Finset Filter Multiscale Multiscale.Shape
open AdaptiveDFT.AdaptiveRootFreeDriver (scale)
open Multiscale.InputsWeight (wsum gam gam_nonneg block_le wsum_append wsum_flatMap
  wsum_flatten_replicate wsum_nonneg list_sum_le_const freeVol den_pos sqrt_mono_nat)
noncomputable section

/-! ## 1. The stage lists (generic) -/

section Generic
variable {S : Shape} (B : S.Banks) (m f t : ℕ)

theorem srcEnd_wsum_le (k : ℕ) (hm : 0 < m) :
    wsum k (EdgeRAM.srcEndCalls B m f t) ≤
      (freeVol B : ℕ) * (gam k (2 ^ (f * (2 * (m + S.auxDim)))) * Real.sqrt ((f * (2 * S.L) : ℕ) + 1)) := by
  unfold EdgeRAM.srcEndCalls freeVol
  rw [wsum_flatMap]
  apply Multiscale.InputsWeight.list_sum_le
  intro σ hσ
  have h := Multiscale.InputsWeight.endpoint_le m f k (2 ^ S.ell σ) ((2 * t).choose 0) (S.hsOf σ) hm
    (S.hsOf_le B hσ) (Multiscale.InputsWeight.hsOf_le_L σ)
  simp only [Nat.choose_zero_right, mul_one] at h ⊢
  exact h.trans (le_of_eq (by ring))

theorem dstEnd_wsum_le (k : ℕ) (hm : 0 < m) :
    wsum k (EdgeRAM.dstEndCalls B m f t) ≤
      (freeVol B : ℕ) * (gam k (2 ^ (f * (2 * (m + S.auxDim)))) * Real.sqrt ((f * (2 * S.L) : ℕ) + 1)) := by
  unfold EdgeRAM.dstEndCalls freeVol
  rw [wsum_flatMap]
  apply Multiscale.InputsWeight.list_sum_le
  intro σ _
  have h := Multiscale.InputsWeight.endpoint_le m f k (2 ^ S.ell σ) ((2 * t).choose 0) (S.hdOf σ) hm
    (S.hdOf_le σ) (Multiscale.InputsWeight.hdOf_le_L σ)
  simp only [Nat.choose_zero_right, mul_one] at h ⊢
  exact h.trans (le_of_eq (by ring))

omit B in
theorem edge_wsum_le (k : ℕ) (hm : 0 < m) :
    wsum k (EdgeRAM.edgeCalls (S := S) m f) ≤
      (S.chargedGroups).length * (gam k (2 ^ (f * (2 * (m + S.auxDim)))) *
        Real.sqrt ((f * (2 * (S.auxDim + 1)) : ℕ) + 1)) := by
  unfold EdgeRAM.edgeCalls
  rw [wsum_flatMap]
  apply list_sum_le_const
  intro g _
  unfold EdgeRAM.chargedGroupCalls
  have hv : 2 ^ (f * (2 * (m - 1))) * 2 ^ (f * (2 * (S.auxDim + 1))) ≤ 1 * 2 ^ (f * (2 * (m + S.auxDim))) := by
    rw [← pow_add, ← Nat.mul_add, show 2 * (m - 1) + 2 * (S.auxDim + 1) = 2 * (m + S.auxDim) by omega,
      one_mul]
  have := block_le k _ _ 1 _ hv
  simpa using this

theorem src_wsum_le (k : ℕ) (hm : 0 < m) (Ai : ℕ → ℕ)
    (hAi : ∀ i < S.d, ∀ e < (S.ingressLevel B m i).len,
      (AdaptiveDFT.LinearBundleRAM.axes (Multiscale.TreeBundleRAM.flagsAt (S.ingressLevel B m i) e)).card ≤ Ai i) :
    wsum k (EdgeRAM.srcCalls B m f t) ≤
      ∑ i ∈ range S.d, ((S.level B (Shape.srcOK S B) (i + 1)).length *
        gam k (2 ^ (f * (2 * (m + S.auxDim)))) * Real.sqrt ((f * Ai i : ℕ) + 1)) +
      (freeVol B : ℕ) * (gam k (2 ^ (f * (2 * (m + S.auxDim)))) * Real.sqrt ((f * (2 * S.L) : ℕ) + 1)) := by
  unfold EdgeRAM.srcCalls
  rw [wsum_append]
  have h1 := Multiscale.InputsWeight.ingress_le B m f t k 0 Ai hAi
  simp only [Nat.choose_zero_right, Nat.cast_one, mul_one] at h1
  have h2 := srcEnd_wsum_le B m f t k hm
  linarith

theorem dst_wsum_le (k : ℕ) (hm : 0 < m) (Ao : ℕ → ℕ)
    (hAo : ∀ i < S.d, ∀ e < (S.egressLevel B m i).len,
      (AdaptiveDFT.LinearBundleRAM.axes (Multiscale.TreeBundleRAM.flagsAt (S.egressLevel B m i) e)).card ≤ Ao i) :
    wsum k (EdgeRAM.dstCalls B m f t) ≤
      ∑ i ∈ range S.d, ((S.level B (Shape.dstOK S B) (i + 1)).length *
        gam k (2 ^ (f * (2 * (m + S.auxDim)))) * Real.sqrt ((f * Ao i : ℕ) + 1)) +
      (freeVol B : ℕ) * (gam k (2 ^ (f * (2 * (m + S.auxDim)))) * Real.sqrt ((f * (2 * S.L) : ℕ) + 1)) := by
  unfold EdgeRAM.dstCalls
  rw [wsum_append]
  have h1 := Multiscale.InputsWeight.egress_le B m f t k 0 Ao hAo
  simp only [Nat.choose_zero_right, Nat.cast_one, mul_one] at h1
  have h2 := dstEnd_wsum_le B m f t k hm
  linarith

end Generic

/-- The weight of the bank list is linear in the counts. -/
theorem wsum_bankCalls (k nO nE nI : ℕ) (sc ec dc : List ℕ) :
    wsum k (Design.bankCalls nO nE nI sc ec dc) = nO * wsum k sc + nE * wsum k ec + nI * wsum k dc := by
  unfold Design.bankCalls
  rw [wsum_append, wsum_append, wsum_flatten_replicate, wsum_flatten_replicate, wsum_flatten_replicate]

/-! ## 2. The concrete plan -/

open Cube.WidthPlan (shape banks)

/-- The packed row volume `V = 2^low`. -/
def Vk (k : ℕ) : ℕ := 2 ^ (WidthPlan.f k * (2 * (WidthPlan.m k + WidthPlan.a k)))

theorem Vk_eq (k : ℕ) : Vk k = 2 ^ WidthPlan.low k := by
  unfold Vk WidthPlan.low; congr 1; ring

def lvlS (k i : ℕ) : ℕ := ((shape k).level (banks k) (Shape.srcOK (shape k) (banks k)) (i + 1)).length
def lvlD (k i : ℕ) : ℕ := ((shape k).level (banks k) (Shape.dstOK (shape k) (banks k)) (i + 1)).length

/-- Axis bound of a block-`i` tree node: out-slots of block `i` in both halves. -/
def Ab (k i : ℕ) : ℕ := 2 * ∑ p ∈ (shape k).block i, (2 ^ (shape k).r p - 1)

def NK (k : ℕ) : ℕ := ((shape k).keyList (banks k)).length
def NG (k : ℕ) : ℕ := ((shape k).chargedGroups).length

def TI (k : ℕ) : ℝ := ∑ i ∈ range (Policy.d k), (lvlS k i : ℝ) * Real.sqrt ((WidthPlan.f k * Ab k i : ℕ) + 1)
def TO (k : ℕ) : ℝ := ∑ i ∈ range (Policy.d k), (lvlD k i : ℝ) * Real.sqrt ((WidthPlan.f k * Ab k i : ℕ) + 1)
def FS (k : ℕ) : ℝ := (CountingLabels.FV k : ℝ) * Real.sqrt ((WidthPlan.f k * (2 * Policy.L k) : ℕ) + 1)
def CH (k : ℕ) : ℝ := (NG k : ℝ) * Real.sqrt ((WidthPlan.f k * (2 * (WidthPlan.a k + 1)) : ℕ) + 1)

theorem TI_nonneg (k : ℕ) : 0 ≤ TI k := sum_nonneg fun _ _ => by positivity
theorem TO_nonneg (k : ℕ) : 0 ≤ TO k := sum_nonneg fun _ _ => by positivity
theorem FS_nonneg (k : ℕ) : 0 ≤ FS k := by unfold FS; positivity
theorem CH_nonneg (k : ℕ) : 0 ≤ CH k := by unfold CH; positivity

theorem hAi (k : ℕ) : ∀ i < (shape k).d, ∀ e < ((shape k).ingressLevel (banks k) (WidthPlan.m k) i).len,
    (AdaptiveDFT.LinearBundleRAM.axes (Multiscale.TreeBundleRAM.flagsAt
      ((shape k).ingressLevel (banks k) (WidthPlan.m k) i) e)).card ≤ Ab k i := by
  intro i _ e he
  have he' : e < ((shape k).level (banks k) (Shape.srcOK _ (banks k)) (i + 1)).length := by
    simpa only [Shape.ingressLevel, OAI.PowerSaving.Tape.len_tab] using he
  rw [((shape k).ingressLevel_look (banks k) (WidthPlan.m k) i e he').2]
  exact Multiscale.CountingLabels.tree_axes_le (shape k) (banks k) (WidthPlan.m k) _ i _ _

theorem hAo (k : ℕ) : ∀ i < (shape k).d, ∀ e < ((shape k).egressLevel (banks k) (WidthPlan.m k) i).len,
    (AdaptiveDFT.LinearBundleRAM.axes (Multiscale.TreeBundleRAM.flagsAt
      ((shape k).egressLevel (banks k) (WidthPlan.m k) i) e)).card ≤ Ab k i := by
  intro i _ e he
  have he' : e < ((shape k).level (banks k) (Shape.dstOK _ (banks k)) (i + 1)).length := by
    simpa only [Shape.egressLevel, OAI.PowerSaving.Tape.len_tab] using he
  rw [((shape k).egressLevel_look (banks k) (WidthPlan.m k) i e he').2]
  exact Multiscale.CountingLabels.tree_axes_le (shape k) (banks k) (WidthPlan.m k) _ i _ _

theorem srcC_le (k : ℕ) : wsum k (srcC k) ≤ gam k (Vk k) * (TI k + FS k) := by
  have h := src_wsum_le (banks k) (WidthPlan.m k) (WidthPlan.f k) (WidthPlan.t k) k (WidthPlan.m_pos k)
    (Ab k) (hAi k)
  have e1 : gam k (Vk k) * TI k = ∑ i ∈ range (shape k).d,
      (((shape k).level (banks k) (Shape.srcOK (shape k) (banks k)) (i + 1)).length : ℝ) * gam k (Vk k) *
        Real.sqrt ((WidthPlan.f k * Ab k i : ℕ) + 1) := by
    unfold TI; rw [Finset.mul_sum]; apply sum_congr rfl; intro i _; unfold lvlS; ring
  have e2 : gam k (Vk k) * FS k = (freeVol (banks k) : ℕ) * (gam k (Vk k) *
      Real.sqrt ((WidthPlan.f k * (2 * (shape k).L) : ℕ) + 1)) := by
    unfold FS CountingLabels.FV; rw [WidthPlan.shape_L]; ring
  rw [mul_add, e1, e2]
  exact h

theorem dstC_le (k : ℕ) : wsum k (dstC k) ≤ gam k (Vk k) * (TO k + FS k) := by
  have h := dst_wsum_le (banks k) (WidthPlan.m k) (WidthPlan.f k) (WidthPlan.t k) k (WidthPlan.m_pos k)
    (Ab k) (hAo k)
  have e1 : gam k (Vk k) * TO k = ∑ i ∈ range (shape k).d,
      (((shape k).level (banks k) (Shape.dstOK (shape k) (banks k)) (i + 1)).length : ℝ) * gam k (Vk k) *
        Real.sqrt ((WidthPlan.f k * Ab k i : ℕ) + 1) := by
    unfold TO; rw [Finset.mul_sum]; apply sum_congr rfl; intro i _; unfold lvlD; ring
  have e2 : gam k (Vk k) * FS k = (freeVol (banks k) : ℕ) * (gam k (Vk k) *
      Real.sqrt ((WidthPlan.f k * (2 * (shape k).L) : ℕ) + 1)) := by
    unfold FS CountingLabels.FV; rw [WidthPlan.shape_L]; ring
  rw [mul_add, e1, e2]
  exact h

theorem edgeC_le (k : ℕ) : wsum k (edgeC k) ≤ gam k (Vk k) * CH k := by
  have h := edge_wsum_le (S := shape k) (WidthPlan.m k) (WidthPlan.f k) k (WidthPlan.m_pos k)
  refine h.trans (le_of_eq ?_)
  unfold CH Vk NG WidthPlan.a; ring

/-- The concrete bank list, for any counts. -/
theorem bank_wsum_le (k nO nE nI : ℕ) :
    wsum k (Design.bankCalls nO nE nI (srcC k) (edgeC k) (dstC k)) ≤
      gam k (Vk k) * ((nO + nI : ℕ) * (TI k + TO k + FS k) + nE * CH k) := by
  rw [wsum_bankCalls]
  have h1 := srcC_le k
  have h2 := edgeC_le k
  have h3 := dstC_le k
  have hg := gam_nonneg k (Vk k)
  have hI := TI_nonneg k
  have hO := TO_nonneg k
  have hF := FS_nonneg k
  have hC := CH_nonneg k
  have a1 : (nO : ℝ) * wsum k (srcC k) ≤ nO * (gam k (Vk k) * (TI k + FS k)) :=
    mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
  have a2 : (nE : ℝ) * wsum k (edgeC k) ≤ nE * (gam k (Vk k) * CH k) :=
    mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
  have a3 : (nI : ℝ) * wsum k (dstC k) ≤ nI * (gam k (Vk k) * (TO k + FS k)) :=
    mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)
  have hO0 : (0 : ℝ) ≤ nO := Nat.cast_nonneg _
  have hI0 : (0 : ℝ) ≤ nI := Nat.cast_nonneg _
  have b1 : (nO : ℝ) * (gam k (Vk k) * (TI k + FS k)) ≤ nO * (gam k (Vk k) * (TI k + TO k + FS k)) := by
    gcongr; linarith
  have b2 : (nI : ℝ) * (gam k (Vk k) * (TO k + FS k)) ≤ nI * (gam k (Vk k) * (TI k + TO k + FS k)) := by
    gcongr; linarith
  push_cast
  nlinarith

/-! ## 3. Packing and run multiplicity -/

theorem groups_gam (k : ℕ) (hf : 0 < WidthPlan.f k) :
    (WidthPlan.groups k : ℝ) * gam k (Vk k) =
      1 / ((WidthPlan.W k : ℝ) * (2 : ℝ) ^ WidthPlan.m k * Real.sqrt ((k : ℝ) + 1)) := by
  have hfill := WidthPlan.fill k hf
  unfold AdaptiveDFT.FlatMiddleSchedulerRAM.capacity at hfill
  have hfR : ((2 : ℝ) ^ k) = (WidthPlan.groups k : ℝ) * (WidthPlan.W k * 2 ^ WidthPlan.m k * Vk k) := by
    have : ((2 ^ k : ℕ) : ℝ) = ((WidthPlan.groups k * (WidthPlan.W k * WidthPlan.slots k *
        2 ^ WidthPlan.low k) : ℕ) : ℝ) := by rw [hfill]
    push_cast at this
    rw [this, Vk_eq]
    unfold WidthPlan.slots WidthPlan.reserve
    push_cast; ring
  have hG : (0 : ℝ) < WidthPlan.groups k := by exact_mod_cast Nat.two_pow_pos _
  have hW : (0 : ℝ) < WidthPlan.W k := by exact_mod_cast WidthPlan.W_pos k
  have hV : (0 : ℝ) < Vk k := by unfold Vk; positivity
  have hs : 0 < Real.sqrt ((k : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  unfold gam
  rw [hfR]
  field_simp

/-- The width ratio: `m (fA + 1) ≤ (A + 1)(k + 1)` (from `2(m+a)f ≤ k`, `f ≥ 1`). -/
theorem ratio_nat (k A : ℕ) (hf : 0 < WidthPlan.f k) :
    WidthPlan.m k * (WidthPlan.f k * A + 1) ≤ (A + 1) * (k + 1) := by
  have h1 := WidthPlan.low_le_k k
  unfold WidthPlan.low at h1
  have h2 : WidthPlan.m k * WidthPlan.f k ≤ k := by nlinarith
  have h3 : WidthPlan.m k ≤ k := by nlinarith
  have h4 : WidthPlan.m k * (WidthPlan.f k * A) ≤ k * A := by
    calc WidthPlan.m k * (WidthPlan.f k * A) = (WidthPlan.m k * WidthPlan.f k) * A := by ring
      _ ≤ k * A := Nat.mul_le_mul_right _ h2
  nlinarith

theorem ratio_real (k A : ℕ) (hf : 0 < WidthPlan.f k) :
    Real.sqrt (WidthPlan.m k) * Real.sqrt ((WidthPlan.f k * A : ℕ) + 1) ≤
      Real.sqrt ((A : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1) := by
  rw [← Real.sqrt_mul (Nat.cast_nonneg _), ← Real.sqrt_mul (by positivity)]
  apply Real.sqrt_le_sqrt
  have := ratio_nat k A hf
  have : ((WidthPlan.m k * (WidthPlan.f k * A + 1) : ℕ) : ℝ) ≤ (((A + 1) * (k + 1) : ℕ) : ℝ) := by
    exact_mod_cast this
  push_cast at this ⊢; linarith

/-- Runs over the three passes: `nOut + nIn ≤ 60 · 2^m · √m`. -/
theorem runs_real (m : ℕ) (hm : 1 ≤ m) :
    ((nOut m + nIn m : ℕ) : ℝ) ≤ 60 * (2 : ℝ) ^ m * Real.sqrt m := by
  have h := nOut_add_nIn_le m
  have hR : ((nOut m + nIn m : ℕ) : ℝ) ≤ 3 * ((2 : ℝ) ^ m * (8 * (Nat.sqrt m : ℝ) + 12)) := by
    exact_mod_cast h
  have hs : (Nat.sqrt m : ℝ) ≤ Real.sqrt m := Real.nat_sqrt_le_real_sqrt
  have hs1 : (1 : ℝ) ≤ Real.sqrt m := by
    rw [Real.one_le_sqrt]; exact_mod_cast hm
  have h2 : (0 : ℝ) < 2 ^ m := by positivity
  nlinarith

/-- Events over the three passes: `nEv ≤ 2 · m · 2^m = 2 · √m · √m · 2^m`. -/
theorem events_real (m : ℕ) : ((nEv m : ℕ) : ℝ) ≤ 2 * Real.sqrt m * Real.sqrt m * (2 : ℝ) ^ m := by
  have h := nEv_le m
  have hR : ((nEv m : ℕ) : ℝ) ≤ 2 * m * (2 : ℝ) ^ m := by exact_mod_cast h
  rw [mul_assoc 2, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  exact hR

/-- `√m · NG ≤ W`. -/
theorem NG_sqrt_le (k : ℕ) : Real.sqrt (WidthPlan.m k) * (NG k : ℝ) ≤ WidthPlan.W k := by
  have h := CountingLabels.NG_sq_m_le k
  have hR : ((NG k : ℝ)) ^ 2 * (WidthPlan.m k : ℝ) ≤ (WidthPlan.W k : ℝ) ^ 2 := by
    unfold NG; exact_mod_cast h
  have h0 : (0 : ℝ) ≤ Real.sqrt (WidthPlan.m k) * (NG k : ℝ) := by positivity
  have hW : (0 : ℝ) ≤ WidthPlan.W k := Nat.cast_nonneg _
  have hsq : (Real.sqrt (WidthPlan.m k) * (NG k : ℝ)) ^ 2 ≤ (WidthPlan.W k : ℝ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]; linarith
  exact (pow_le_pow_iff_left₀ h0 hW two_ne_zero).mp hsq

/-- Normalized sums. -/
def TI' (k : ℕ) : ℝ := ∑ i ∈ range (Policy.d k), (lvlS k i : ℝ) * Real.sqrt ((Ab k i : ℝ) + 1)
def TO' (k : ℕ) : ℝ := ∑ i ∈ range (Policy.d k), (lvlD k i : ℝ) * Real.sqrt ((Ab k i : ℝ) + 1)
def FS' (k : ℕ) : ℝ := (CountingLabels.FV k : ℝ) * Real.sqrt (((2 * Policy.L k : ℕ) : ℝ) + 1)

theorem sum_ratio (k : ℕ) (hf : 0 < WidthPlan.f k) (lv : ℕ → ℕ) :
    Real.sqrt (WidthPlan.m k) * (∑ i ∈ range (Policy.d k), (lv i : ℝ) *
        Real.sqrt ((WidthPlan.f k * Ab k i : ℕ) + 1)) ≤
      (∑ i ∈ range (Policy.d k), (lv i : ℝ) * Real.sqrt ((Ab k i : ℝ) + 1)) * Real.sqrt ((k : ℝ) + 1) := by
  rw [Finset.mul_sum, Finset.sum_mul]
  apply sum_le_sum; intro i _
  have := ratio_real k (Ab k i) hf
  have h0 : (0 : ℝ) ≤ lv i := Nat.cast_nonneg _
  nlinarith

/-- **The reduction.** Once `f > 0`:
`groups · wsum(bankCalls) ≤ (60/W)(TI' + TO' + FS') + 2 √(2(a+1)+1)`. -/
theorem weight_norm_gen (k nO nE nI : ℕ) (hf : 0 < WidthPlan.f k)
    (hRuns : ((nO + nI : ℕ) : ℝ) ≤ 60 * (2 : ℝ) ^ WidthPlan.m k * Real.sqrt (WidthPlan.m k))
    (hEv : (nE : ℝ) ≤ 2 * Real.sqrt (WidthPlan.m k) * Real.sqrt (WidthPlan.m k) * (2 : ℝ) ^ WidthPlan.m k) :
    (WidthPlan.groups k : ℝ) * wsum k (Design.bankCalls nO nE nI (srcC k) (edgeC k) (dstC k)) ≤
      60 / (WidthPlan.W k : ℝ) * (TI' k + TO' k + FS' k) +
        2 * Real.sqrt (((2 * (WidthPlan.a k + 1) : ℕ) : ℝ) + 1) := by
  set M := WidthPlan.m k
  have hm1 : 1 ≤ M := WidthPlan.m_pos k
  have hb := bank_wsum_le k nO nE nI
  have hG0 : (0 : ℝ) ≤ WidthPlan.groups k := Nat.cast_nonneg _
  have hW : (0 : ℝ) < WidthPlan.W k := by exact_mod_cast WidthPlan.W_pos k
  have h2m : (0 : ℝ) < 2 ^ M := by positivity
  have hs : 0 < Real.sqrt ((k : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  have hsm : 0 < Real.sqrt (M : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hm1)
  set D := (WidthPlan.W k : ℝ) * (2 : ℝ) ^ M * Real.sqrt ((k : ℝ) + 1) with hD
  have hD0 : 0 < D := by positivity
  have hgg := groups_gam k hf
  -- step: groups * wsum ≤ (runs·(TI+TO+FS) + nEv·CH) / D
  have e1 : (WidthPlan.groups k : ℝ) * wsum k (Design.bankCalls nO nE nI (srcC k) (edgeC k) (dstC k)) ≤
      ((nO + nI : ℕ) * (TI k + TO k + FS k) + nE * CH k) / D := by
    have := mul_le_mul_of_nonneg_left hb hG0
    rw [← mul_assoc, hgg] at this
    rw [div_eq_mul_one_div, mul_comm _ (1 / D)]
    exact this
  -- the run term
  have hT : Real.sqrt (M : ℝ) * (TI k + TO k + FS k) ≤ (TI' k + TO' k + FS' k) * Real.sqrt ((k : ℝ) + 1) := by
    have a1 := sum_ratio k hf (lvlS k)
    have a2 := sum_ratio k hf (lvlD k)
    have a3 : Real.sqrt (M : ℝ) * FS k ≤ FS' k * Real.sqrt ((k : ℝ) + 1) := by
      unfold FS FS'
      have := ratio_real k (2 * Policy.L k) hf
      have h0 : (0 : ℝ) ≤ CountingLabels.FV k := Nat.cast_nonneg _
      nlinarith
    unfold TI TO TI' TO' at *
    nlinarith
  have hTn : 0 ≤ TI k + TO k + FS k := by
    have := TI_nonneg k; have := TO_nonneg k; have := FS_nonneg k; linarith
  have r1 : ((nO + nI : ℕ) : ℝ) * (TI k + TO k + FS k) ≤
      60 * (2 : ℝ) ^ M * ((TI' k + TO' k + FS' k) * Real.sqrt ((k : ℝ) + 1)) := by
    calc ((nO + nI : ℕ) : ℝ) * (TI k + TO k + FS k)
        ≤ 60 * (2 : ℝ) ^ M * Real.sqrt M * (TI k + TO k + FS k) :=
          mul_le_mul_of_nonneg_right hRuns hTn
      _ = 60 * (2 : ℝ) ^ M * (Real.sqrt M * (TI k + TO k + FS k)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hT (by positivity)
  -- the event term
  have hC : Real.sqrt (M : ℝ) * CH k ≤ (NG k : ℝ) * Real.sqrt (((2 * (WidthPlan.a k + 1) : ℕ) : ℝ) + 1) *
      Real.sqrt ((k : ℝ) + 1) := by
    unfold CH
    have := ratio_real k (2 * (WidthPlan.a k + 1)) hf
    have h0 : (0 : ℝ) ≤ NG k := Nat.cast_nonneg _
    nlinarith
  have hNG := NG_sqrt_le k
  have hCn := CH_nonneg k
  have r2 : (nE : ℝ) * CH k ≤ 2 * (2 : ℝ) ^ M * (WidthPlan.W k : ℝ) *
      (Real.sqrt (((2 * (WidthPlan.a k + 1) : ℕ) : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1)) := by
    have hq : 0 ≤ Real.sqrt (((2 * (WidthPlan.a k + 1) : ℕ) : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1) := by
      positivity
    calc (nE : ℝ) * CH k ≤ 2 * Real.sqrt M * Real.sqrt M * (2 : ℝ) ^ M * CH k :=
          mul_le_mul_of_nonneg_right hEv hCn
      _ = 2 * (2 : ℝ) ^ M * Real.sqrt M * (Real.sqrt M * CH k) := by ring
      _ ≤ 2 * (2 : ℝ) ^ M * Real.sqrt M * ((NG k : ℝ) *
            Real.sqrt (((2 * (WidthPlan.a k + 1) : ℕ) : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hC (by positivity)
      _ = 2 * (2 : ℝ) ^ M * (Real.sqrt M * (NG k : ℝ)) *
            (Real.sqrt (((2 * (WidthPlan.a k + 1) : ℕ) : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1)) := by ring
      _ ≤ _ := by gcongr
  refine e1.trans ?_
  rw [div_le_iff₀ hD0]
  have e2 : (60 / (WidthPlan.W k : ℝ) * (TI' k + TO' k + FS' k) +
      2 * Real.sqrt (((2 * (WidthPlan.a k + 1) : ℕ) : ℝ) + 1)) * D =
      60 * (2 : ℝ) ^ M * ((TI' k + TO' k + FS' k) * Real.sqrt ((k : ℝ) + 1)) +
        2 * (2 : ℝ) ^ M * (WidthPlan.W k : ℝ) *
          (Real.sqrt (((2 * (WidthPlan.a k + 1) : ℕ) : ℝ) + 1) * Real.sqrt ((k : ℝ) + 1)) := by
    rw [hD]; field_simp
  rw [e2]
  linarith

theorem weight_norm (k : ℕ) (hf : 0 < WidthPlan.f k) :
    (WidthPlan.groups k : ℝ) * wsum k (bankCalls k) ≤
      60 / (WidthPlan.W k : ℝ) * (TI' k + TO' k + FS' k) +
        2 * Real.sqrt (((2 * (WidthPlan.a k + 1) : ℕ) : ℝ) + 1) :=
  weight_norm_gen k _ _ _ hf (runs_real _ (WidthPlan.m_pos k)) (events_real _)

/-! ## 4. Label counts and assembly -/

theorem poly_ge (k : ℕ) : (4 : ℝ) ≤ Policy.poly k := by
  have := CountingLabels.Pn_ge k; exact_mod_cast this

theorem L_sqrt_le (k : ℕ) : Real.sqrt (((2 * Policy.L k : ℕ) : ℝ) + 1) ≤ Policy.poly k := by
  have hP := poly_ge k
  rw [Real.sqrt_le_left (by linarith)]
  unfold Policy.poly; push_cast
  nlinarith [(Nat.cast_nonneg (Policy.L k) : (0:ℝ) ≤ _), (Nat.cast_nonneg (Policy.beta k) : (0:ℝ) ≤ _)]

theorem aux_sqrt_le (k : ℕ) :
    Real.sqrt (((2 * (WidthPlan.a k + 1) : ℕ) : ℝ) + 1) ≤ Policy.poly k * 2 ^ Policy.beta k := by
  have ha := WidthPlan.a_le k
  have hP := poly_ge k
  have h4 : (4 : ℝ) ^ Policy.beta k = (2 ^ Policy.beta k) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hb1 : (1 : ℝ) ≤ 2 ^ Policy.beta k := one_le_pow₀ (by norm_num)
  rw [Real.sqrt_le_left (by positivity)]
  have haR : (WidthPlan.a k : ℝ) ≤ Policy.L k * 4 ^ Policy.beta k + Policy.L k := by exact_mod_cast ha
  have hL : (Policy.L k : ℝ) + 4 ≤ Policy.poly k := by
    unfold Policy.poly; push_cast; linarith [(Nat.cast_nonneg (Policy.beta k) : (0:ℝ) ≤ _)]
  have hL0 : (0 : ℝ) ≤ Policy.L k := Nat.cast_nonneg _
  push_cast
  rw [mul_pow, ← h4]
  have h41 : (1 : ℝ) ≤ 4 ^ Policy.beta k := by rw [h4]; nlinarith
  have hq : 4 * (Policy.L k : ℝ) + 3 ≤ Policy.poly k ^ 2 := by nlinarith
  have := mul_le_mul_of_nonneg_right hq (show (0 : ℝ) ≤ 4 ^ Policy.beta k by positivity)
  nlinarith

/-- Real form of the squared level bound. -/
theorem lvl_real (k i N : ℕ)
    (hsq : N ^ 2 * (Ab k i + 1) ≤ (WidthPlan.W k * CountingLabels.Pn k ^ (7 * (i + 1) + 1) * 2 ^ Policy.beta k) ^ 2) :
    (N : ℝ) * Real.sqrt ((Ab k i : ℝ) + 1) ≤ WidthPlan.W k * Policy.poly k ^ (8 * (i + 1)) * 2 ^ Policy.beta k := by
  have hP1 : (1 : ℝ) ≤ Policy.poly k := by have := poly_ge k; linarith
  have hR : ((N : ℝ)) ^ 2 * ((Ab k i : ℝ) + 1) ≤
      ((WidthPlan.W k : ℝ) * Policy.poly k ^ (7 * (i + 1) + 1) * 2 ^ Policy.beta k) ^ 2 := by
    exact_mod_cast hsq
  have h0 : (0 : ℝ) ≤ (WidthPlan.W k : ℝ) * Policy.poly k ^ (7 * (i + 1) + 1) * 2 ^ Policy.beta k := by
    have := poly_ge k; positivity
  have hs := Real.sqrt_le_sqrt hR
  rw [Real.sqrt_sq h0, Real.sqrt_mul (by positivity), Real.sqrt_sq (Nat.cast_nonneg _)] at hs
  refine hs.trans ?_
  have hW : (0 : ℝ) ≤ WidthPlan.W k := Nat.cast_nonneg _
  have : (Policy.poly k : ℝ) ^ (7 * (i + 1) + 1) ≤ Policy.poly k ^ (8 * (i + 1)) :=
    pow_le_pow_right₀ hP1 (by omega)
  gcongr

theorem lvlS_le (k i : ℕ) (hi : i < Policy.d k) :
    (lvlS k i : ℝ) * Real.sqrt ((Ab k i : ℝ) + 1) ≤
      WidthPlan.W k * Policy.poly k ^ (8 * (i + 1)) * 2 ^ Policy.beta k :=
  lvl_real k i _ (CountingLabels.level_sq_le k i hi _ (CountingLabels.level_src_mul k i))

theorem lvlD_le (k i : ℕ) (hi : i < Policy.d k) :
    (lvlD k i : ℝ) * Real.sqrt ((Ab k i : ℝ) + 1) ≤
      WidthPlan.W k * Policy.poly k ^ (8 * (i + 1)) * 2 ^ Policy.beta k :=
  lvl_real k i _ (CountingLabels.level_sq_le k i hi _ (CountingLabels.level_dst_mul k i))

theorem tree_sum_le (k : ℕ) (lv : ℕ → ℕ)
    (hlv : ∀ i < Policy.d k, (lv i : ℝ) * Real.sqrt ((Ab k i : ℝ) + 1) ≤
      WidthPlan.W k * Policy.poly k ^ (8 * (i + 1)) * 2 ^ Policy.beta k) :
    ∑ i ∈ range (Policy.d k), (lv i : ℝ) * Real.sqrt ((Ab k i : ℝ) + 1) ≤
      WidthPlan.W k * Policy.poly k ^ (8 * Policy.d k + 1) * 2 ^ Policy.beta k := by
  have hP := poly_ge k
  have hd : (Policy.d k : ℝ) ≤ Policy.poly k := by
    have : Policy.d k ≤ Policy.L k := CountingLabels.shape_d_le k
    unfold Policy.poly; push_cast
    have : (Policy.d k : ℝ) ≤ Policy.L k := by exact_mod_cast this
    linarith [(Nat.cast_nonneg (Policy.beta k) : (0:ℝ) ≤ _)]
  have hW : (0 : ℝ) ≤ WidthPlan.W k := Nat.cast_nonneg _
  calc ∑ i ∈ range (Policy.d k), (lv i : ℝ) * Real.sqrt ((Ab k i : ℝ) + 1)
      ≤ ∑ _i ∈ range (Policy.d k), (WidthPlan.W k : ℝ) * Policy.poly k ^ (8 * Policy.d k) * 2 ^ Policy.beta k := by
        apply sum_le_sum; intro i hi
        have hi' := mem_range.mp hi
        refine (hlv i hi').trans ?_
        gcongr
        · linarith
        · omega
    _ = (Policy.d k : ℝ) * ((WidthPlan.W k : ℝ) * Policy.poly k ^ (8 * Policy.d k) * 2 ^ Policy.beta k) := by
        rw [sum_const, card_range, nsmul_eq_mul]
    _ ≤ Policy.poly k * ((WidthPlan.W k : ℝ) * Policy.poly k ^ (8 * Policy.d k) * 2 ^ Policy.beta k) := by
        gcongr
    _ = _ := by ring

theorem FV_real (k : ℕ) :
    (CountingLabels.FV k : ℝ) ≤ WidthPlan.W k * Policy.poly k ^ (2 * Policy.d k) * 2 ^ Policy.beta k := by
  have h := CountingLabels.FV_le_nat k
  have h3 := CountingLabels.three_pow_L_le k
  have : CountingLabels.FV k ≤ WidthPlan.W k * Policy.poly k ^ (2 * Policy.d k) * 2 ^ Policy.beta k :=
    h.trans (Nat.mul_le_mul_left _ h3)
  exact_mod_cast this

/-- **`Inputs.weight_le`**, parametric in the counts: for any run and event counts with
`nOut + nIn ≤ 60·2^m·√m` and `nEv ≤ 2m·2^m` (eventually), `weightConst = 9`. -/
theorem weight_le_gen (nO nE nI : ℕ → ℕ)
    (hRuns : ∀ᶠ k : ℕ in atTop,
      ((nO k + nI k : ℕ) : ℝ) ≤ 60 * (2 : ℝ) ^ WidthPlan.m k * Real.sqrt (WidthPlan.m k))
    (hEv : ∀ᶠ k : ℕ in atTop,
      (nE k : ℝ) ≤ 2 * Real.sqrt (WidthPlan.m k) * Real.sqrt (WidthPlan.m k) * (2 : ℝ) ^ WidthPlan.m k) :
    ∀ᶠ k : ℕ in atTop,
    (WidthPlan.groups k : ℝ) * ((Design.bankCalls (nO k) (nE k) (nI k) (srcC k) (edgeC k) (dstC k)).map
      fun u => scale u / scale k).sum ≤
      ((Policy.poly k : ℕ) : ℝ) ^ (9 * (Policy.d k + 1)) * (2 : ℝ) ^ Policy.beta k := by
  filter_upwards [WidthPlan.eventually_f_pos, hRuns, hEv] with k hf hR hE
  have hred := weight_norm_gen k _ _ _ hf hR hE
  change (WidthPlan.groups k : ℝ) * wsum k (Design.bankCalls (nO k) (nE k) (nI k) (srcC k) (edgeC k) (dstC k)) ≤ _
  set P : ℝ := ((Policy.poly k : ℕ) : ℝ)
  have hP := poly_ge k
  have hP1 : (1 : ℝ) ≤ P := by linarith
  set B2 : ℝ := (2 : ℝ) ^ Policy.beta k
  have hB : (1 : ℝ) ≤ B2 := one_le_pow₀ (by norm_num)
  have hW0 : (0 : ℝ) < WidthPlan.W k := by exact_mod_cast WidthPlan.W_pos k
  set E := 8 * Policy.d k + 1 with hE
  have hTI : TI' k ≤ WidthPlan.W k * P ^ E * B2 := tree_sum_le k (lvlS k) (fun i hi => lvlS_le k i hi)
  have hTO : TO' k ≤ WidthPlan.W k * P ^ E * B2 := tree_sum_le k (lvlD k) (fun i hi => lvlD_le k i hi)
  have hFS : FS' k ≤ WidthPlan.W k * P ^ E * B2 := by
    unfold FS'
    have h1 := FV_real k
    have h2 := L_sqrt_le k
    have h0 : (0 : ℝ) ≤ CountingLabels.FV k := Nat.cast_nonneg _
    calc (CountingLabels.FV k : ℝ) * Real.sqrt (((2 * Policy.L k : ℕ) : ℝ) + 1)
        ≤ (WidthPlan.W k * P ^ (2 * Policy.d k) * B2) * P :=
          mul_le_mul h1 h2 (Real.sqrt_nonneg _) (by positivity)
      _ = WidthPlan.W k * P ^ (2 * Policy.d k + 1) * B2 := by ring
      _ ≤ _ := by
          have : P ^ (2 * Policy.d k + 1) ≤ P ^ E := pow_le_pow_right₀ hP1 (by omega)
          gcongr
  have hCH := aux_sqrt_le k
  have hsum : 60 / (WidthPlan.W k : ℝ) * (TI' k + TO' k + FS' k) ≤ 180 * P ^ E * B2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hW0]
    nlinarith
  have hPE : P ≤ P ^ E := by
    calc P = P ^ 1 := (pow_one P).symm
      _ ≤ P ^ E := pow_le_pow_right₀ hP1 (by omega)
  have hP4 : (256 : ℝ) ≤ P ^ 4 := by
    have := pow_le_pow_left₀ (by norm_num) hP 4
    norm_num at this; linarith
  have hPE0 : (0 : ℝ) ≤ P ^ E := by positivity
  calc (WidthPlan.groups k : ℝ) * wsum k (Design.bankCalls (nO k) (nE k) (nI k) (srcC k) (edgeC k) (dstC k))
      ≤ 180 * P ^ E * B2 + 2 * (P * B2) := by linarith
    _ ≤ 182 * P ^ E * B2 := by nlinarith
    _ ≤ P ^ 4 * P ^ E * B2 := by gcongr; linarith
    _ = P ^ (E + 4) * B2 := by ring
    _ ≤ P ^ (9 * (Policy.d k + 1)) * B2 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hP1 (by rw [hE]; omega)) (by positivity)

/-- **`Inputs.weight_le`** for the intended bank list (the three-pass counts), `weightConst = 9`. -/
theorem weight_le : ∀ᶠ k : ℕ in atTop,
    (WidthPlan.groups k : ℝ) * ((bankCalls k).map fun u => scale u / scale k).sum ≤
      ((Policy.poly k : ℕ) : ℝ) ^ (9 * (Policy.d k + 1)) * (2 : ℝ) ^ Policy.beta k :=
  weight_le_gen (fun k => nOut (WidthPlan.m k)) (fun k => nEv (WidthPlan.m k)) (fun k => nIn (WidthPlan.m k))
    (Eventually.of_forall fun k => runs_real _ (WidthPlan.m_pos k))
    (Eventually.of_forall fun k => events_real _)

end
end Cube.Counting


