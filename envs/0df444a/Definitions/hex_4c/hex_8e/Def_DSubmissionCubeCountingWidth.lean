-- Prove2me | Definitions.hex_4c.hex_8e.Def_DSubmissionCubeCountingWidth
-- name    : DSubmissionCubeCountingWidth
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T15:27:12.915457+00:00
-- url     : https://prove2.me/theorems/4c8e9753-f8a6-54cd-a05d-ad6b0f032746
-- title:
--   D module Submission.Cube.CountingWidth
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_58.hex_9a.Def_DSubmissionCubeCountingRuns
import Definitions.hex_af.hex_b1.Def_DSubmissionCubeEdgeRAMContracts
import Definitions.hex_c7.hex_68.Def_DSubmissionCubeWidthPlan
import Definitions.hex_e0.hex_6b.Def_DSubmissionMultiscaleInputsWidth
import Definitions.hex_43.hex_0d.Def_DSubmissionMultiscaleEndpointPlain2
import Definitions.hex_43.hex_20.Def_DSubmissionMultiscaleRectangleAction
import Definitions.hex_95.hex_19.Def_DSubmissionMultiscaleBoundaryExecFree

set_option autoImplicit false

/-! # The width field of `Cube.TopLevel.Inputs`

Every callback width of the cube stages is at most `f·2(a+1)`: tree nodes call at
`f·|axes|` with at most `2a` flagged aux axes (`Multiscale.InputsWidth.axes_flags_card`),
free endpoints at `f·2hs`, `f·2hd` with `hs, hd ≤ a`, the charged bundles at `f·2(a+1)`,
and the sentinels at most at `f·2(a+1)`. With `a + 1 ≤ Q` (`WidthPlan.aux_succ_le`) this
is the `width_le` field with `widthConst = 2`, for the bank list
`Design.bankCalls nOut nEv nIn srcCalls edgeCalls dstCalls` (any counts), with or without
an appended copy of the sentinels. (The generic lemmas follow
`Multiscale.InputsWidth.boundaryCallbacks_le`: credit to its authors.) -/

namespace Cube.Counting
open Finset Multiscale Multiscale.Shape
noncomputable section

section Generic
variable {S : Shape} (B : S.Banks) (m f t : ℕ)

theorem ingress_widths_le (src : ℕ) :
    ∀ u ∈ S.ingressCallbacks B m f t src, u ≤ f * (2 * (S.auxDim + 1)) := by
  intro u hu
  unfold Shape.ingressCallbacks at hu
  obtain ⟨i, -, hu⟩ := List.mem_flatMap.mp hu
  refine InputsWidth.treeCallbacks_le S f _ _ (fun e he => ?_) u hu
  have he' : e < (S.level B (Shape.srcOK S B) (i+1)).length := he
  rw [(S.ingressLevel_look B m i e he').2]
  exact InputsWidth.axes_flags_card S B m _ _ _ _

theorem egress_widths_le (dst : ℕ) :
    ∀ u ∈ S.egressCallbacks B m f t dst, u ≤ f * (2 * (S.auxDim + 1)) := by
  intro u hu
  unfold Shape.egressCallbacks at hu
  obtain ⟨i, -, hu⟩ := List.mem_flatMap.mp hu
  refine InputsWidth.treeCallbacks_le S f _ _ (fun e he => ?_) u hu
  have he' : e < (S.level B (Shape.dstOK S B) (S.d - 1 - i + 1)).length := he
  rw [(S.egressLevel_look B m _ e he').2]
  exact InputsWidth.axes_flags_card S B m _ _ _ _

theorem srcCalls_le : ∀ u ∈ EdgeRAM.srcCalls B m f t, u ≤ f * (2 * (S.auxDim + 1)) := by
  intro u hu
  unfold EdgeRAM.srcCalls at hu
  rcases List.mem_append.mp hu with hu | hu
  · exact ingress_widths_le B m f t 0 u hu
  · unfold EdgeRAM.srcEndCalls at hu
    obtain ⟨σ, hσ, hu⟩ := List.mem_flatMap.mp hu
    rw [(List.mem_replicate.mp hu).2]
    exact Nat.mul_le_mul_left _ (by have := S.hsOf_le B hσ; omega)

theorem dstCalls_le : ∀ u ∈ EdgeRAM.dstCalls B m f t, u ≤ f * (2 * (S.auxDim + 1)) := by
  intro u hu
  unfold EdgeRAM.dstCalls at hu
  rcases List.mem_append.mp hu with hu | hu
  · unfold EdgeRAM.dstEndCalls at hu
    obtain ⟨σ, -, hu⟩ := List.mem_flatMap.mp hu
    rw [(List.mem_replicate.mp hu).2]
    exact Nat.mul_le_mul_left _ (by have := S.hdOf_le σ; omega)
  · exact egress_widths_le B m f t 0 u hu

omit B in
theorem edgeCalls_le : ∀ u ∈ EdgeRAM.edgeCalls (S := S) m f, u ≤ f * (2 * (S.auxDim + 1)) := by
  intro u hu
  unfold EdgeRAM.edgeCalls at hu
  obtain ⟨_, -, hu⟩ := List.mem_flatMap.mp hu
  unfold EdgeRAM.chargedGroupCalls at hu
  rw [(List.mem_replicate.mp hu).2]

theorem sentinel_widths_le : ∀ u ∈ Shape.sentinelCallbacks B f, u ≤ f * (2 * (S.auxDim + 1)) := by
  intro u hu
  unfold Shape.sentinelCallbacks at hu
  simp only [List.mem_cons, List.mem_flatMap] at hu
  rcases hu with rfl | rfl | ⟨σ, hσ, hu⟩
  · exact Nat.zero_le _
  · exact le_rfl
  · simp only [List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl
    · exact Nat.mul_le_mul_left _ (by have := S.hsOf_le B hσ; omega)
    · exact Nat.mul_le_mul_left _ (by have := S.hdOf_le σ; omega)

/-- Every width of the bank list (any counts) is at most `f·2(a+1)`. -/
theorem bankCalls_le (nOut nEv nIn : ℕ) :
    ∀ u ∈ Design.bankCalls nOut nEv nIn (EdgeRAM.srcCalls B m f t) (EdgeRAM.edgeCalls (S := S) m f)
      (EdgeRAM.dstCalls B m f t), u ≤ f * (2 * (S.auxDim + 1)) := by
  intro u hu
  rcases mem_bankCalls hu with hu | hu | hu
  · exact srcCalls_le B m f t u hu
  · exact edgeCalls_le m f u hu
  · exact dstCalls_le B m f t u hu

end Generic

/-! ## The concrete bank list -/

open Cube.WidthPlan (shape banks)

/-- The stage call lists at width `k`. -/
def srcC (k : ℕ) : List ℕ := EdgeRAM.srcCalls (banks k) (WidthPlan.m k) (WidthPlan.f k) (WidthPlan.t k)
def edgeC (k : ℕ) : List ℕ := EdgeRAM.edgeCalls (S := shape k) (WidthPlan.m k) (WidthPlan.f k)
def dstC (k : ℕ) : List ℕ := EdgeRAM.dstCalls (banks k) (WidthPlan.m k) (WidthPlan.f k) (WidthPlan.t k)
def sentC (k : ℕ) : List ℕ := Shape.sentinelCallbacks (banks k) (WidthPlan.f k)

/-- **The intended bank call list** at width `k`. -/
def bankCalls (k : ℕ) : List ℕ :=
  Design.bankCalls (nOut (WidthPlan.m k)) (nEv (WidthPlan.m k)) (nIn (WidthPlan.m k)) (srcC k) (edgeC k) (dstC k)

theorem two_aux_le (k : ℕ) : WidthPlan.f k * (2 * ((shape k).auxDim + 1)) ≤ 2 * Policy.Q k * WidthPlan.f k := by
  have h2 := WidthPlan.aux_succ_le k
  unfold WidthPlan.a at h2
  calc WidthPlan.f k * (2 * ((shape k).auxDim + 1)) ≤ WidthPlan.f k * (2 * Policy.Q k) :=
        Nat.mul_le_mul_left _ (by omega)
    _ = 2 * Policy.Q k * WidthPlan.f k := by ring

/-- **`width_le`** (constant `2`), for any run and event counts. -/
theorem width_le_gen (k nO nE nI : ℕ) :
    ∀ u ∈ Design.bankCalls nO nE nI (srcC k) (edgeC k) (dstC k) ++ sentC k,
      u ≤ 2 * Policy.Q k * WidthPlan.f k := by
  intro u hu
  refine le_trans ?_ (two_aux_le k)
  rcases List.mem_append.mp hu with hu | hu
  · exact bankCalls_le _ _ _ _ nO nE nI u hu
  · exact sentinel_widths_le _ _ u hu

/-- **`Inputs.width_le`** for the intended bank list, `widthConst = 2`. -/
theorem width_le : ∀ᶠ k : ℕ in Filter.atTop, ∀ u ∈ bankCalls k, u ≤ 2 * Policy.Q k * WidthPlan.f k :=
  Filter.Eventually.of_forall fun k u hu =>
    width_le_gen k _ _ _ u (List.mem_append_left _ hu)

/-- The same with the sentinels appended once. -/
theorem width_le_sent : ∀ᶠ k : ℕ in Filter.atTop,
    ∀ u ∈ bankCalls k ++ sentC k, u ≤ 2 * Policy.Q k * WidthPlan.f k :=
  Filter.Eventually.of_forall fun k u hu => width_le_gen k _ _ _ u hu

end
end Cube.Counting


