-- Prove2me | Definitions.hex_9f.hex_a1.Def_BrownianMotion_P2MCompat_Mathlib_Probability_Process_LimitProcess_F004
-- name    : BrownianMotion_P2MCompat_Mathlib_Probability_Process_LimitProcess_F004
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T01:59:16.460477+00:00
-- url     : https://prove2.me/theorems/9fa1fec8-de67-42b6-aeb0-c37a5b3de07d
-- title:
--   BrownianMotion definitions: Limit Process
-- statement:
--   This module preserves the definitions and supporting declarations in the Limit Process development. The pinned source is adapted to the target Mathlib revision; the compatibility transformation is recorded separately.
-- source:
--   https://github.com/leanprover-community/mathlib4/blob/6135ffb78e8bcd3fcc8ec02f3f82ea0b0737358b/Mathlib/Probability/Process/LimitProcess.lean#L244-L291

import Definitions.hex_d1.hex_68.Def_BrownianMotion_P2MCompat_Mathlib_Probability_Process_LimitProcess_F003
import Definitions.hex_9f.hex_13.Def_SourceProof_02b54ac79073d0cb3fa84f13
import Definitions.hex_5e.hex_f1.Def_SourceProof_0a5c358aad7c459392cb631c
import Definitions.hex_c7.hex_0f.Def_SourceProof_58fc91ca6bf8dcdbb0b8c61b
import Definitions.hex_56.hex_48.Def_SourceProof_8d3e27ccb2188590b6f88ea0
import Definitions.hex_fc.hex_af.Def_SourceProof_c5470a3ef789345f51eb3333
import Definitions.hex_a8.hex_90.Def_SourceProof_e2a98a63ecea76237982f3db

/-
Copyright (c) 2026 Etienne Marion. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Etienne Marion, Kexing Ying, Rémy Degenne
-/

/-!

# Limit of a stochastic process

Under certain assumptions, classical familes of processes such as martingales converge as time
goes to infinity, and several important properties of the process can be inferred from this limit,
so that it is useful to be able to refer to this limit via a definition.
This file thus provides a definition `𝓕.limitProcess X P`, which is the limit of the process `X`
under the measure `P` with an ambient filtration `𝓕`. This is defined for any `X : ι → Ω → E`,
but of course it only makes sense if `X` converges. Moreover, in concrete use cases, `X` will
be strongly adapted to the filtration `𝓕`, so that the limit will be `⨆ t, 𝓕 t`-strongly measurable.
Therefore we define `𝓕.limitProcess X P` to be a `⨆ t, 𝓕 t`-strongly measurable almost everywhere
limit if it exists, and `0` otherwise.

This definition is for example used to phrase the a.e. martingale convergence theorem
`Submartingale.ae_tendsto_limitProcess` where an L¹-bounded submartingale `X` adapted to `𝓕`
converges to `limitProcess X 𝓕 P` `P`-almost everywhere.

In this file we provide the definition and prove basic preservation properties of the limit
under continuous maps.

Because several properties often rely on the fact that the limit exists, we also define a predicate
`HasLimitProcess X 𝓕 P` which states that `X` does converge `P`-almost surely towards a
`⨆ t, 𝓕 t`-strongly measurable function.

-/

public section

open MeasureTheory Filter
open scoped Topology ENNReal NNReal

namespace MeasureTheory.Filtration

variable {ι Ω E F G : Type*} [Preorder ι] {mΩ : MeasurableSpace Ω} [TopologicalSpace E]
  [TopologicalSpace F] [TopologicalSpace G] {P : Measure Ω} {𝓕 : Filtration ι mΩ}
  {X Y : ι → Ω → E} {Z : ι → Ω → F} {g : Ω → E}

section HasLimitProcess

/-! ### `HasLimitProcess` predicate -/

end HasLimitProcess

section limitProcess

/-! ### The limit of a process -/

section Def

variable [Zero E]

end Def

section Preserved

variable [IsDirectedOrder ι] [Nonempty ι]

section Basic

variable [T2Space E] [Zero E]

end Basic

section Maps

variable {F G : Type*} [Zero F] [TopologicalSpace F] [Zero G] [TopologicalSpace G]

variable [T2Space E] [T2Space F]

@[to_fun limitProcess_fun_vadd]
lemma HasLimitProcess.limitProcess_vadd [Zero E] {G : Type*} [VAdd G E]
    [ContinuousConstVAdd G E] (c : G) (hX : HasLimitProcess X 𝓕 P) :
    𝓕.limitProcess (c +ᵥ X) P =ᵐ[P] c +ᵥ 𝓕.limitProcess X P :=
  hX.limitProcess_comp (continuous_const_vadd c)
@[to_fun limitProcess_fun_smul]
lemma limitProcess_smul [Zero E] {G : Type*} [GroupWithZero G] [MulActionWithZero G E]
    [ContinuousConstSMul G E] (X : ι → Ω → E) (c : G) :
    𝓕.limitProcess (c • X) P =ᵐ[P] c • 𝓕.limitProcess X P := by
  obtain rfl | hc := eq_or_ne c 0
  · simp [_root_.Prove2MeSourceProof.h_c5470a3ef789345f51eb3333]
  nth_rw 2 [_root_.Prove2MeSourceProof.h_8d3e27ccb2188590b6f88ea0]
  split_ifs with h
  · apply _root_.Prove2MeSourceProof.h_0a5c358aad7c459392cb631c (h.choose_spec.1.const_smul c)
    filter_upwards [h.choose_spec.2] with ω h1 using h1.const_smul c
  rw [_root_.Prove2MeSourceProof.h_8d3e27ccb2188590b6f88ea0, dif_neg ((_root_.Prove2MeSourceProof.h_58fc91ca6bf8dcdbb0b8c61b hc).not.2 h)]
  simp
@[to_fun limitProcess_fun_neg]
lemma limitProcess_neg [AddGroup E] [ContinuousNeg E] (X : ι → Ω → E) :
    𝓕.limitProcess (-X) P =ᵐ[P] -𝓕.limitProcess X P := by
  nth_rw 2 [_root_.Prove2MeSourceProof.h_8d3e27ccb2188590b6f88ea0]
  split_ifs with h
  · apply _root_.Prove2MeSourceProof.h_0a5c358aad7c459392cb631c h.choose_spec.1.neg
    filter_upwards [h.choose_spec.2] with ω h1 using h1.neg
  rw [_root_.Prove2MeSourceProof.h_8d3e27ccb2188590b6f88ea0, dif_neg]
  · simp
  contrapose h
  obtain ⟨g, hg1, hg2⟩ := h
  refine ⟨-g, hg1.neg, ?_⟩
  filter_upwards [hg2] with ω h1
  simpa using h1.neg
@[to_fun (attr := to_additive) limitProcess_fun_mul]
lemma limitProcess_mul [Zero E] [Mul E] [ContinuousMul E]
    (hX : HasLimitProcess X 𝓕 P) (hY : HasLimitProcess Y 𝓕 P) :
    𝓕.limitProcess (X * Y) P =ᵐ[P] 𝓕.limitProcess X P * 𝓕.limitProcess Y P :=
  (_root_.Prove2MeSourceProof.h_02b54ac79073d0cb3fa84f13 (hX := hX)) continuous_mul hY
@[to_fun limitProcess_fun_div']
lemma limitProcess_div' [Zero E] [Div E] [ContinuousDiv E]
    (hX : HasLimitProcess X 𝓕 P) (hY : HasLimitProcess Y 𝓕 P) :
    𝓕.limitProcess (X / Y) P =ᵐ[P] 𝓕.limitProcess X P / 𝓕.limitProcess Y P :=
  (_root_.Prove2MeSourceProof.h_02b54ac79073d0cb3fa84f13 (hX := hX)) continuous_div' hY
attribute [to_additive limitProcess_sub] limitProcess_div'
attribute [to_additive limitProcess_fun_sub] limitProcess_fun_div'
end Maps

end Preserved

end limitProcess

end MeasureTheory.Filtration


