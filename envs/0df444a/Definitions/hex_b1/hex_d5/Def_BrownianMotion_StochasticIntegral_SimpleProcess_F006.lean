-- Prove2me | Definitions.hex_b1.hex_d5.Def_BrownianMotion_StochasticIntegral_SimpleProcess_F006
-- name    : BrownianMotion_StochasticIntegral_SimpleProcess_F006
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T01:51:00.394369+00:00
-- url     : https://prove2.me/theorems/b1d5914d-b764-5b52-a678-095c75414246
-- title:
--   BrownianMotion definitions: Simple Process
-- statement:
--   This module preserves the definitions and supporting declarations in the Simple Process development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/SimpleProcess.lean#L530-L577

import Definitions.hex_0c.hex_c7.Def_BrownianMotion_StochasticIntegral_SimpleProcess_F004
import Definitions.hex_6f.hex_e5.Def_SourceProof_3f408d595169e6350b162344
import Definitions.hex_46.hex_0f.Def_SourceProof_6414332d9f3cce9d29758b34
import Definitions.hex_17.hex_9f.Def_SourceProof_8fee8203d597b143acbe1f38
import Definitions.hex_79.hex_fd.Def_SourceProof_c064c82fb857ec6621e0d630
import Definitions.hex_b2.hex_d9.Def_SourceProof_d482f0a7f16bb6d144823e89

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne, Thomas Zhu
-/

/-! # Simple processes and elementary stochastic integral

## Main definitions

- `ElementaryPredictableSet`: the type of elementary predictable sets
- `SimpleProcess`: the type of simple processes, as a Module over ℝ
- `SimpleProcess.toFun`: simple process interpreted as a stochastic process, with a CoeFun instance
- `SimpleProcess.integral`: elementary stochastic integral
- `SimpleProcess.isPredictable`: simple processes are predictable

## Implementation notes

`SimpleProcess` consists of a value function as a `Finsupp`: `value : ι × ι →₀ Ω → E` and a
value at ⊥: `valueBot : Ω → E`. This allows the definition of operations like addition to be
defined naturally.

However, this makes the function `SimpleProcess.toFun` non-injective, so `SimpleProcess` is not
`FunLike`. In other words, two distinct elements `X Y : SimpleProcess E 𝓕` may produce the same
function `(⇑X : ι → Ω → E) = (⇑Y : ι → Ω → E)`.

There are subtleties that are caused by this: for example, by a nonnegative simple
process, we mean `X : SimpleProcess E 𝓕` with `0 ≤ X.valueBot` and `0 ≤ X.value`, which is not the
same as `0 ≤ (⇑X : ι → Ω → E)`.

Similarly, `ElementaryPredictableSet` is a data type that has a coercion to `Set (ι × Ω)`, but
this coercion is not injective, so it is not `SetLike`. This makes it easy to define the indicator
function of an elementary predictable set as a simple process by mapping respective datas
(which is why it also requires disjoint unions).

## TODO

- Generalize instance variables.
-/

@[expose] public section

open MeasureTheory Finset Filter ContinuousLinearMap
open scoped ENNReal Topology

noncomputable section

namespace ProbabilityTheory

variable {ι Ω E : Type*} [LinearOrder ι] [OrderBot ι] {mΩ : MeasurableSpace Ω}
variable [NormedAddCommGroup E] [mE : MeasurableSpace E]
-- Note: separable space is needed for `ContinuousAdd.measurableMul₂` (which has the wrong name)
variable [NormedSpace ℝ E] [BorelSpace E] [SecondCountableTopology E]
variable {𝓕 : Filtration ι mΩ}

attribute [local measurability]
  measurableSet_predictable_singleton_bot_prod
  measurableSet_predictable_Ioi_prod
  measurableSet_predictable_Ioc_prod

namespace ElementaryPredictableSet

                                                                

end ElementaryPredictableSet

namespace SimpleProcess

                                        

-- todo: replace the condition on W by IsPredictable

section Module

-- TODO: Mathlib's Finset.measurable_prod is wrong because it is currently an exact duplicate of
-- Finset.measurable_fun_sum; we want the following version instead.

end Module

section ToFun

end ToFun

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

section Integral

variable {B : E →L[ℝ] F →L[ℝ] G}

-- @[simp] lemma integral_top (V : SimpleProcess E 𝓕) (X : ι → Ω → F) (ω : Ω) :
--     integral B V X ⊤ ω = V.value.sum fun p v ↦ B (v ω) (X p.2 ω - X p.1 ω) := by simp [integral]

end Integral

section Assoc

section Bilin

section map₂

variable [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
variable [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]

/-- Application of a bounded bilinear map pointwise to two simple processes. -/
@[simps] def map₂ (B : E →L[ℝ] F →L[ℝ] G) (V : SimpleProcess E 𝓕) (W : SimpleProcess F 𝓕) :
    SimpleProcess G 𝓕 where
  valueBot := fun ω ↦ B (V.valueBot ω) (W.valueBot ω)
  value := V.value.sum fun p v ↦ W.value.sum fun q w ↦
    Finsupp.single (p.1 ⊔ q.1, p.2 ⊓ q.2)
      (if q.1 ≤ p.2 ∧ p.1 ≤ q.2 then (fun ω ↦ B (v ω) (w ω)) else 0)
  le_of_mem_support_value := by
    intro p' hp'
    obtain ⟨p, hp, h⟩ := mem_biUnion.1 (Finsupp.support_sum hp')
    obtain ⟨q, hq, h⟩ := mem_biUnion.1 (Finsupp.support_sum h)
    split_ifs at h with h_le
    · simpa [(Finsupp.mem_support_single _ _ _).1 h] using
        ⟨⟨V.le_of_mem_support_value p hp, h_le.1⟩, ⟨h_le.2, W.le_of_mem_support_value q hq⟩⟩
    · simp at h
  bounded_valueBot := by
    refine ⟨‖B‖ * V.valueBotBound * W.valueBotBound, fun ω ↦ ?_⟩
    grw [B.le_opNorm₂, (_root_.Prove2MeSourceProof.h_3f408d595169e6350b162344 (V := V)), (_root_.Prove2MeSourceProof.h_3f408d595169e6350b162344 (V := W))]
    exact mul_nonneg B.opNorm_nonneg (_root_.Prove2MeSourceProof.h_6414332d9f3cce9d29758b34 (V := V))
  bounded_value := by
    refine ⟨#V.value.support • #W.value.support • (‖B‖ * V.valueBound * W.valueBound),
      fun p _ ω ↦ ?_⟩
    simp only [Finsupp.sum, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply]
    grw [norm_sum_le, Finset.sum_le_card_nsmul]
    intro p hp
    grw [norm_sum_le, Finset.sum_le_card_nsmul]
    intro q hq
    split_ifs
    · dsimp
      grw [B.le_opNorm₂, (_root_.Prove2MeSourceProof.h_8fee8203d597b143acbe1f38 (V := V)), (_root_.Prove2MeSourceProof.h_8fee8203d597b143acbe1f38 (V := W))]
      exact mul_nonneg B.opNorm_nonneg (_root_.Prove2MeSourceProof.h_d482f0a7f16bb6d144823e89 (V := V))
    all_goals
      simpa using mul_nonneg (mul_nonneg B.opNorm_nonneg (_root_.Prove2MeSourceProof.h_d482f0a7f16bb6d144823e89 (V := V))) (_root_.Prove2MeSourceProof.h_d482f0a7f16bb6d144823e89 (V := W))
  measurable_valueBot := by
    exact (show Continuous fun (v, w) ↦ B v w by fun_prop).measurable.comp
      (V.measurable_valueBot.prodMk (W.measurable_valueBot))
  measurable_value' := by
    simp only [Finsupp.sum_apply]
    refine fun p' hp' ↦ Finset.measurable_sum' _ fun p hp ↦ Finset.measurable_sum' _ fun q hq ↦ ?_
    simp_rw [Finsupp.single_apply]
    split_ifs with h h_le
    · have hV : Measurable[𝓕 p'.1] (V.value p) :=
        ((_root_.Prove2MeSourceProof.h_c064c82fb857ec6621e0d630 (V := V)) p).mono (𝓕.mono (by simp [← h])) le_rfl
      have hW : Measurable[𝓕 p'.1] (W.value q) :=
        ((_root_.Prove2MeSourceProof.h_c064c82fb857ec6621e0d630 (V := W)) q).mono (𝓕.mono (by simp [← h])) le_rfl
      exact (show Continuous fun (v, w) ↦ B v w by fun_prop).measurable.comp (hV.prodMk hW)
    · exact measurable_const
    · exact measurable_const
-- Analogous to LinearMap.finsupp_sum_apply and AddMonoidHom.finsuppSum_apply:

end map₂

variable [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F]
variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
variable {I : Type*} [NormedAddCommGroup I] [NormedSpace ℝ I]
variable {J : Type*} [NormedAddCommGroup J] [NormedSpace ℝ J]
variable [MeasurableSpace J] [BorelSpace J] [SecondCountableTopology J]

end Bilin

section Comp

variable [SecondCountableTopology (F →L[ℝ] G)]
variable [SecondCountableTopology (E →L[ℝ] F)]
variable [SecondCountableTopology (E →L[ℝ] G)]
omit mE [SecondCountableTopology E]

end Comp

section SMul

-- TODO: cor:elemStochIntegral_assoc_real_bilin and lem:elemStochIntegral_assoc

end SMul

end Assoc

end SimpleProcess

section Indicator

namespace ElementaryPredictableSet

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
variable {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]

open scoped SimpleProcess

end ElementaryPredictableSet

end Indicator

section Predictable

namespace ElementaryPredictableSet

end ElementaryPredictableSet

namespace SimpleProcess

end SimpleProcess

end Predictable

end ProbabilityTheory


