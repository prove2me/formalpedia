-- Prove2me | Definitions.hex_eb.hex_e9.Def_SourceProof_05dbb66cfd385d588dd75c6f
-- name    : SourceProof_05dbb66cfd385d588dd75c6f
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T02:05:18.725879+00:00
-- url     : https://prove2.me/theorems/ebe9403d-d559-5fbc-a2e6-7e70972bb808
-- title:
--   Source proof: strongly Adapted cadlag Modif Of
-- statement:
--   This module preserves the source proof of strongly Adapted cadlag Modif Of in the Cadlag Modification development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/Quasimartingale/CadlagModification.lean#L1215-L1223

import Definitions.hex_18.hex_8b.Def_BrownianMotion_StochasticIntegral_Predictable_F002
import Definitions.hex_7f.hex_7c.Def_BrownianMotion_StochasticIntegral_Quasimartingale_CadlagModification_F005
import Definitions.hex_41.hex_5f.Def_SourceProof_9329968a13bb7e8fa5c6de31

/-
Copyright (c) 2026 Kexing Ying. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kexing Ying, Rohit Manokaran, Rémy Degenne
-/

/-! # Cadlag modification of quasimartingales

We build right-continuous and càdlàg modifications of real quasimartingales.

The construction is done in two steps. First, for a process `X` and an antitone family of events
`R d` on which the paths of `X` along a countable dense set of times have left and right limits
before `d` (`IsRegularityFamily`), we define processes `rightContModifOf R X` and
`cadlagModifOf R X` from the right limits of `X`, and we prove their regularity and measurability
properties. That part applies to processes with values in a normed group.
Then, for a real quasimartingale `X`, the events `regularitySet T X d`, defined with the upcrossings
of `X`, are almost sure and give the modifications `rightContModifReal X` and `cadlagModifReal X`.

See the file `CadlagModificationBanach` for martingales with values in a Banach space. -/

@[expose] public section

open MeasureTheory Finset Filter
open scoped ENNReal Topology MeasureTheory ProbabilityTheory.SimpleProcess

section UniformIntegrableAux

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

end UniformIntegrableAux

namespace ProbabilityTheory

variable {ι Ω : Type*} [LinearOrder ι]
  {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ι mΩ} {μ : Measure Ω}

section RegularitySet

variable {X : ι → Ω → ℝ}

section OrderBot

variable [OrderBot ι]

end OrderBot

variable [TopologicalSpace ι] [OrderTopology ι]

end RegularitySet

/-! ### Regularity families

A regularity family for a process `X` along a set of times `T` is an antitone family of events
`R d` such that on `R d`, the path of `X` along `T` has left and right limits at all times
before `d`. The main example is `regularitySet T X` for a real process `X`.

From such a family we define the events `regularitySetRight T R d`, on which the paths are regular
up to a time slightly after `d`. These are the events used to define the modifications of `X`. -/

section RegularityFamily

variable [TopologicalSpace ι] {T : Set ι} {R : ι → Set Ω} {d : ι} {ω : Ω}

variable [OrderTopology ι]

variable {E : Type*} [TopologicalSpace E] {X : ι → Ω → E}

namespace IsRegularityFamily

variable (hR : IsRegularityFamily T X R) {y : ι}
include hR

end IsRegularityFamily

end RegularityFamily

variable [TopologicalSpace ι] [OrderTopology ι]

/-! ### Pathwise regularization

For a fixed path `h : ι → F` admitting one-sided limits along a dense set `T`, the right-limit
regularization `r` is right-continuous and inherits the left limits of `h`.

The regularization `r y` is the limit of `h` along `T` from the right of `y`, unless `y` is
isolated on the right, in which case `r y = h y` (hypothesis `hr'`) and we need `y ∈ T`. -/

section PathRegularization

variable {F : Type*} [TopologicalSpace F] [RegularSpace F] {T : Set ι} {h r : ι → F} {x : ι}

end PathRegularization

/-! ### Uncountable sets accumulate from the right -/

section Accumulation

end Accumulation

open Function

section RealRegularity

variable {X : ι → Ω → ℝ} {T : Set ι}

variable [OrderBot ι]

end RealRegularity

/-! ## Times used to define the modifications -/

section RegularityTimes

end RegularityTimes

/-! ## Modifications defined from a regularity family

Let `X` be a process with values in a normed group and let `R` be a regularity family for `X`
along `regularityTimes ι`. We define two processes from the right limits of `X` along
`regularityTimes ι`.

`rightContModifOf R X` has the following properties:
* it is right-continuous, and has left limits at `t` on `regularitySetRight (regularityTimes ι) R t`
* if the filtration is right-continuous and the sets `R d` are `𝓕 d`-measurable, then it is
  strongly adapted.

`cadlagModifOf R X` has the following properties:
* it is càdlàg
* if the filtration is right-continuous and complete, the sets `R d` are `𝓕 d`-measurable and
  almost sure, then it is strongly adapted.

If the events `R d` are almost sure, the two processes are indistinguishable and are equal to
`X t` almost surely
* at all times `t` which are isolated on the right
* at all times `t` at which `X` is right-continuous in probability
* at all times if `X` is a martingale with respect to a right-continuous filtration.

These constructions are used for real quasimartingales below, with `R = regularitySet _ X`, and
for martingales with values in a Banach space. -/

section Measurability

variable {E : Type*} [NormedAddCommGroup E] {X : ι → Ω → E} {T : Set ι}

end Measurability

section RightContModifOf

variable [SecondCountableTopology ι] {E : Type*} [NormedAddCommGroup E] {X : ι → Ω → E}
  {R : ι → Set Ω}

section Pathwise

variable (hR : IsRegularityFamily (regularityTimes ι) X R)
include hR

end Pathwise

section AlmostSure

variable (hRae : ∀ᵐ ω ∂μ, ∀ t, ω ∈ regularitySetRight (regularityTimes ι) R t)
include hRae

end AlmostSure

end RightContModifOf

section CadlagModifOf

variable [SecondCountableTopology ι] {E : Type*} [NormedAddCommGroup E] {X : ι → Ω → E}
  {R : ι → Set Ω}

variable (hR : IsRegularityFamily (regularityTimes ι) X R)
include hR

theorem _root_.Prove2MeSourceProof.h_05dbb66cfd385d588dd75c6f [𝓕.IsRightContinuous] [𝓕.IsComplete μ]
    (hX : StronglyAdapted 𝓕 X) (hRm : ∀ d, MeasurableSet[𝓕 d] (R d))
    (hRae : ∀ᵐ ω ∂μ, ∀ t, ω ∈ regularitySetRight (regularityTimes ι) R t) :
    StronglyAdapted 𝓕 (cadlagModifOf R X) := by
  refine fun i ↦ StronglyMeasurable.ite ?_ (_root_.Prove2MeSourceProof.h_9329968a13bb7e8fa5c6de31 hR hX hRm i)
    stronglyMeasurable_const
  rw [← MeasurableSet.compl_iff]
  refine MeasureTheory.Filtration.IsComplete.measurableSet_of_null ?_ i (μ := μ)
  rwa [ae_iff] at hRae
end CadlagModifOf

/-! ## Right-continuous modification of a quasimartingale

For a real quasimartingale `X` we define a process `rightContModifReal X` with the following
properties:
* `rightContModifReal X` is right-continuous
* `rightContModifReal X` has left limits almost everywhere
* for all `t` outside a countable set, `rightContModifReal X t =ᵐ[μ] X t`
* if `t` is isolated on the right (for example if `t` is a maximal element of `ι` or has a
  successor), then `rightContModifReal X t =ᵐ[μ] X t`
* if `X` is right-continuous in probability, then `rightContModifReal X` is a modification of `X`.
* if the filtration is right-continuous, then `rightContModifReal X` is adapted.

Note that if `X` is not right-continuous in probability, we can still obtain a modification by
changing the value of `rightContModifReal X` on a countable set of times, with the drawback that the
right-continuity then holds only outside that countable set.

-/

section RightContModif

variable [SecondCountableTopology ι] {X : ι → Ω → ℝ}

variable [OrderBot ι]

variable [IsFiniteMeasure μ]

end RightContModif

/-! ## Càdlàg modification of a quasimartingale

For a real quasimartingale `X` we define a process `cadlagModifReal X` with the following
properties:
* `cadlagModifReal X` is càdlàg
* for all `t` outside a countable set, `cadlagModifReal X t =ᵐ[μ] X t`
* if `t` is isolated on the right (for example if `t` is a maximal element of `ι` or has a
  successor), then `cadlagModifReal X t =ᵐ[μ] X t`
* if `X` is right-continuous in probability, then `cadlagModifReal X` is a modification of `X`.
* if the filtration is right-continuous and complete, then `cadlagModifReal X` is adapted.

TODO: if `t ↦ μ[X t]` is right-continuous (in particular if `X` is a martingale),
then `cadlagModifReal X` is a modification of `X` without the assumption that `X`
is right-continuous in probability.

-/

section CadlagModif

variable [SecondCountableTopology ι] {X : ι → Ω → ℝ}

variable [OrderBot ι]

variable [IsFiniteMeasure μ]

end CadlagModif

section Modification

variable [SecondCountableTopology ι] [OrderBot ι] [IsFiniteMeasure μ] {X : ι → Ω → ℝ}

end Modification

end ProbabilityTheory


