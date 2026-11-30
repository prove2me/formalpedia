-- Prove2me | Definitions.hex_8a.hex_62.Def_SourceProof_404c71e500ab746cc7a9804a
-- name    : SourceProof_404c71e500ab746cc7a9804a
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T02:42:10.736629+00:00
-- url     : https://prove2.me/theorems/8a628105-06df-4bd8-adfe-b9487f1b8379
-- title:
--   Source proof: ae mem all vector Regularity Set
-- statement:
--   This module preserves the source proof of ae mem all vector Regularity Set in the Cadlag Modification Banach development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/Quasimartingale/CadlagModificationBanach.lean#L299-L312

import Definitions.hex_01.hex_9c.Def_BrownianMotion_StochasticIntegral_Quasimartingale_CadlagModificationBanach_F001
import Definitions.hex_58.hex_d3.Def_SourceProof_0cac936fb31b4f93b7bfa6c5
import Definitions.hex_f1.hex_4f.Def_SourceProof_2fee4b6028f65d9160d58347
import Definitions.hex_3f.hex_fa.Def_SourceProof_369d2acfc62fbfcad945b31a
import Definitions.hex_bd.hex_b2.Def_SourceProof_48e4909edeca8f6676b4b0d8
import Definitions.hex_03.hex_a7.Def_SourceProof_6fec7ccbccda708ff753e918
import Definitions.hex_59.hex_a8.Def_SourceProof_754ddc94cf4858bb28e7c896

/-
Copyright (c) 2026 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-! # Càdlàg modification of martingales with values in a Banach space

We extend the construction of the càdlàg modification of a real quasimartingale (see the file
`BrownianMotion.StochasticIntegral.Quasimartingale.CadlagModification`) to martingales with values
in a Banach space `E`, which is not assumed to be separable.

## Main definitions

* `rightContModif X`: the right-continuous modification of `X`. It is strongly adapted if
  the filtration is right-continuous.
* `cadlagModif X`: the càdlàg modification of `X`. It is strongly adapted if the filtration
  is right-continuous and complete.

Those two processes are `rightContModifOf R X` and `cadlagModifOf R X` for the regularity family
`R = vectorRegularitySet (regularityTimes ι) X` (see `isRegularityFamily_vectorRegularitySet`).
The properties of the modifications which do not depend on the way the regularity family is built
are proved in the file `CadlagModification`.

## Main statements

* `isCadlag_cadlagModif`: the paths of `cadlagModif X` are càdlàg.
* `Martingale.rightContModif_ae_eq`, `Martingale.cadlagModif_ae_eq`: for a martingale
  `X` with respect to a right-continuous filtration, these processes are modifications of `X`.
* `Martingale.exists_isCadlag_modification`: a martingale with values in a Banach space, with
  respect to a right-continuous and complete filtration, has a modification which is a martingale
  with càdlàg paths.

-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Topology

section Pathwise

variable {α E : Type*} [NormedAddCommGroup E]

end Pathwise

namespace ProbabilityTheory

variable {ι Ω E : Type*} [LinearOrder ι] [NormedAddCommGroup E]
  {mΩ : MeasurableSpace Ω} {𝓕 : Filtration ι mΩ} {μ : Measure Ω}
  {X : ι → Ω → E} {T : Set ι}

section TotallyBounded

variable [NormedSpace ℝ E] [CompleteSpace E]

variable [OrderBot ι]

end TotallyBounded

section RegularitySet

section OrderBot

variable [NormedSpace ℝ E] [CompleteSpace E] [OrderBot ι]

theorem _root_.Prove2MeSourceProof.h_404c71e500ab746cc7a9804a [IsFiniteMeasure μ] (hX : Martingale X 𝓕 μ)
    {T' : Set ι} (hT : T.Countable) (hT' : T'.Countable) :
    ∀ᵐ ω ∂μ, ∀ d ∈ T', ω ∈ vectorRegularitySet T X d := by
  have h1 : ∀ᵐ ω ∂μ, ∀ e ∈ ProbabilityTheory.denseValues T X, ∀ d ∈ T',
      ω ∈ ProbabilityTheory.regularitySet T (fun t ω ↦ ‖X t ω - e‖) d := by
    rw [ae_ball_iff _root_.Prove2MeSourceProof.h_6fec7ccbccda708ff753e918]
    exact fun e _ ↦ _root_.Prove2MeSourceProof.h_0cac936fb31b4f93b7bfa6c5
      (_root_.Prove2MeSourceProof.h_754ddc94cf4858bb28e7c896 (hX := ((_root_.Prove2MeSourceProof.h_48e4909edeca8f6676b4b0d8 (hX := hX)) e))) hT hT'
  have h2 : ∀ᵐ ω ∂μ, ∀ d ∈ T', TotallyBounded ((X · ω) '' (T ∩ Set.Iic d)) := by
    rw [ae_ball_iff hT']
    exact fun d _ ↦ _root_.Prove2MeSourceProof.h_369d2acfc62fbfcad945b31a hX hT d
  filter_upwards [h1, h2] with ω hω1 hω2 d hd
  exact ⟨_root_.Prove2MeSourceProof.h_2fee4b6028f65d9160d58347 hT
    fun t _ ↦ (hX.stronglyAdapted t).isSeparable_range, fun e he ↦ hω1 e he d hd, hω2 d hd⟩
end OrderBot

variable [TopologicalSpace ι]

section Limits

variable [CompleteSpace E] [OrderTopology ι] {x d : ι} {ω : Ω}

end Limits

end RegularitySet

/-! ## Right-continuous and càdlàg modifications

The modifications are the processes `rightContModifOf` and `cadlagModifOf` for the regularity family
`vectorRegularitySet (regularityTimes ι) X`. For a martingale `X` with values in a Banach space,
* `rightContModif X` is right-continuous, and has left limits almost everywhere
* `cadlagModif X` is càdlàg
* if the filtration is right-continuous, then `rightContModif X` is strongly adapted and both
  processes are modifications of `X`
* if the filtration is right-continuous and complete, then `cadlagModif X` is strongly
  adapted, hence a martingale.

-/

section Modification

variable [TopologicalSpace ι] [OrderTopology ι] [SecondCountableTopology ι]

variable [CompleteSpace E]

variable [NormedSpace ℝ E] [OrderBot ι] [IsFiniteMeasure μ]

end Modification

end ProbabilityTheory


