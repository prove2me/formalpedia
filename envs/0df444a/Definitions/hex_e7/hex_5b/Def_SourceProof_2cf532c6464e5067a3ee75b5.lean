-- Prove2me | Definitions.hex_e7.hex_5b.Def_SourceProof_2cf532c6464e5067a3ee75b5
-- name    : SourceProof_2cf532c6464e5067a3ee75b5
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T01:59:30.358255+00:00
-- url     : https://prove2.me/theorems/e75b028a-1361-5c7d-9609-cdc96ea726ee
-- title:
--   Source proof: right limit of mem vector Regularity Set
-- statement:
--   This module preserves the source proof of right limit of mem vector Regularity Set in the Cadlag Modification Banach development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/Quasimartingale/CadlagModificationBanach.lean#L334-L342

import Definitions.hex_69.hex_cb.Def_SourceProof_06ddfe43e33265311280f248
import Definitions.hex_49.hex_e1.Def_SourceProof_15130d59a025a1d445f251f3
import Definitions.hex_be.hex_e9.Def_SourceProof_4060bc82f389b47d1b39777d
import Definitions.hex_ae.hex_3f.Def_SourceProof_cb00d52c96283682b69dec19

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

end OrderBot

variable [TopologicalSpace ι]

section Limits

variable [CompleteSpace E] [OrderTopology ι] {x d : ι} {ω : Ω}

theorem _root_.Prove2MeSourceProof.h_2cf532c6464e5067a3ee75b5 (hxd : x < d)
    (hω : ω ∈ vectorRegularitySet T X d) :
    ∃ l, Tendsto (X · ω) (𝓝[T ∩ Set.Ioi x] x) (𝓝 l) := by
  obtain ⟨K, hK, hKD, hXK⟩ := _root_.Prove2MeSourceProof.h_06ddfe43e33265311280f248 hω
  refine _root_.Prove2MeSourceProof.h_cb00d52c96283682b69dec19 hK ?_ hKD
    fun e he ↦ _root_.Prove2MeSourceProof.h_15130d59a025a1d445f251f3 x d hxd (hω.2.1 e he)
  have hU : Set.Ioc x d ∩ T ∈ 𝓝[T ∩ Set.Ioi x] x :=
    Filter.mem_of_superset (_root_.Prove2MeSourceProof.h_4060bc82f389b47d1b39777d hxd) (by grind)
  filter_upwards [hU] with s hs using hXK s ⟨hs.2, hs.1.2⟩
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


