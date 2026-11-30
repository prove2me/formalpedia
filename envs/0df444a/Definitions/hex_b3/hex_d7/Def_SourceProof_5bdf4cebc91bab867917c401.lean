-- Prove2me | Definitions.hex_b3.hex_d7.Def_SourceProof_5bdf4cebc91bab867917c401
-- name    : SourceProof_5bdf4cebc91bab867917c401
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T02:03:22.043187+00:00
-- url     : https://prove2.me/theorems/b3d7acd2-3342-4a60-ab9a-fa73fb0bb0e8
-- title:
--   Source proof: is Regularity Family vector Regularity Set
-- statement:
--   This module preserves the source proof of is Regularity Family vector Regularity Set in the Cadlag Modification Banach development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/Quasimartingale/CadlagModificationBanach.lean#L352-L357

import Definitions.hex_01.hex_9c.Def_BrownianMotion_StochasticIntegral_Quasimartingale_CadlagModificationBanach_F001
import Definitions.hex_39.hex_23.Def_BrownianMotion_StochasticIntegral_Quasimartingale_CadlagModification_F002_BM8fd8dc52
import Definitions.hex_e7.hex_5b.Def_SourceProof_2cf532c6464e5067a3ee75b5
import Definitions.hex_9e.hex_e0.Def_SourceProof_647297d2c8979e071e89be94
import Definitions.hex_51.hex_96.Def_SourceProof_6f2e22fae9fb7e07317bcaf5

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


theorem _root_.Prove2MeSourceProof.h_5bdf4cebc91bab867917c401 :
    IsRegularityFamily T X (vectorRegularitySet T X) :=
  ⟨fun _ _ hd ↦ _root_.Prove2MeSourceProof.h_647297d2c8979e071e89be94 hd,
    fun _ _ _ hxd hω ↦ _root_.Prove2MeSourceProof.h_2cf532c6464e5067a3ee75b5 hxd hω,
    fun _ _ _ hxd hω ↦ _root_.Prove2MeSourceProof.h_6f2e22fae9fb7e07317bcaf5 hxd hω⟩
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


