-- Prove2me | Definitions.hex_15.hex_c3.Def_SourceProof_9c77b0d2600777d2871c1746
-- name    : SourceProof_9c77b0d2600777d2871c1746
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T02:45:44.082409+00:00
-- url     : https://prove2.me/theorems/15c39271-615e-5051-beae-da2e1a1a778f
-- title:
--   Source proof: ae mem regularity Set Right vector Regularity Set
-- statement:
--   This module preserves the source proof of ae mem regularity Set Right vector Regularity Set in the Cadlag Modification Banach development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/Quasimartingale/CadlagModificationBanach.lean#L403-L412

import Definitions.hex_01.hex_9c.Def_BrownianMotion_StochasticIntegral_Quasimartingale_CadlagModificationBanach_F001
import Definitions.hex_0a.hex_01.Def_BrownianMotion_StochasticIntegral_Quasimartingale_CadlagModification_F003_BM8fd8dc52
import Definitions.hex_89.hex_28.Def_SourceProof_22babe5b4192a67da97194b5
import Definitions.hex_8a.hex_62.Def_SourceProof_404c71e500ab746cc7a9804a
import Definitions.hex_74.hex_dc.Def_SourceProof_5e28dfde9b11f71a7da61921
import Definitions.hex_e5.hex_d1.Def_SourceProof_a3969e2095c9b29d924067ad
import Definitions.hex_38.hex_81.Def_SourceProof_edce9c640c6e47eff1431145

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


theorem _root_.Prove2MeSourceProof.h_9c77b0d2600777d2871c1746
    (hX : Martingale X 𝓕 μ) :
    ∀ᵐ ω ∂μ, ∀ t, ω ∈ regularitySetRight (regularityTimes ι)
      (vectorRegularitySet (regularityTimes ι) X) t :=
  _root_.Prove2MeSourceProof.h_a3969e2095c9b29d924067ad
    (_root_.Prove2MeSourceProof.h_404c71e500ab746cc7a9804a hX _root_.Prove2MeSourceProof.h_edce9c640c6e47eff1431145
      (_root_.Prove2MeSourceProof.h_edce9c640c6e47eff1431145.union countable_setOfPred_isolated_right))
    fun _ ↦ (_root_.Prove2MeSourceProof.h_22babe5b4192a67da97194b5 (hs := _root_.Prove2MeSourceProof.h_5e28dfde9b11f71a7da61921))
end Modification

end ProbabilityTheory


