-- Prove2me | Definitions.hex_6f.hex_72.Def_SourceProof_b181ee65eecb70428b1556a8
-- name    : SourceProof_b181ee65eecb70428b1556a8
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T02:50:20.741777+00:00
-- url     : https://prove2.me/theorems/6f7259ad-10c1-45d1-84e9-68f086b8f972
-- title:
--   Source proof: right Cont Modif ae eq
-- statement:
--   This module preserves the source proof of right Cont Modif ae eq in the Cadlag Modification Banach development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/Quasimartingale/CadlagModificationBanach.lean#L424-L431

import Definitions.hex_2c.hex_1b.Def_BrownianMotion_StochasticIntegral_Quasimartingale_CadlagModificationBanach_F002
import Definitions.hex_75.hex_64.Def_SourceProof_3786fa23a59eae0981ff36af
import Definitions.hex_b3.hex_d7.Def_SourceProof_5bdf4cebc91bab867917c401
import Definitions.hex_15.hex_c3.Def_SourceProof_9c77b0d2600777d2871c1746
import Definitions.hex_65.hex_9d.Def_SourceProof_e928e35aa77cc5bb08dc1d34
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


theorem _root_.Prove2MeSourceProof.h_b181ee65eecb70428b1556a8 [𝓕.IsRightContinuous]
    (hX : Martingale X 𝓕 μ) (t : ι) :
    rightContModif X t =ᵐ[μ] X t :=
  (_root_.Prove2MeSourceProof.h_e928e35aa77cc5bb08dc1d34 (hX := hX)) (_root_.Prove2MeSourceProof.h_9c77b0d2600777d2871c1746 (hX := hX))
    _root_.Prove2MeSourceProof.h_5bdf4cebc91bab867917c401
    (_root_.Prove2MeSourceProof.h_3786fa23a59eae0981ff36af hX _root_.Prove2MeSourceProof.h_edce9c640c6e47eff1431145) t
end Modification

end ProbabilityTheory


