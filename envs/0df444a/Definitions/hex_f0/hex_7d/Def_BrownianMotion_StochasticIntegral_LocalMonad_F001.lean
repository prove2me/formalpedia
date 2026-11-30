-- Prove2me | Definitions.hex_f0.hex_7d.Def_BrownianMotion_StochasticIntegral_LocalMonad_F001
-- name    : BrownianMotion_StochasticIntegral_LocalMonad_F001
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T02:09:17.067968+00:00
-- url     : https://prove2.me/theorems/f07d4081-328b-50de-af0b-0b2b9e2d9f84
-- title:
--   BrownianMotion definitions: Local Monad
-- statement:
--   This module preserves the definitions and supporting declarations in the Local Monad development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/LocalMonad.lean#L40-L55

import Definitions.hex_f0.hex_e1.Def_BrownianMotion_StochasticIntegral_LocalMonad_F000
import Definitions.hex_47.hex_a8.Def_SourceProof_d8529c721e1267e77b0c71e3
import Definitions.hex_06.hex_96.Def_SourceProof_f84135b7c836340b5d5202c6

/-
Copyright (c) 2025 Kexing Ying. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kexing Ying
-/

/-! # The Local Monad on Stable Properties

-/

@[expose] public section

open MeasureTheory Filter CategoryTheory Filtration
open scoped ENNReal Topology

namespace ProbabilityTheory

variable {ι Ω E : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [Zero E]
  [ConditionallyCompleteLinearOrderBot ι] [TopologicalSpace ι] [OrderTopology ι]
  {𝓕 : Filtration ι mΩ}

/-- The local functor. -/
def LocalFunctor (P : Measure Ω) : StableCat E 𝓕 ⥤ StableCat E 𝓕 where
  obj X := Local P X
  map f := ObjectProperty.homMk fun _ ↦ homOfLE <| _root_.Prove2MeSourceProof.h_d8529c721e1267e77b0c71e3 P f _
  map_id _ := rfl
  map_comp _ _ := rfl
variable [IsFiniteMeasure P] [NoMaxOrder ι] [SecondCountableTopology ι]

/-- The Stable properties form a monad with the local functor. -/
def StableMonad [𝓕.IsRightContinuous] : Monad (StableCat E 𝓕) where
  toFunctor := LocalFunctor P
  η := { app _ := ObjectProperty.homMk fun _ ↦ homOfLE Locally.of_prop
         naturality _ _ _ := rfl }
  μ := { app p := ObjectProperty.homMk fun _ ↦ homOfLE (_root_.Prove2MeSourceProof.h_f84135b7c836340b5d5202c6 (hp := p.2)).1
         naturality _ _ _ := rfl }
end ProbabilityTheory


