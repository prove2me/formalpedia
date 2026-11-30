-- Prove2me | Definitions.hex_47.hex_a8.Def_SourceProof_d8529c721e1267e77b0c71e3
-- name    : SourceProof_d8529c721e1267e77b0c71e3
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T01:07:13.210904+00:00
-- url     : https://prove2.me/theorems/47a8a775-bb0e-4fc6-b801-8e50077f49d0
-- title:
--   Source proof: Local Mono
-- statement:
--   This module preserves the source proof of Local Mono in the Local Monad development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/LocalMonad.lean#L35-L38

import Definitions.hex_f0.hex_e1.Def_BrownianMotion_StochasticIntegral_LocalMonad_F000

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


theorem _root_.Prove2MeSourceProof.h_d8529c721e1267e77b0c71e3 (P : Measure Ω) {p q : StableCat E 𝓕} (h : p ⟶ q) (u : ι → Ω → E) :
    (Local P p).1 u ≤ (Local P q).1 u :=
  Locally.mono <| fun v ↦ leOfHom <| h.hom v
variable [IsFiniteMeasure P] [NoMaxOrder ι] [SecondCountableTopology ι]

end ProbabilityTheory


