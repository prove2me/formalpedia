-- Prove2me | Definitions.hex_f0.hex_e1.Def_BrownianMotion_StochasticIntegral_LocalMonad_F000
-- name    : BrownianMotion_StochasticIntegral_LocalMonad_F000
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-27T23:57:21.453579+00:00
-- url     : https://prove2.me/theorems/f0e10162-456c-4245-8e64-9af9419cf49e
-- title:
--   BrownianMotion supporting definitions in LocalMonad
-- statement:
--   BrownianMotion supporting definitions in LocalMonad. The module retains the original source declarations and hypotheses, with the certified source proof where a supporting lemma is required.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/LocalMonad.lean#L27-L33

import Mathlib.Analysis.Normed.Group.Continuity
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.MeasureTheory.Category.MeasCat
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.WithDensityFinite
import Mathlib.MeasureTheory.SetSemiring
import Mathlib.Probability.Process.Adapted
import Mathlib.Probability.Process.Filtration
import Mathlib.Probability.Process.LocalProperty
import Mathlib.Probability.Process.Predictable
import Mathlib.Probability.Process.Stopping
import Mathlib.Topology.Algebra.MulAction
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.LeftRightLim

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

/-- The category of stable properties. -/
abbrev StableCat (E : Type*) [Zero E] (𝓕 : Filtration ι mΩ) :=
    ObjectProperty.FullSubcategory <| fun (p : (ι → Ω → E) → Prop) ↦ IsStable 𝓕 p
/-- Local is a functor from Stable to Stable. -/
def Local (P : Measure Ω) (p : StableCat E 𝓕) : StableCat E 𝓕 :=
  ⟨(Locally p.1 𝓕 · P), p.2.locally⟩
variable [IsFiniteMeasure P] [NoMaxOrder ι] [SecondCountableTopology ι]

end ProbabilityTheory


