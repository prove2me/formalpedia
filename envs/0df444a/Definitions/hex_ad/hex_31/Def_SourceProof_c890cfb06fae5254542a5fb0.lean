-- Prove2me | Definitions.hex_ad.hex_31.Def_SourceProof_c890cfb06fae5254542a5fb0
-- name    : SourceProof_c890cfb06fae5254542a5fb0
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T01:01:03.004595+00:00
-- url     : https://prove2.me/theorems/ad31f042-10c2-521f-b01e-842c71053d78
-- title:
--   Source proof: not is Max of nhds GT ne Bot
-- statement:
--   This module preserves the source proof of not is Max of nhds GT ne Bot in the Cadlag Modification development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/StochasticIntegral/Quasimartingale/CadlagModification.lean#L57-L60

import Definitions.hex_c4.hex_0c.Def_SourceProof_3d1eff822930c666e0a997f4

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


theorem _root_.Prove2MeSourceProof.h_c890cfb06fae5254542a5fb0 {α : Type*} [Preorder α] [TopologicalSpace α] {a : α}
    [h : (𝓝[>] a).NeBot] : ¬ IsMax a :=
  fun ha ↦ h.ne (_root_.Prove2MeSourceProof.h_3d1eff822930c666e0a997f4 (ha := ha))


