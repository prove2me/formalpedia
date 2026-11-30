-- Prove2me | Definitions.hex_45.hex_ad.Def_SourceProof_72aee02f6ddcf5515bc75f36
-- name    : SourceProof_72aee02f6ddcf5515bc75f36
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T01:29:03.844101+00:00
-- url     : https://prove2.me/theorems/45ad3de5-5628-4da2-a1ca-ec70454cd197
-- title:
--   Source proof: has Limit Process congr iff
-- statement:
--   This module preserves the source proof of has Limit Process congr iff in the Limit Process development. The pinned source is adapted to the target Mathlib revision; the compatibility transformation is recorded separately.
-- source:
--   https://github.com/leanprover-community/mathlib4/blob/6135ffb78e8bcd3fcc8ec02f3f82ea0b0737358b/Mathlib/Probability/Process/LimitProcess.lean#L66-L69

import Definitions.hex_09.hex_c9.Def_SourceProof_0e1d079c5132e9038f58db0d
import Definitions.hex_a8.hex_8b.Def_SourceProof_13d74fe230d87debed607218_BM8fd8dc52

/-
Copyright (c) 2026 Etienne Marion. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Etienne Marion, Kexing Ying, Rémy Degenne
-/

/-!

# Limit of a stochastic process

Under certain assumptions, classical familes of processes such as martingales converge as time
goes to infinity, and several important properties of the process can be inferred from this limit,
so that it is useful to be able to refer to this limit via a definition.
This file thus provides a definition `𝓕.limitProcess X P`, which is the limit of the process `X`
under the measure `P` with an ambient filtration `𝓕`. This is defined for any `X : ι → Ω → E`,
but of course it only makes sense if `X` converges. Moreover, in concrete use cases, `X` will
be strongly adapted to the filtration `𝓕`, so that the limit will be `⨆ t, 𝓕 t`-strongly measurable.
Therefore we define `𝓕.limitProcess X P` to be a `⨆ t, 𝓕 t`-strongly measurable almost everywhere
limit if it exists, and `0` otherwise.

This definition is for example used to phrase the a.e. martingale convergence theorem
`Submartingale.ae_tendsto_limitProcess` where an L¹-bounded submartingale `X` adapted to `𝓕`
converges to `limitProcess X 𝓕 P` `P`-almost everywhere.

In this file we provide the definition and prove basic preservation properties of the limit
under continuous maps.

Because several properties often rely on the fact that the limit exists, we also define a predicate
`HasLimitProcess X 𝓕 P` which states that `X` does converge `P`-almost surely towards a
`⨆ t, 𝓕 t`-strongly measurable function.

-/

public section

open MeasureTheory Filter
open scoped Topology ENNReal NNReal

namespace MeasureTheory.Filtration

variable {ι Ω E F G : Type*} [Preorder ι] {mΩ : MeasurableSpace Ω} [TopologicalSpace E]
  [TopologicalSpace F] [TopologicalSpace G] {P : Measure Ω} {𝓕 : Filtration ι mΩ}
  {X Y : ι → Ω → E} {Z : ι → Ω → F} {g : Ω → E}

section HasLimitProcess

/-! ### `HasLimitProcess` predicate -/

theorem _root_.Prove2MeSourceProof.h_72aee02f6ddcf5515bc75f36 (h : X ≡ᵐ[P] Y) :
    HasLimitProcess X 𝓕 P ↔ HasLimitProcess Y 𝓕 P where
  mp h' := (fun p2mMethodArg0 => _root_.Prove2MeSourceProof.h_0e1d079c5132e9038f58db0d p2mMethodArg0 h') h
  mpr h' := (fun p2mMethodArg0 => _root_.Prove2MeSourceProof.h_0e1d079c5132e9038f58db0d p2mMethodArg0 h') (_root_.Prove2MeSourceProof.h_13d74fe230d87debed607218 h)
end HasLimitProcess

section limitProcess

/-! ### The limit of a process -/

section Def

variable [Zero E]

end Def

section Preserved

variable [IsDirectedOrder ι] [Nonempty ι]

section Basic

variable [T2Space E] [Zero E]

end Basic

section Maps

variable {F G : Type*} [Zero F] [TopologicalSpace F] [Zero G] [TopologicalSpace G]

variable [T2Space E] [T2Space F]

end Maps

end Preserved

end limitProcess

end MeasureTheory.Filtration


