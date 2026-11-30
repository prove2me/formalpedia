-- Prove2me | Definitions.hex_9f.hex_13.Def_SourceProof_02b54ac79073d0cb3fa84f13
-- name    : SourceProof_02b54ac79073d0cb3fa84f13
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T01:39:10.26195+00:00
-- url     : https://prove2.me/theorems/9f13bd1e-2010-48bd-b635-509dbf486997
-- title:
--   Source proof: limit Process comp
-- statement:
--   This module preserves the source proof of limit Process comp in the Limit Process development. The pinned source is adapted to the target Mathlib revision; the compatibility transformation is recorded separately.
-- source:
--   https://github.com/leanprover-community/mathlib4/blob/6135ffb78e8bcd3fcc8ec02f3f82ea0b0737358b/Mathlib/Probability/Process/LimitProcess.lean#L232-L240

import Definitions.hex_5e.hex_f1.Def_SourceProof_0a5c358aad7c459392cb631c
import Definitions.hex_5f.hex_15.Def_SourceProof_1565dfaadbc71ad61b7837f8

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

namespace HasLimitProcess
theorem _root_.Prove2MeSourceProof.h_02b54ac79073d0cb3fa84f13 [Zero E] [T2Space G] {f : E → F → G}
    (hf : Continuous f.uncurry) {Y : ι → Ω → F}
    (hX : HasLimitProcess X 𝓕 P) (hY : HasLimitProcess Y 𝓕 P) :
    𝓕.limitProcess (fun t ω ↦ f (X t ω) (Y t ω)) P =ᵐ[P]
      fun ω ↦ f (𝓕.limitProcess X P ω) (𝓕.limitProcess Y P ω) := by
  apply (_root_.Prove2MeSourceProof.h_0a5c358aad7c459392cb631c (𝓕 := 𝓕)) (hf.comp_stronglyMeasurable
    (𝓕.stronglyMeasurable_limitProcess.prodMk 𝓕.stronglyMeasurable_limitProcess))
  filter_upwards [(_root_.Prove2MeSourceProof.h_1565dfaadbc71ad61b7837f8 (h := hX)), (_root_.Prove2MeSourceProof.h_1565dfaadbc71ad61b7837f8 (h := hY))] with
    ω h1 h2 using (hf.tendsto _).comp (h1.prodMk_nhds h2)
end HasLimitProcess

variable [T2Space E] [T2Space F]

end Maps

end Preserved

end limitProcess

end MeasureTheory.Filtration


