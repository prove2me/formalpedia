-- Prove2me | Definitions.hex_ad.hex_38.Def_SourceProof_3acdd106613f656065eefed0
-- name    : SourceProof_3acdd106613f656065eefed0
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T02:21:43.298785+00:00
-- url     : https://prove2.me/theorems/ad3895bf-c2ca-42ae-a90d-c6a92ca78eb0
-- title:
--   Source proof: comp eq mk
-- statement:
--   This module preserves the source proof of comp eq mk in the AEEq development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/AEEq.lean#L255-L258

import Definitions.hex_ea.hex_cb.Def_BrownianMotion_Auxiliary_AEEq_F004
import Definitions.hex_2b.hex_fc.Def_SourceProof_13743e9e268034eea6f30441
import Definitions.hex_d2.hex_e0.Def_SourceProof_48edf299f0bfe619d55e5c15
import Definitions.hex_33.hex_d3.Def_SourceProof_83b6e3a9961c1beb8b2bacca
import Definitions.hex_f2.hex_6a.Def_SourceProof_a99aa6a0b9c754d143bd0d8f
import Definitions.hex_b9.hex_80.Def_SourceProof_baf1d9202120f8d6d77c284a
import Definitions.hex_76.hex_4a.Def_SourceProof_f0ff60d97c6ae6f1255693d9

/-
Copyright (c) 2026 Etienne Marion. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Etienne Marion
-/

/-!

# Indistinguishable processes

We build a space of equivalence classes of processes, where two processes are treated as identical
if they are `Indistinguishable`. We form the set of equivalence classes under the relation of
being indistinguishable.
We consider equivalence classes of strongly adapted processes
(or, equivalently, of almost everywhere strongly adapted processes.)

## Notation

* `α →ₚ[μ, 𝓕] β`

## Main statements

* The linear structure of `L⁰` :
  Addition and scalar multiplication are defined on `L⁰` in the natural way, i.e.,
  `[f] + [g] := [f + g]`, `c • [f] := [c • f]`. So defined, `α →ₚ β` inherits the linear structure
  of `β`. For example, if `β` is a module, then `α →ₚ β` is a module over the same ring.

  See `mk_add_mk`, `neg_mk`, `mk_sub`, `smul_mk`,
  `coeFn_add`, `coeFn_neg`, `coeFn_sub`, `coeFn_smul`

* The order structure of `L⁰` :
  `≤` can be defined in a similar way: `[f] ≤ [g]` if `f a ≤ g a` for almost all `a` in domain.
  And `α →ₚ β` inherits the preorder and partial order of `β`.

  TODO: Define `sup` and `inf` on `L⁰` so that it forms a lattice. It seems that `β` must be a
  linear order, since otherwise `f ⊔ g` may not be a measurable function.

## Implementation notes

* `f.cast`:      To find a representative of `f : α →ₚ β`, use the coercion `(f : α → β)`, which
                 is implemented as `f.toFun`.
                 For each operation `op` in `L⁰`, there is a lemma called `coe_fn_op`,
                 characterizing, say, `(f op g : α → β)`.
* `AEEqProcess.mk`:  To construct an `L⁰` function `α →ₚ β` from an almost everywhere strongly
                 measurable function `f : α → β`, use `ae_eq_fun.mk`
* `comp`:        Use `comp g f` to get `[g ∘ f]` from `g : β → γ` and `[f] : α →ₚ γ` when `g` is
                 continuous. Use `compMeasurable` if `g` is only measurable (this requires the
                 target space to be second countable).
* `comp₂`:       Use `comp₂ g f₁ f₂` to get `[fun a ↦ g (f₁ a) (f₂ a)]`.
                 For example, `[f + g]` is `comp₂ (+)`

-/

@[expose] public section

noncomputable section

open Topology Set Filter TopologicalSpace ENNReal EMetric MeasureTheory Function

variable {ι α β γ δ : Type*} {mα : MeasurableSpace α} {μ ν : Measure α}
  [Preorder ι] {𝓕 : Filtration ι mα}

namespace MeasureTheory

section MeasurableSpace

variable [TopologicalSpace β]
variable (𝓕 β)

variable (α)

variable {α β}

end MeasurableSpace

variable [TopologicalSpace δ]

namespace AEEqProcess

section
variable [TopologicalSpace β]

end

variable [TopologicalSpace β] [TopologicalSpace γ]

theorem _root_.Prove2MeSourceProof.h_3acdd106613f656065eefed0 (g : β → γ → δ) (hg : Continuous (uncurry g)) (f₁ : α →ₚ[μ, 𝓕] β)
    (f₂ : α →ₚ[μ, 𝓕] γ) : comp₂ g hg f₁ f₂ = mk (fun t ω => g (f₁ t ω) (f₂ t ω))
      ((_root_.Prove2MeSourceProof.h_13743e9e268034eea6f30441 hg) ((_root_.Prove2MeSourceProof.h_f0ff60d97c6ae6f1255693d9 (_root_.Prove2MeSourceProof.h_a99aa6a0b9c754d143bd0d8f f₁)) (_root_.Prove2MeSourceProof.h_a99aa6a0b9c754d143bd0d8f f₂))) := by
  rw [_root_.Prove2MeSourceProof.h_83b6e3a9961c1beb8b2bacca, _root_.Prove2MeSourceProof.h_48edf299f0bfe619d55e5c15, _root_.Prove2MeSourceProof.h_baf1d9202120f8d6d77c284a]; rfl
variable (α)

variable {α}

-- Note we set up the scalar actions before the `Monoid` structures in case we want to
-- try to override the `nsmul` or `zsmul` fields in future.
section SMul

variable {𝕜 𝕜' : Type*}
variable [SMul 𝕜 γ] [ContinuousConstSMul 𝕜 γ]
variable [SMul 𝕜' γ] [ContinuousConstSMul 𝕜' γ]

end SMul

section Mul

variable [Mul γ] [ContinuousMul γ]

end Mul

section Monoid

variable [Monoid γ] [ContinuousMul γ]

end Monoid

section Group

variable [Group γ] [IsTopologicalGroup γ]

section Inv

end Inv

section Div

end Div

section ZPow

end ZPow

end Group

section Module

variable {𝕜 : Type*}

end Module

open ENNReal

section Star

variable {R : Type*} [TopologicalSpace R]

end Star

end AEEqProcess

end MeasureTheory


