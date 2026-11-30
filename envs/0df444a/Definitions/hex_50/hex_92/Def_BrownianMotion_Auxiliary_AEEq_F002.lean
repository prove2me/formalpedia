-- Prove2me | Definitions.hex_50.hex_92.Def_BrownianMotion_Auxiliary_AEEq_F002
-- name    : BrownianMotion_Auxiliary_AEEq_F002
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T02:09:16.05962+00:00
-- url     : https://prove2.me/theorems/5092984d-17f9-5624-a6af-93f0b88f99a8
-- title:
--   BrownianMotion definitions: AEEq
-- statement:
--   This module preserves the definitions and supporting declarations in the AEEq development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/AEEq.lean#L186-L191

import Definitions.hex_d3.hex_69.Def_BrownianMotion_Auxiliary_AEEq_F000
import Definitions.hex_2b.hex_fc.Def_SourceProof_13743e9e268034eea6f30441
import Definitions.hex_2f.hex_e4.Def_SourceProof_25957d594264d47a0a2a45c8
import Definitions.hex_6b.hex_3f.Def_SourceProof_2857b3dac142c3cdc2dc3d0e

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

/-- Given a continuous function `g : β → γ`, and an almost everywhere equal function `[f] : α →ₚ β`,
return the equivalence class of `g ∘ f`, i.e., the almost everywhere equal function
`[g ∘ f] : α →ₚ γ`. -/
def comp (g : β → γ) (hg : Continuous g) (f : α →ₚ[μ, 𝓕] β) : α →ₚ[μ, 𝓕] γ :=
  Quotient.liftOn' f (fun f => mk (fun t ↦ g ∘ (f.1 t)) ((_root_.Prove2MeSourceProof.h_13743e9e268034eea6f30441 (hg := hg)) f.2))
    fun _ _ H => _root_.Prove2MeSourceProof.h_25957d594264d47a0a2a45c8.2 <| (_root_.Prove2MeSourceProof.h_2857b3dac142c3cdc2dc3d0e H) g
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


