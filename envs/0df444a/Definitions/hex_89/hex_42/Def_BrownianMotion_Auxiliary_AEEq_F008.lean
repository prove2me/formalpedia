-- Prove2me | Definitions.hex_89.hex_42.Def_BrownianMotion_Auxiliary_AEEq_F008
-- name    : BrownianMotion_Auxiliary_AEEq_F008
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T02:28:54.325954+00:00
-- url     : https://prove2.me/theorems/89428bd1-35b3-4c18-b468-63fc922b1529
-- title:
--   BrownianMotion definitions: AEEq
-- statement:
--   This module preserves the definitions and supporting declarations in the AEEq development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/AEEq.lean#L341-L373

import Definitions.hex_50.hex_92.Def_BrownianMotion_Auxiliary_AEEq_F002
import Definitions.hex_a9.hex_3e.Def_BrownianMotion_Auxiliary_AEEq_F005
import Definitions.hex_14.hex_11.Def_BrownianMotion_Auxiliary_AEEq_F007
import Definitions.hex_cf.hex_f3.Def_SourceProof_7c4136d7157bac9b04115b55
import Definitions.hex_50.hex_8c.Def_SourceProof_eb76ddfde38e92e85f2a21b1
import Definitions.hex_32.hex_0a.Def_SourceProof_f375d51815e96c2ebecc4f6d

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

variable (α)

variable {α}

instance instInhabited [Inhabited β] : Inhabited (α →ₚ[μ, 𝓕] β) :=
  ⟨const α default⟩
@[to_additive]
instance instOne [One β] : One (α →ₚ[μ, 𝓕] β) :=
  ⟨const α 1⟩
@[to_additive]
lemma one_def [One β] : (1 : α →ₚ[μ, 𝓕] β) = mk (fun _ _ => 1) _root_.Prove2MeSourceProof.h_eb76ddfde38e92e85f2a21b1 :=
  rfl
@[to_additive]
lemma coeFn_one [One β] : ⇑(1 : α →ₚ[μ, 𝓕] β) ≡ᵐ[μ] 1 :=
  _root_.Prove2MeSourceProof.h_f375d51815e96c2ebecc4f6d ..
@[to_additive (attr := simp)]
lemma coeFn_one_eq [NeZero μ] [One β] {t : ι} {x : α} : (1 : α →ₚ[μ, 𝓕] β) t x = 1 :=
  _root_.Prove2MeSourceProof.h_7c4136d7157bac9b04115b55 ..
@[to_additive (attr := simp)]
lemma one_toGerm [One β] : (1 : α →ₚ[μ, 𝓕] β).toGerm = 1 :=
  rfl
-- Note we set up the scalar actions before the `Monoid` structures in case we want to
-- try to override the `nsmul` or `zsmul` fields in future.
section SMul

variable {𝕜 𝕜' : Type*}
variable [SMul 𝕜 γ] [ContinuousConstSMul 𝕜 γ]
variable [SMul 𝕜' γ] [ContinuousConstSMul 𝕜' γ]

instance instSMul : SMul 𝕜 (α →ₚ[μ, 𝓕] γ) :=
  ⟨fun c f => comp (c • ·) (continuous_id.const_smul c) f⟩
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


