-- Prove2me | Definitions.hex_d3.hex_69.Def_BrownianMotion_Auxiliary_AEEq_F000
-- name    : BrownianMotion_Auxiliary_AEEq_F000
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T02:01:25.651434+00:00
-- url     : https://prove2.me/theorems/d369a240-8f19-4816-a36b-485bd4747817
-- title:
--   BrownianMotion definitions: AEEq
-- statement:
--   This module preserves the definitions and supporting declarations in the AEEq development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/AEEq.lean#L73-L120

import Definitions.hex_57.hex_a9.Def_BrownianMotion_Auxiliary_Adapted_F002
import Definitions.hex_a8.hex_8b.Def_SourceProof_13d74fe230d87debed607218_BM8fd8dc52
import Definitions.hex_5c.hex_db.Def_SourceProof_73c70764ff89ea6093f75bd8_BM8fd8dc52
import Definitions.hex_a8.hex_90.Def_SourceProof_e2a98a63ecea76237982f3db
import Definitions.hex_50.hex_8c.Def_SourceProof_eb76ddfde38e92e85f2a21b1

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

/-- The equivalence relation of being almost everywhere equal for almost everywhere strongly
measurable functions. -/
@[implicit_reducible]
def Measure.aeEqSetoid' (μ : Measure α) :
    Setoid { X : ι → α → β // AEStronglyAdapted X 𝓕 μ } :=
  ⟨fun f g => f.1 ≡ᵐ[μ] g, fun {_} => _root_.Prove2MeSourceProof.h_e2a98a63ecea76237982f3db, fun {_ _} => _root_.Prove2MeSourceProof.h_13d74fe230d87debed607218,
    fun {_ _ _} => _root_.Prove2MeSourceProof.h_73c70764ff89ea6093f75bd8⟩
variable (α)

/-- The space of equivalence classes of almost everywhere strongly measurable functions, where two
strongly measurable functions are equivalent if they agree almost everywhere, i.e.,
they differ on a set of measure `0`. -/
def AEEqProcess (μ : Measure α) : Type _ :=
  Quotient (μ.aeEqSetoid' β 𝓕)
variable {α β}

@[inherit_doc MeasureTheory.AEEqProcess]
notation:25 α " →ₚ[" μ ", " 𝓕 "] " β => AEEqProcess α β 𝓕 μ
end MeasurableSpace

variable [TopologicalSpace δ]

namespace AEEqProcess

section
variable [TopologicalSpace β]

/-- Construct the equivalence class `[f]` of an almost everywhere measurable function `f`, based
on the equivalence relation of being almost everywhere equal. -/
def mk {β : Type*} [TopologicalSpace β] (f : ι → α → β) (hf : AEStronglyAdapted f 𝓕 μ) :
    α →ₚ[μ, 𝓕] β :=
  Quotient.mk'' ⟨f, hf⟩
open scoped Classical in
/-- Coercion from a space of equivalence classes of almost everywhere strongly measurable
functions to functions. We ensure that if `f` has a constant representative,
then we choose that one. -/
@[coe]
def cast (X : α →ₚ[μ, 𝓕] β) : ι → α → β :=
  if h : ∃ (c : β), X = mk (fun _ _ ↦ c) _root_.Prove2MeSourceProof.h_eb76ddfde38e92e85f2a21b1 then
    fun _ _ ↦ h.choose else
    AEStronglyAdapted.mk _ (Quotient.out X : { f : ι → α → β // AEStronglyAdapted f 𝓕 μ }).2
/-- A measurable representative of an `AEEqProcess` [f] -/
instance instCoeFun : CoeFun (α →ₚ[μ, 𝓕] β) fun _ => ι → α → β := ⟨cast⟩
end

variable [TopologicalSpace β] [TopologicalSpace γ]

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


