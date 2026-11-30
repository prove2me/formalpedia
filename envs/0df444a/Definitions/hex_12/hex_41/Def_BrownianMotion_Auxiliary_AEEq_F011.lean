-- Prove2me | Definitions.hex_12.hex_41.Def_BrownianMotion_Auxiliary_AEEq_F011
-- name    : BrownianMotion_Auxiliary_AEEq_F011
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T02:59:16.51879+00:00
-- url     : https://prove2.me/theorems/124169c8-cc1d-5423-8300-d42127694b6a
-- title:
--   BrownianMotion definitions: AEEq
-- statement:
--   This module preserves the definitions and supporting declarations in the AEEq development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/AEEq.lean#L548-L590

import Definitions.hex_77.hex_b6.Def_BrownianMotion_Auxiliary_AEEq_F010
import Definitions.hex_f7.hex_7a.Def_SourceProof_0f67e634f0ea4baaf8eb8d74
import Definitions.hex_52.hex_9f.Def_SourceProof_4594fe32223582182ff19869
import Definitions.hex_be.hex_2e.Def_SourceProof_9e4256de5ad372d697cb0d84
import Definitions.hex_98.hex_10.Def_SourceProof_cf8853d1ea5e25a7e0727947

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

instance instAddGroup [AddGroup γ] [IsTopologicalAddGroup γ] : AddGroup (α →ₚ[μ, 𝓕] γ) :=
  _root_.Prove2MeSourceProof.h_4594fe32223582182ff19869.addGroup toGerm zero_toGerm add_toGerm neg_toGerm sub_toGerm
    (fun _ _ => _root_.Prove2MeSourceProof.h_9e4256de5ad372d697cb0d84 _ _) fun _ _ => _root_.Prove2MeSourceProof.h_9e4256de5ad372d697cb0d84 _ _
instance instAddCommGroup [AddCommGroup γ] [IsTopologicalAddGroup γ] :
    AddCommGroup (α →ₚ[μ, 𝓕] γ) :=
  { add_comm := add_comm }
@[to_additive existing]
instance instGroup [Group γ] [IsTopologicalGroup γ] : Group (α →ₚ[μ, 𝓕] γ) :=
  _root_.Prove2MeSourceProof.h_4594fe32223582182ff19869.group _ one_toGerm mul_toGerm inv_toGerm div_toGerm _root_.Prove2MeSourceProof.h_cf8853d1ea5e25a7e0727947 _root_.Prove2MeSourceProof.h_0f67e634f0ea4baaf8eb8d74
@[to_additive existing]
instance instCommGroup [CommGroup γ] [IsTopologicalGroup γ] : CommGroup (α →ₚ[μ, 𝓕] γ) :=
  { mul_comm := mul_comm }
section Module

variable {𝕜 : Type*}

instance instMulAction [Monoid 𝕜] [MulAction 𝕜 γ] [ContinuousConstSMul 𝕜 γ] :
    MulAction 𝕜 (α →ₚ[μ, 𝓕] γ) :=
  _root_.Prove2MeSourceProof.h_4594fe32223582182ff19869.mulAction toGerm _root_.Prove2MeSourceProof.h_9e4256de5ad372d697cb0d84
instance instDistribMulAction [Monoid 𝕜] [AddMonoid γ] [ContinuousAdd γ] [DistribMulAction 𝕜 γ]
    [ContinuousConstSMul 𝕜 γ] : DistribMulAction 𝕜 (α →ₚ[μ, 𝓕] γ) :=
  _root_.Prove2MeSourceProof.h_4594fe32223582182ff19869.distribMulAction (toGermAddMonoidHom : (α →ₚ[μ, 𝓕] γ) →+ _) fun c : 𝕜 =>
    _root_.Prove2MeSourceProof.h_9e4256de5ad372d697cb0d84 c
instance instModule [Semiring 𝕜] [AddCommMonoid γ] [ContinuousAdd γ] [Module 𝕜 γ]
    [ContinuousConstSMul 𝕜 γ] : Module 𝕜 (α →ₚ[μ, 𝓕] γ) :=
  _root_.Prove2MeSourceProof.h_4594fe32223582182ff19869.module 𝕜 (toGermAddMonoidHom : (α →ₚ[μ, 𝓕] γ) →+ _) _root_.Prove2MeSourceProof.h_9e4256de5ad372d697cb0d84
end Module

open ENNReal

section Star

variable {R : Type*} [TopologicalSpace R]

instance [Star R] [ContinuousStar R] : Star (α →ₚ[μ, 𝓕] R) where
  star f := (AEEqProcess.comp _ continuous_star f)
end Star

end AEEqProcess

end MeasureTheory


