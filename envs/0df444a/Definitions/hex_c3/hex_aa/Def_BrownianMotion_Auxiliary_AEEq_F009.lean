-- Prove2me | Definitions.hex_c3.hex_aa.Def_BrownianMotion_Auxiliary_AEEq_F009
-- name    : BrownianMotion_Auxiliary_AEEq_F009
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T02:42:56.909292+00:00
-- url     : https://prove2.me/theorems/c3aa64c9-d88d-43dc-89bb-c07e35dba684
-- title:
--   BrownianMotion definitions: AEEq
-- statement:
--   This module preserves the definitions and supporting declarations in the AEEq development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/AEEq.lean#L386-L432

import Definitions.hex_ea.hex_cb.Def_BrownianMotion_Auxiliary_AEEq_F004
import Definitions.hex_89.hex_42.Def_BrownianMotion_Auxiliary_AEEq_F008
import Definitions.hex_52.hex_9f.Def_SourceProof_4594fe32223582182ff19869
import Definitions.hex_e0.hex_54.Def_SourceProof_6005aa0c889df56ad87af469
import Definitions.hex_0f.hex_1a.Def_SourceProof_738b7fb7b9e00dd5e2af6eee
import Definitions.hex_be.hex_2e.Def_SourceProof_9e4256de5ad372d697cb0d84
import Definitions.hex_48.hex_cf.Def_SourceProof_a2c1c0df8ab252ae5bab2cb9
import Definitions.hex_26.hex_54.Def_SourceProof_d1e48b2258d18e8db34d5221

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

instance instSMulCommClass [SMulCommClass 𝕜 𝕜' γ] : SMulCommClass 𝕜 𝕜' (α →ₚ[μ, 𝓕] γ) :=
  ⟨fun a b f => _root_.Prove2MeSourceProof.h_a2c1c0df8ab252ae5bab2cb9 f fun f hf => by simp_rw [_root_.Prove2MeSourceProof.h_6005aa0c889df56ad87af469, smul_comm]⟩
instance instIsScalarTower [SMul 𝕜 𝕜'] [IsScalarTower 𝕜 𝕜' γ] : IsScalarTower 𝕜 𝕜' (α →ₚ[μ, 𝓕] γ) :=
  ⟨fun a b f => _root_.Prove2MeSourceProof.h_a2c1c0df8ab252ae5bab2cb9 f fun f hf => by simp_rw [_root_.Prove2MeSourceProof.h_6005aa0c889df56ad87af469, smul_assoc]⟩
instance instIsCentralScalar [SMul 𝕜ᵐᵒᵖ γ] [IsCentralScalar 𝕜 γ] :
    IsCentralScalar 𝕜 (α →ₚ[μ, 𝓕] γ) :=
  ⟨fun a f => _root_.Prove2MeSourceProof.h_a2c1c0df8ab252ae5bab2cb9 f fun f hf => by simp_rw [_root_.Prove2MeSourceProof.h_6005aa0c889df56ad87af469, op_smul_eq_smul]⟩
end SMul

section Mul

variable [Mul γ] [ContinuousMul γ]

@[to_additive]
instance instMul : Mul (α →ₚ[μ, 𝓕] γ) :=
  ⟨comp₂ (· * ·) continuous_mul⟩
@[to_additive (attr := simp)]
lemma mk_mul_mk (f g : ι → α → γ) (hf : AEStronglyAdapted f 𝓕 μ) (hg : AEStronglyAdapted g 𝓕 μ) :
    (mk f hf : α →ₚ[μ, 𝓕] γ) * mk g hg = mk (f * g) (hf.mul hg) :=
  rfl
@[to_additive]
lemma coeFn_mul (f g : α →ₚ[μ, 𝓕] γ) : ⇑(f * g) ≡ᵐ[μ] f * g :=
  _root_.Prove2MeSourceProof.h_738b7fb7b9e00dd5e2af6eee _ _ _ _
@[to_additive (attr := simp)]
lemma mul_toGerm (f g : α →ₚ[μ, 𝓕] γ) : (f * g).toGerm = f.toGerm * g.toGerm :=
  _root_.Prove2MeSourceProof.h_d1e48b2258d18e8db34d5221 _ _ _ _
end Mul

instance instAddMonoid [AddMonoid γ] [ContinuousAdd γ] : AddMonoid (α →ₚ[μ, 𝓕] γ) :=
  _root_.Prove2MeSourceProof.h_4594fe32223582182ff19869.addMonoid toGerm zero_toGerm add_toGerm fun _ _ => _root_.Prove2MeSourceProof.h_9e4256de5ad372d697cb0d84 _ _
instance instAddCommMonoid [AddCommMonoid γ] [ContinuousAdd γ] : AddCommMonoid (α →ₚ[μ, 𝓕] γ) :=
  _root_.Prove2MeSourceProof.h_4594fe32223582182ff19869.addCommMonoid toGerm zero_toGerm add_toGerm fun _ _ => _root_.Prove2MeSourceProof.h_9e4256de5ad372d697cb0d84 _ _
section Monoid

variable [Monoid γ] [ContinuousMul γ]

instance instPowNat : Pow (α →ₚ[μ, 𝓕] γ) ℕ :=
  ⟨fun f n => comp _ (continuous_pow n) f⟩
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


