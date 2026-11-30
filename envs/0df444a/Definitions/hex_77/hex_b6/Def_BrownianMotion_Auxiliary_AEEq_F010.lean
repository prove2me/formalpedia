-- Prove2me | Definitions.hex_77.hex_b6.Def_BrownianMotion_Auxiliary_AEEq_F010
-- name    : BrownianMotion_Auxiliary_AEEq_F010
-- status  : Definition
-- author  : @WillR
-- created : 2026-11-28T02:52:11.104859+00:00
-- url     : https://prove2.me/theorems/77b6c85e-35ff-4960-be9d-2b27de5dae75
-- title:
--   BrownianMotion definitions: AEEq
-- statement:
--   This module preserves the definitions and supporting declarations in the AEEq development.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Auxiliary/AEEq.lean#L447-L530

import Definitions.hex_c3.hex_aa.Def_BrownianMotion_Auxiliary_AEEq_F009
import Definitions.hex_6d.hex_30.Def_SourceProof_3ab7ce8ded95afec5def36a8
import Definitions.hex_52.hex_9f.Def_SourceProof_4594fe32223582182ff19869
import Definitions.hex_0f.hex_1a.Def_SourceProof_738b7fb7b9e00dd5e2af6eee
import Definitions.hex_82.hex_a5.Def_SourceProof_a556c571972251ad04bf862b
import Definitions.hex_98.hex_10.Def_SourceProof_cf8853d1ea5e25a7e0727947
import Definitions.hex_26.hex_54.Def_SourceProof_d1e48b2258d18e8db34d5221
import Definitions.hex_b4.hex_0c.Def_SourceProof_e93926090bb3421c9001fd77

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

@[to_additive existing]
instance instMonoid : Monoid (α →ₚ[μ, 𝓕] γ) :=
  _root_.Prove2MeSourceProof.h_4594fe32223582182ff19869.monoid toGerm one_toGerm mul_toGerm _root_.Prove2MeSourceProof.h_cf8853d1ea5e25a7e0727947
/-- `AEEqProcess.toGerm` as a `MonoidHom`. -/
@[to_additive (attr := simps) /-- `AEEqProcess.toGerm` as an `AddMonoidHom`. -/]
def toGermMonoidHom : (α →ₚ[μ, 𝓕] γ) →* (ae μ).Germ (ι → γ) where
  toFun := toGerm
  map_one' := one_toGerm
  map_mul' := mul_toGerm
end Monoid

@[to_additive existing]
instance instCommMonoid [CommMonoid γ] [ContinuousMul γ] : CommMonoid (α →ₚ[μ, 𝓕] γ) :=
  _root_.Prove2MeSourceProof.h_4594fe32223582182ff19869.commMonoid toGerm one_toGerm mul_toGerm _root_.Prove2MeSourceProof.h_cf8853d1ea5e25a7e0727947
@[to_additive]
lemma coeFn_finsetProd [CommMonoid γ] [ContinuousMul γ]
    {η : Type*} (s : Finset η) (f : η → α →ₚ[μ, 𝓕] γ) :
    ⇑(∏ i ∈ s, f i) ≡ᵐ[μ] ∏ i ∈ s, ⇑(f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [coeFn_one]
  | insert a s ha ih =>
    simp only [ha, not_false_eq_true, Finset.prod_insert]
    grw [coeFn_mul, ih]
@[to_additive]
lemma coeFn_fun_finsetProd [CommMonoid γ] [ContinuousMul γ]
    {ι : Type*} (s : Finset ι) (f : ι → α →ₚ[μ, 𝓕] γ) :
    ⇑(∏ i ∈ s, f i) ≡ᵐ[μ] fun x ↦ ∏ i ∈ s, f i x := by
  grw [coeFn_finsetProd]
  filter_upwards with x using by simp
section Group

variable [Group γ] [IsTopologicalGroup γ]

section Inv

@[to_additive]
instance instInv : Inv (α →ₚ[μ, 𝓕] γ) :=
  ⟨comp Inv.inv continuous_inv⟩
@[to_additive (attr := simp)]
lemma inv_mk (f : ι → α → γ) (hf) : (mk f hf : α →ₚ[μ, 𝓕] γ)⁻¹ = mk f⁻¹ hf.inv :=
  rfl
@[to_additive]
lemma coeFn_inv (f : α →ₚ[μ, 𝓕] γ) : ⇑f⁻¹ ≡ᵐ[μ] f⁻¹ :=
  _root_.Prove2MeSourceProof.h_a556c571972251ad04bf862b _ _ _
@[to_additive]
lemma inv_toGerm (f : α →ₚ[μ, 𝓕] γ) : f⁻¹.toGerm = f.toGerm⁻¹ :=
  _root_.Prove2MeSourceProof.h_3ab7ce8ded95afec5def36a8 _ _ _
end Inv

section Div

@[to_additive]
instance instDiv : Div (α →ₚ[μ, 𝓕] γ) :=
  ⟨comp₂ Div.div continuous_div'⟩
@[to_additive (attr := simp)]
lemma mk_div (f g : ι → α → γ) (hf : AEStronglyAdapted f 𝓕 μ) (hg : AEStronglyAdapted g 𝓕 μ) :
    mk (f / g) (hf.div' hg) = (mk f hf : α →ₚ[μ, 𝓕] γ) / mk g hg :=
  rfl
@[to_additive]
lemma coeFn_div (f g : α →ₚ[μ, 𝓕] γ) : ⇑(f / g) ≡ᵐ[μ] f / g :=
  _root_.Prove2MeSourceProof.h_738b7fb7b9e00dd5e2af6eee _ _ _ _
@[to_additive]
lemma div_toGerm (f g : α →ₚ[μ, 𝓕] γ) : (f / g).toGerm = f.toGerm / g.toGerm :=
  _root_.Prove2MeSourceProof.h_d1e48b2258d18e8db34d5221 _ _ _ _
end Div

section ZPow

instance instPowInt : Pow (α →ₚ[μ, 𝓕] γ) ℤ :=
  ⟨fun f n => comp _ (continuous_zpow n) f⟩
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


