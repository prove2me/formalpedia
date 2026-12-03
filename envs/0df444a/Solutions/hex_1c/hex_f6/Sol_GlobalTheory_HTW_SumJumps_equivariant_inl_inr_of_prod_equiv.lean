-- Prove2me | solution 1 for GlobalTheory.HTW.SumJumps.equivariant_inl_inr_of_prod_equiv
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:09:09.644665+00:00
-- url     : https://prove2.me/submissions/25d326c5-2d4a-4c87-8cae-622f4090bb8c

import Mathlib.RepresentationTheory.Basic
import Mathlib.LinearAlgebra.Prod


set_option autoImplicit false

theorem solution {G : Type} [Group G] {LL : Type} [Field LL]
    {V : Type} [AddCommGroup V] [Module LL V]
    {V' : Type} [AddCommGroup V'] [Module LL V']
    {V'' : Type} [AddCommGroup V''] [Module LL V'']
    {ρ : Representation LL G V} {ρ' : Representation LL G V'}
    {ρ'' : Representation LL G V''}
    (e : V ≃ₗ[LL] (V' × V''))
    (he : ∀ g v, e (ρ g v) = (ρ' g (e v).1, ρ'' g (e v).2)) :
    (∀ g v, (LinearMap.fst LL V' V'' ∘ₗ e.toLinearMap) (ρ g v) =
      ρ' g ((LinearMap.fst LL V' V'' ∘ₗ e.toLinearMap) v)) ∧
    (∀ g v, (LinearMap.snd LL V' V'' ∘ₗ e.toLinearMap) (ρ g v) =
      ρ'' g ((LinearMap.snd LL V' V'' ∘ₗ e.toLinearMap) v)) ∧
    (∀ g v, (e.symm.toLinearMap ∘ₗ LinearMap.inl LL V' V'') (ρ' g v) =
      ρ g ((e.symm.toLinearMap ∘ₗ LinearMap.inl LL V' V'') v)) ∧
    (∀ g v, (e.symm.toLinearMap ∘ₗ LinearMap.inr LL V' V'') (ρ'' g v) =
      ρ g ((e.symm.toLinearMap ∘ₗ LinearMap.inr LL V' V'') v)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro g v
    exact congrArg Prod.fst (he g v)
  · intro g v
    exact congrArg Prod.snd (he g v)
  · intro g v
    apply e.injective
    simpa using (he g (e.symm (v, 0))).symm
  · intro g v
    apply e.injective
    simpa using (he g (e.symm (0, v))).symm
