-- Prove2me | solution 1 for RepGQML.schur_lemma
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-11T00:44:25.242647+00:00
-- url     : https://prove2.me/submissions/7c62b5d3-e5f3-499f-948c-cf64ac54d210

import Mathlib
import Definitions.hex_2b.hex_6a.Def_RepGQML_AreEquivalent
import Definitions.hex_89.hex_27.Def_RepGQML_IsLieRep
import Definitions.hex_06.hex_3c.Def_RepGQML_IsLieIrreducible
import Definitions.hex_31.hex_d4.Def_RepGQML_AreLieEquivalent
open RepGQML
namespace AppendixSchur
variable {I V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
private abbrev Irred (r : I → Module.End ℂ V) :=
  Nontrivial V ∧ ∀ P : Submodule ℂ V, (∀ i, ∀ x ∈ P, r i x ∈ P) → P = ⊥ ∨ P = ⊤
private abbrev EquivMap (r : I → Module.End ℂ V) (s : I → Module.End ℂ W) (f : V →ₗ[ℂ] W) :=
  ∀ i, f ∘ₗ r i = s i ∘ₗ f
private theorem dichotomy {r : I → Module.End ℂ V} {s : I → Module.End ℂ W}
    (hr : Irred r) (hs : Irred s) (f : V →ₗ[ℂ] W) (hf : EquivMap r s f) :
    f = 0 ∨ (Function.Bijective f ∧ ∃ g, EquivMap r s g ∧ Function.Bijective g) := by
  by_cases h : f = 0
  · exact Or.inl h
  right
  have hk := hr.2 (LinearMap.ker f) (by
    intro i x hx
    change f (r i x) = 0
    have hx' : f x = 0 := hx
    simpa [hx'] using LinearMap.congr_fun (hf i) x)
  have hi := hs.2 (LinearMap.range f) (by
    rintro i _ ⟨x,rfl⟩
    exact ⟨r i x,LinearMap.congr_fun (hf i) x⟩)
  have hb : Function.Bijective f := ⟨LinearMap.ker_eq_bot.mp (hk.resolve_right (by simpa using h)),
    LinearMap.range_eq_top.mp (hi.resolve_left (fun he => h (LinearMap.range_eq_bot.mp he)))⟩
  exact ⟨hb,f,hf,hb⟩

private theorem scalar {r : I → Module.End ℂ V} (hr : Irred r) [FiniteDimensional ℂ V]
    (f : V →ₗ[ℂ] V) (hf : EquivMap r r f) : ∃ c : ℂ, f = c • LinearMap.id := by
  letI := hr.1
  obtain ⟨c,hc⟩ := Module.End.exists_eigenvalue f
  have htop := (hr.2 (Module.End.eigenspace f c) (by
    intro i x hx
    apply Module.End.mem_eigenspace_iff.mpr
    change f (r i x) = c • r i x
    have he := LinearMap.congr_fun (hf i) x
    change f (r i x) = r i (f x) at he
    rw [he, Module.End.mem_eigenspace_iff.mp hx, map_smul])).resolve_left hc
  refine ⟨c, LinearMap.ext fun x => Module.End.mem_eigenspace_iff.mp ?_⟩
  rw [htop]
  trivial

private theorem multiples {r : I → Module.End ℂ V} {s : I → Module.End ℂ W}
    (hr : Irred r) [FiniteDimensional ℂ V] (heq : ∃ g, EquivMap r s g ∧ Function.Bijective g) :
    ∃ f : V →ₗ[ℂ] W, f ≠ 0 ∧ EquivMap r s f ∧ ∀ g, EquivMap r s g → ∃ c : ℂ, g = c • f := by
  obtain ⟨f,hf,hb⟩ := heq
  letI := hr.1
  have hn : f ≠ 0 := by
    intro he
    obtain ⟨v,hv⟩ := exists_ne (0 : V)
    exact hv (hb.1 (by simp [he]))
  refine ⟨f,hn,hf,?_⟩
  intro g hg
  let e := LinearEquiv.ofBijective f hb
  obtain ⟨c,hc⟩ := scalar hr (e.symm.toLinearMap ∘ₗ g) (by
    intro i
    ext x
    apply e.injective
    change e (e.symm (g (r i x))) = e (r i (e.symm (g x)))
    rw [e.apply_symm_apply]
    change g (r i x) = f (r i (e.symm (g x)))
    rw [show f (r i (e.symm (g x))) = s i (e (e.symm (g x))) from LinearMap.congr_fun (hf i) _,
      e.apply_symm_apply]
    exact LinearMap.congr_fun (hg i) x)
  refine ⟨c, LinearMap.ext fun x => ?_⟩
  have hx := congrArg e (LinearMap.congr_fun hc x)
  simpa [e] using hx

private theorem group_irred {G : Type*} [Group G] (ρ : Representation ℂ G V)
    (hρ : ρ.IsIrreducible) : Irred ρ := by
  letI := hρ
  constructor
  · haveI := IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) ρ.asModule
    exact ρ.asModuleEquiv.symm.toEquiv.nontrivial
  · intro P hP
    let S : Subrepresentation ρ := ⟨P,fun i _ hx => hP i _ hx⟩
    exact (eq_bot_or_eq_top S).imp (congrArg Subrepresentation.toSubmodule) (congrArg Subrepresentation.toSubmodule)
end AppendixSchur
open AppendixSchur

theorem solution {G L V W : Type*} [Group G] [LieRing L] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ G V) (σ : Representation ℂ G W)
    (r : L →+ Module.End ℂ V) (s : L →+ Module.End ℂ W) :
    (ρ.IsIrreducible → σ.IsIrreducible → ∀ φ : V →ₗ[ℂ] W, IsEquivariant ρ σ φ →
        φ = 0 ∨ (Function.Bijective φ ∧ AreEquivalent ρ σ)) ∧
    (ρ.IsIrreducible → FiniteDimensional ℂ V → ∀ φ : V →ₗ[ℂ] V, IsEquivariant ρ ρ φ →
        ∃ c : ℂ, φ = c • LinearMap.id) ∧
    (ρ.IsIrreducible → σ.IsIrreducible → FiniteDimensional ℂ V → AreEquivalent ρ σ →
        ∃ φ₀ : V →ₗ[ℂ] W, φ₀ ≠ 0 ∧ IsEquivariant ρ σ φ₀ ∧
          ∀ ψ : V →ₗ[ℂ] W, IsEquivariant ρ σ ψ → ∃ c : ℂ, ψ = c • φ₀) ∧
    (IsLieRep r → IsLieRep s → IsLieIrreducible r → IsLieIrreducible s →
      ∀ φ : V →ₗ[ℂ] W, IsLieEquivariant r s φ →
        φ = 0 ∨ (Function.Bijective φ ∧ AreLieEquivalent r s)) ∧
    (IsLieRep r → IsLieIrreducible r → FiniteDimensional ℂ V →
      ∀ φ : V →ₗ[ℂ] V, IsLieEquivariant r r φ → ∃ c : ℂ, φ = c • LinearMap.id) ∧
    (IsLieRep r → IsLieRep s → IsLieIrreducible r → IsLieIrreducible s →
      FiniteDimensional ℂ V → AreLieEquivalent r s →
        ∃ φ₀ : V →ₗ[ℂ] W, φ₀ ≠ 0 ∧ IsLieEquivariant r s φ₀ ∧
          ∀ ψ : V →ₗ[ℂ] W, IsLieEquivariant r s ψ → ∃ c : ℂ, ψ = c • φ₀) := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · intro hρ hσ
    exact dichotomy (group_irred ρ hρ) (group_irred σ hσ)
  · intro hρ hdim
    exact scalar (group_irred ρ hρ)
  · intro hρ _ hdim
    exact multiples (group_irred ρ hρ)
  · intro _ _ hr hs
    exact dichotomy hr hs
  · intro _ hr hdim
    exact scalar hr
  · intro _ _ hr _ hdim
    exact multiples hr
