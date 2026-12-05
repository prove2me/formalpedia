-- Prove2me | Definitions.hex_b7.hex_06.Def_WeilConjectures_TraceFormula_FinitenessNormalNagataRingHeavy
-- name    : WeilConjectures_TraceFormula_FinitenessNormalNagataRingHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T19:14:27.982997+00:00
-- url     : https://prove2.me/theorems/b706f8b9-36a8-5553-8f4f-f615963d3520
-- title:
--   Finiteness of integral closures over a finite type algebra over a field
-- statement:
--   Let $R$ be of finite type over a field $k$. If $S$ is a domain of finite type over $R$ (resp. reduced), the integral closure of $R$ in the fraction field of $S$ (resp. in its total ring of fractions) is finite over $R$ (`finite_integralClosure_of_isDomain`, `finite_integralClosure_of_isReduced`).
--
--   **Formalization Note.** Companion file of `WeilConjectures_TraceFormula_FinitenessNormalNagataRing`: it holds the results of that file whose proofs use separately published theorems (imported as statements), so that the main file stays free of them.
-- source:
--   Matsumura, Commutative Ring Theory, §32 (Nagata rings); not checked in the PDF. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_98.hex_89.Def_WeilConjectures_TraceFormula_FinitenessNormalNagataField
import Theorems.hex_cd.hex_59.Thm_WeilConjectures_TraceFormula_Finiteness_finite_integralClosure_of_isDomain_of_faithful

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Finiteness of integral closures over a finite type algebra over a field -/

noncomputable section

namespace WeilConjectures.TraceFormula.Finiteness

variable (k : Type) [Field k]

section Domain

attribute [local instance] FractionRing.liftAlgebra

theorem finite_integralClosure_of_isDomain (R : Type) [CommRing R] [Algebra k R]
    [Algebra.FiniteType k R] (S : Type) [CommRing S] [IsDomain S] [Algebra R S]
    [Algebra.FiniteType R S] :
    Module.Finite R (integralClosure R S) := by
  let R₀ : Subalgebra R S := (Algebra.ofId R S).range
  have hsurj : Function.Surjective (algebraMap R R₀) := fun ⟨_, ⟨r, rfl⟩⟩ ↦ ⟨r, rfl⟩
  let _ : Algebra k R₀ := ((algebraMap R R₀).comp (algebraMap k R)).toAlgebra
  have : IsScalarTower k R R₀ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.FiniteType R R₀ := .of_surjective (Algebra.ofId R R₀) hsurj
  have : Algebra.FiniteType k R₀ := .trans (inferInstance : Algebra.FiniteType k R) this
  have : Algebra.FiniteType R₀ S := .of_restrictScalars_finiteType R R₀ S
  have h₀ := finite_integralClosure_of_isDomain_of_faithful k R₀ S
  have : Module.Finite R R₀ := Module.Finite.of_surjective (Algebra.linearMap R R₀) hsurj
  have : Module.Finite R (integralClosure R₀ S) := Module.Finite.trans R₀ _
  have : Algebra.IsIntegral R R₀ := ⟨fun x ↦ by
    obtain ⟨r, rfl⟩ := hsurj x
    exact isIntegral_algebraMap⟩
  have heq : (integralClosure R S).toSubmodule =
      (integralClosure R₀ S).toSubmodule.restrictScalars R := by
    ext x
    change IsIntegral R x ↔ IsIntegral R₀ x
    exact ⟨fun h ↦ h.tower_top, fun h ↦ isIntegral_trans (A := R₀) x h⟩
  have hfg : (integralClosure R S).toSubmodule.FG := by
    rw [heq]
    exact Module.Finite.iff_fg.mp ‹Module.Finite R (integralClosure R₀ S)›
  exact Module.Finite.iff_fg.mpr hfg

end Domain

theorem finite_integralClosure_of_isReduced (R : Type) [CommRing R] [Algebra k R]
    [Algebra.FiniteType k R] (S : Type) [CommRing S] [IsReduced S] [Algebra R S]
    [Algebra.FiniteType R S] :
    Module.Finite R (integralClosure R S) := by
  have : IsNoetherianRing R := Algebra.FiniteType.isNoetherianRing k R
  have : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing R S
  have hfin := minimalPrimes.finite_of_isNoetherianRing S
  have : Fintype (minimalPrimes S) := hfin.fintype
  have hdom : ∀ q : minimalPrimes S, IsDomain (S ⧸ q.1) := fun q ↦
    Ideal.Quotient.isDomain_iff_prime _ |>.mpr q.2.1.1
  have : ∀ q : minimalPrimes S, Module.Finite R (integralClosure R (S ⧸ q.1)) := fun q ↦
    have := hdom q
    finite_integralClosure_of_isDomain k R (S ⧸ q.1)
  let ψ : integralClosure R S →ₗ[R] ∀ q : minimalPrimes S, integralClosure R (S ⧸ q.1) :=
    { toFun := fun x q ↦ ⟨Ideal.Quotient.mk q.1 x, by
        have := x.2.map (Ideal.Quotient.mkₐ R q.1)
        show IsIntegral R _
        simpa using this⟩
      map_add' := fun x y ↦ by ext; simp
      map_smul' := fun r x ↦ by ext; simp [Algebra.smul_def] }
  have hψ : Function.Injective ψ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have hq : ∀ q ∈ minimalPrimes S, (x : S) ∈ q := fun q hq' ↦ by
      have := congrArg (fun z ↦ ((z ⟨q, hq'⟩ : integralClosure R (S ⧸ q)) : S ⧸ q)) hx
      simpa [ψ, Ideal.Quotient.eq_zero_iff_mem] using this
    have hnil : (x : S) ∈ nilradical S := by
      rw [nilradical_eq_sInf, Submodule.mem_sInf]
      intro P hP
      have : Ideal.IsPrime P := hP
      obtain ⟨q, hq', hle⟩ := Ideal.exists_minimalPrimes_le (bot_le : ⊥ ≤ P)
      exact hle (hq q hq')
    exact Subtype.ext ((mem_nilradical.mp hnil).eq_zero)
  exact Module.Finite.of_injective ψ hψ

end WeilConjectures.TraceFormula.Finiteness


