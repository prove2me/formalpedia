-- Prove2me | solution 1 for WeilConjectures.Etale.exists_standardEtale_lift_OSh
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:21:26.333089+00:00
-- url     : https://prove2.me/submissions/aa435946-00c6-4eab-b73a-74b11e9ba305

import Mathlib
import Definitions.hex_ed.hex_a2.Def_WeilConjectures_Etale_StrictHenselization

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.exists_standardEtale_lift_OSh`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Polynomial
open WeilConjectures.Etale

universe u

/-- Lifting points of a standard étale algebra to the strict henselization -/
theorem _root_.solution
    {S : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ S)
    {R : Type u} [CommRing R] [Algebra R (OSh s)] (P : StandardEtalePair R)
    (β : P.Ring →+* Ω)
    (hβ : β.comp (algebraMap R P.Ring) = (shToΩ s).hom.comp (algebraMap R (OSh s))) :
    ∃ χ : P.Ring →ₐ[R] OSh s, ∀ x, shToΩ s (χ x) = β x := by
  let F : (OSh s)[X] := P.f.map (algebraMap R (OSh s))
  have hF : F.Monic := P.monic_f.map _
  set b := β P.X with hbdef
  have heval (p : R[X]) :
      (p.map (algebraMap R (OSh s))).eval₂ (shToΩ s).hom b = β (aeval P.X p) := by
    rw [eval₂_map, ← hβ, aeval_def, hom_eval₂]
  have hb : F.eval₂ (shToΩ s).hom b = 0 := by
    rw [heval, P.hasMap_X.1, map_zero]
  have hgX : β (aeval P.X P.g) ≠ 0 := (P.hasMap_X.2.map β).ne_zero
  have hb' : F.derivative.eval₂ (shToΩ s).hom b ≠ 0 := by
    obtain ⟨p₁, p₂, n, hc⟩ := P.cond
    have hc' := congrArg (fun p ↦ β (aeval P.X p)) hc
    simp only [map_add, map_mul, map_pow, P.hasMap_X.1, zero_mul, add_zero] at hc'
    rw [derivative_map, heval]
    intro h0
    rw [h0, zero_mul] at hc'
    exact hgX (pow_eq_zero_iff'.mp hc'.symm).1
  obtain ⟨a, haroot, hab⟩ := exists_root_of_simple s F hF b hb hb'
  have hfa : aeval a P.f = 0 := by
    rw [aeval_def, eval₂_eq_eval_map]
    exact haroot
  have hga : IsUnit (aeval a P.g) := by
    rw [shToΩ_isUnit_iff]
    have : shToΩ s (aeval a P.g) = β (aeval P.X P.g) := by
      rw [aeval_def, ← heval, eval₂_map, hom_eval₂, hab]
    rw [this]
    exact hgX
  let χ := P.lift a ⟨hfa, hga⟩
  refine ⟨χ, ?_⟩
  let _ : Algebra R Ω := (β.comp (algebraMap R P.Ring)).toAlgebra
  let β' : P.Ring →ₐ[R] Ω := { β with commutes' := fun r ↦ rfl }
  let γ : P.Ring →ₐ[R] Ω :=
    { (shToΩ s).hom.comp χ.toRingHom with
      commutes' := fun r ↦ by
        change shToΩ s (χ (algebraMap R P.Ring r)) = β (algebraMap R P.Ring r)
        rw [χ.commutes]
        exact (congrArg (fun φ : R →+* Ω ↦ φ r) hβ).symm }
  have hγ : γ = β' := by
    apply P.hom_ext
    change shToΩ s (χ P.X) = β P.X
    rw [show χ P.X = a from P.lift_X a _, hab]
  intro x
  exact congrArg (fun φ : P.Ring →ₐ[R] Ω ↦ φ x) hγ
end

end
