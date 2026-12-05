-- Prove2me | solution 1 for WeilConjectures.GaloisCohomology.isZero_of_coinduced
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T18:52:07.422394+00:00
-- url     : https://prove2.me/submissions/907c60db-32dc-40c8-98be-5445cd049534

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.GaloisCohomology.isZero_of_coinduced`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

universe u

open CategoryTheory Limits

namespace WeilConjectures.GaloisCohomology

variable {k G : Type u} [CommRing k] [Group G]

/-- Coinduced representations are acyclic -/
theorem _root_.solution (X : Rep.{u} k G) {V : Type u} [AddCommGroup V] [Module k V]
    (π : X →ₗ[k] V) (hπ : Function.Bijective fun x : X ↦ fun g : G ↦ π (X.ρ g x)) (n : ℕ) :
    IsZero (groupCohomology X (n + 1)) := by
  let W : Rep.{u} k (⊥ : Subgroup G) := Rep.trivial k _ V
  let Φ : X →ₗ[k] (Representation.coindV (⊥ : Subgroup G).subtype W.ρ) :=
    { toFun x := ⟨fun g ↦ π (X.ρ g x), fun s h ↦ by
        obtain ⟨s, hs⟩ := s
        rw [Subgroup.mem_bot] at hs
        subst hs
        simp [W]⟩
      map_add' x y := by ext; simp
      map_smul' c x := by ext; simp }
  have hΦ : Function.Bijective Φ := by
    refine ⟨fun x y h ↦ hπ.1 (congrArg Subtype.val h), fun f ↦ ?_⟩
    obtain ⟨x, hx⟩ := hπ.2 f.1
    exact ⟨x, Subtype.ext hx⟩
  let e : X.ρ.Equiv (Representation.coind (⊥ : Subgroup G).subtype W.ρ) :=
    .mk (LinearEquiv.ofBijective Φ hΦ) fun g ↦ by
      ext x h
      change π (X.ρ h (X.ρ g x)) = π (X.ρ (h * g) x)
      rw [map_mul, Module.End.mul_apply]
  have iso : X ≅ Rep.coind (⊥ : Subgroup G).subtype W := Rep.mkIso e
  exact ((isZero_groupCohomology_succ_of_subsingleton W n).of_iso
    (groupCohomology.coindIso W (n + 1))).of_iso ((groupCohomology.functor k G (n + 1)).mapIso iso)

end WeilConjectures.GaloisCohomology
end

end
