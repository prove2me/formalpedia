-- Prove2me | solution 1 for AlgebraicGeometry.units_quotient_pow_finite_of_isIntegral
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:57:57.411898+00:00
-- url     : https://prove2.me/submissions/0e894b8f-d5db-4f18-b750-1b1e73b2fbfe

import Mathlib
import Theorems.hex_b9.hex_b0.Thm_AlgebraicGeometry_units_quotient_constants_fg_of_isIntegral

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `AlgebraicGeometry.units_quotient_pow_finite_of_isIntegral`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.Scheme.BoundaryUnits

namespace AlgebraicGeometry

private theorem units_pow_surjective_of_isAlgClosed
    (k : Type u) [hk : Field k] [hclosed : IsAlgClosed k]
    (n : ℕ) (hn : 0 < n) : Function.Surjective (fun a : kˣ => a ^ n) := by
  intro a
  obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (a : k) hn
  have hb0 : b ≠ 0 := by
    intro hbz
    rw [hbz, zero_pow (Nat.ne_of_gt hn)] at hb
    exact a.ne_zero hb.symm
  refine ⟨Units.mk0 b hb0, ?_⟩
  apply Units.ext
  exact hb

/-- $\mathcal O(X)^\times/(\mathcal O(X)^\times)^n$ is finite -/
theorem _root_.solution
    (k : Type u) [hk : Field k] [hkclosed : IsAlgClosed k]
    (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of k))
    [hXint : IsIntegral X] [hf : LocallyOfFiniteType f]
    (n : ℕ) (hn : 0 < n) :
    Finite (Γ(X, ⊤)ˣ ⧸ (powMonoidHom (α := Γ(X, ⊤)ˣ) n).range) := by
  let G := Γ(X, ⊤)ˣ
  let C : Subgroup G := constantUnits k X f ⊤
  let P : Subgroup G := (powMonoidHom (α := G) n).range
  let a : kˣ →* G := Units.map (constantsRingHom k X f ⊤).toMonoidHom
  have hCP : C ≤ P := by
    intro x hx
    change x ∈ a.range at hx
    obtain ⟨t, rfl⟩ := hx
    obtain ⟨s, hs⟩ := units_pow_surjective_of_isAlgClosed k n hn t
    refine ⟨a s, ?_⟩
    change (a s) ^ n = a t
    rw [← map_pow]
    exact congrArg a hs
  let q : G ⧸ C →* G ⧸ P := QuotientGroup.map C P (MonoidHom.id G) hCP
  have hq : Function.Surjective q := by
    intro y
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
    exact ⟨(x : G ⧸ C), rfl⟩
  letI instFgSource : Group.FG (G ⧸ C) :=
    units_quotient_constants_fg_of_isIntegral k X f
  letI instFgTarget : Group.FG (G ⧸ P) := Group.fg_of_surjective hq
  exact CommGroup.finite_of_fg_isMulTorsion (G ⧸ P)
    (CommGroup.isMulTorsion_quotient_range_powMonoidHom G (Nat.ne_of_gt hn))

end AlgebraicGeometry
end

end
