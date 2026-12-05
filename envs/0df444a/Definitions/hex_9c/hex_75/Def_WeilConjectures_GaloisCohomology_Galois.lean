-- Prove2me | Definitions.hex_9c.hex_75.Def_WeilConjectures_GaloisCohomology_Galois
-- name    : WeilConjectures_GaloisCohomology_Galois
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-01T15:14:08.577664+00:00
-- url     : https://prove2.me/theorems/9c75c5c6-ad26-53a0-bddb-8112a5b2f363
-- title:
--   Units of Galois extensions: Hilbert 90, restriction to subgroups and invariants
-- statement:
--   Let $E/F$ be a finite extension of fields; $E^\times$ is a representation of $\operatorname{Aut}_F(E)$ (`Rep.ofAlgebraAutOnUnits F E`).
--
--   - `isZero_H1_units`: $H^1(\operatorname{Aut}_F(E),E^\times)=0$ (Hilbert's Theorem 90, from Mathlib).
--   - `isZero_fixingSubgroup_iff`: for an intermediate field $M$, the cohomology of $E^\times$ restricted to the subgroup fixing $M$ vanishes in degree $n$ if and only if $H^n(\operatorname{Aut}_M(E),E^\times)$ does.
--   - `invariantsEquiv`: for a subgroup $H$, the $H$-invariants of $E^\times$ are the units of the fixed field $E^H$.
-- source:
--   J. S. Milne, Lectures on Étale Cohomology (v2.21, 2013), Section 11, Hilbert's Theorem 90, and Proposition 13.6, proof of (b), p. 80, 87. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_1d.hex_40.Def_WeilConjectures_GaloisCohomology_Cyclic
import Definitions.hex_09.hex_2c.Def_WeilConjectures_GaloisCohomology_Inflation

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Units of Galois extensions: Hilbert 90, restriction to subgroups and invariants -/

noncomputable section

open CategoryTheory Limits Additive Rep

namespace WeilConjectures.GaloisCohomology

variable {F E : Type} [Field F] [Field E] [Algebra F E]

theorem isZero_H1_units [FiniteDimensional F E] :
    IsZero (groupCohomology (Rep.ofAlgebraAutOnUnits F E) 1) :=
  ModuleCat.isZero_of_subsingleton _

section Transport

@[simp]
lemma units_ρ_apply (h : Gal(E/F)) (v : Additive Eˣ) :
    ((toMul ((Rep.ofAlgebraAutOnUnits F E).ρ h v) : Eˣ) : E) = h ((toMul v : Eˣ) : E) := rfl

theorem isZero_fixingSubgroup_iff (M : IntermediateField F E) (n : ℕ) :
    IsZero (groupCohomology (Rep.res M.fixingSubgroup.subtype (Rep.ofAlgebraAutOnUnits F E)) n) ↔
      IsZero (groupCohomology (Rep.ofAlgebraAutOnUnits M E) n) := by
  let e := groupCohomology.mapIso (IntermediateField.fixingSubgroupEquiv M)
    (B := Rep.res M.fixingSubgroup.subtype (Rep.ofAlgebraAutOnUnits F E))
    (A := Rep.ofAlgebraAutOnUnits M E) (LinearEquiv.refl ℤ (Additive Eˣ))
    (fun g ↦ by
      ext x
      apply Units.ext
      rfl) n
  exact ⟨fun h ↦ h.of_iso e.symm, fun h ↦ h.of_iso e⟩

lemma mem_fixedField_of_invariants (H : Subgroup Gal(E/F))
    (v : Representation.invariants ((Rep.ofAlgebraAutOnUnits F E).ρ.comp H.subtype)) :
    ((toMul v.1 : Eˣ) : E) ∈ IntermediateField.fixedField H := by
  rintro ⟨h, hh⟩
  have := congrArg (fun z ↦ ((toMul z : Eˣ) : E)) (v.2 ⟨h, hh⟩)
  exact this

/-- The invariants of a subgroup `H` acting on the units of `E` are the units of the fixed field of `H`. -/
def invariantsEquiv (H : Subgroup Gal(E/F)) :
    Representation.invariants ((Rep.ofAlgebraAutOnUnits F E).ρ.comp H.subtype) ≃ₗ[ℤ]
      Additive (IntermediateField.fixedField H)ˣ :=
  AddEquiv.toIntLinearEquiv
    { toFun v := ofMul (Units.mk0 ⟨_, mem_fixedField_of_invariants H v⟩
        (by simp [Subtype.ext_iff]))
      invFun w := ⟨ofMul (Units.map (IntermediateField.fixedField H).val.toMonoidHom (toMul w)),
        fun h ↦ by
          apply toMul.injective
          apply Units.ext
          exact ((toMul w : (IntermediateField.fixedField H)ˣ) :
            IntermediateField.fixedField H).2 h⟩
      left_inv v := by
        apply Subtype.ext
        apply toMul.injective
        apply Units.ext
        rfl
      right_inv w := by
        apply toMul.injective
        apply Units.ext
        rfl
      map_add' v w := by
        apply toMul.injective
        apply Units.ext
        rfl }

end Transport

end WeilConjectures.GaloisCohomology


