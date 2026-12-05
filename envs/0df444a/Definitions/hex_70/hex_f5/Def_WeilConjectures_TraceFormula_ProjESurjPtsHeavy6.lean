-- Prove2me | Definitions.hex_70.hex_f5.Def_WeilConjectures_TraceFormula_ProjESurjPtsHeavy6
-- name    : WeilConjectures_TraceFormula_ProjESurjPtsHeavy6
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T15:39:39.071494+00:00
-- url     : https://prove2.me/theorems/70f5860a-aeae-59d5-a561-d470172263cb
-- title:
--   Surjectivity on strict henselizations of schemes of finite type
-- statement:
--   For a perfect field $K$, `HasESurj` holds for every $K$-scheme locally of finite type (`hasESurj_of_lft`).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_15.hex_28.Def_WeilConjectures_TraceFormula_ProjESurjPtsHeavy1
import Definitions.hex_c9.hex_81.Def_WeilConjectures_TraceFormula_ProjESurjPtsHeavy5

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Surjectivity on strict henselizations of schemes of finite type -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Proj

open WeilConjectures.Etale WeilConjectures.Etale.ShStalk WeilConjectures.Etale.ProLim WeilConjectures.P1Proper WeilConjectures.P1Proper.OShLocal WeilConjectures.P1Proper.FFaith

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

theorem hasESurj_of_lft (K : Type) [Field K] [PerfectField K] {S : Scheme.{0}}
    (π : S ⟶ Spec (.of K)) [LocallyOfFiniteType π] : HasESurj S := by
  refine HasESurj.of_cover fun x ↦ ?_
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    S.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  let φ : CommRingCat.of K ⟶ Γ(S, U) := (Scheme.ΓSpecIso (.of K)).inv ≫ π.appLE ⊤ U le_top
  have hφ : φ.hom.FiniteType := by
    have h1 := HasRingHomProperty.appLE @LocallyOfFiniteType π inferInstance
      ⟨⊤, isAffineOpen_top _⟩ ⟨U, hU⟩ le_top
    exact h1.comp (RingHom.FiniteType.of_surjective _
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of K)).inv).2)
  let _ : Algebra K Γ(S, U) := φ.hom.toAlgebra
  have : Algebra.FiniteType K Γ(S, U) := hφ
  obtain ⟨u, hu⟩ : x ∈ Set.range (Scheme.Opens.ι U) := by rwa [Scheme.Opens.range_ι]
  refine ⟨Spec Γ(S, U), hU.isoSpec.inv ≫ (Scheme.Opens.ι U), inferInstance, ⟨hU.isoSpec.hom u, ?_⟩,
    hasESurj_spec K Γ(S, U)⟩
  rw [← Scheme.Hom.comp_apply, Iso.hom_inv_id_assoc, hu]

variable (K : Type) [Field K] [PerfectField K] {A : Type} [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] {U : Scheme.{0}} (g : U ⟶ Spec (.of A)) [LocallyOfFiniteType g]
  {Ω : Type} [Field Ω] [IsSepClosed Ω] (t : Spec (.of Ω) ⟶ Spec (.of A))

end WeilConjectures.TraceFormula.Proj


