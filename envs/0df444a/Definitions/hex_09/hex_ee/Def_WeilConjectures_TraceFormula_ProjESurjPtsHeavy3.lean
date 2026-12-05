-- Prove2me | Definitions.hex_09.hex_ee.Def_WeilConjectures_TraceFormula_ProjESurjPtsHeavy3
-- name    : WeilConjectures_TraceFormula_ProjESurjPtsHeavy3
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T14:50:25.368557+00:00
-- url     : https://prove2.me/theorems/09ee206e-6681-5574-b0a1-1dfc5fe9c257
-- title:
--   Surjectivity on strict henselizations: closed subschemes
-- statement:
--   `HasESurj` passes to closed subschemes (`HasESurj.of_isClosedImmersion`).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_15.hex_28.Def_WeilConjectures_TraceFormula_ProjESurjPtsHeavy1
import Definitions.hex_34.hex_cd.Def_WeilConjectures_TraceFormula_ProjESurjPtsHeavy2

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Surjectivity on strict henselizations: closed subschemes -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Proj

open WeilConjectures.Etale WeilConjectures.Etale.ShStalk WeilConjectures.Etale.ProLim WeilConjectures.P1Proper WeilConjectures.P1Proper.OShLocal WeilConjectures.P1Proper.FFaith

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

namespace HasESurj

theorem of_isClosedImmersion_of_isAffine {Z X : Scheme.{0}} (i : Z ⟶ X) [IsClosedImmersion i]
    [IsAffine X] (h : HasESurj X) : HasESurj Z := by
  obtain ⟨hZ, hs⟩ := IsClosedImmersion.isAffine_surjective_of_isAffine i
  have h1 : HasESurj (Spec Γ(X, ⊤)) := of_etale X.isoSpec.inv h
  exact of_etale Z.isoSpec.hom (of_surjective i.appTop hs h1)

theorem of_isClosedImmersion {Z X : Scheme.{0}} (i : Z ⟶ X) [IsClosedImmersion i]
    (h : HasESurj X) : HasESurj Z := by
  refine of_cover fun z ↦ ?_
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (i z)) isOpen_univ
  have : IsAffine U := hU
  obtain ⟨u, hu⟩ : i z ∈ Set.range (Scheme.Opens.ι U) := by rwa [Scheme.Opens.range_ι]
  obtain ⟨w, hw, -⟩ := Scheme.Pullback.exists_preimage_pullback z u hu.symm
  exact ⟨pullback i (Scheme.Opens.ι U), pullback.fst _ _, inferInstance, ⟨w, hw⟩,
    of_isClosedImmersion_of_isAffine (pullback.snd i (Scheme.Opens.ι U)) (of_etale (Scheme.Opens.ι U) h)⟩

end HasESurj

variable (K : Type) [Field K] [PerfectField K] {A : Type} [CommRing A] [Algebra K A]
  [Algebra.FiniteType K A] {U : Scheme.{0}} (g : U ⟶ Spec (.of A)) [LocallyOfFiniteType g]
  {Ω : Type} [Field Ω] [IsSepClosed Ω] (t : Spec (.of Ω) ⟶ Spec (.of A))

end WeilConjectures.TraceFormula.Proj


