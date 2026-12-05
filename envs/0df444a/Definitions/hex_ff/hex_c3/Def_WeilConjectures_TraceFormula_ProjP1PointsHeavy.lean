-- Prove2me | Definitions.hex_ff.hex_c3.Def_WeilConjectures_TraceFormula_ProjP1PointsHeavy
-- name    : WeilConjectures_TraceFormula_ProjP1PointsHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T22:02:42.460158+00:00
-- url     : https://prove2.me/theorems/ffc347e8-0705-5eeb-8785-b3160a1cd21f
-- title:
--   Residue fields of strict henselizations under closed immersions
-- statement:
--   Under a closed immersion (or a surjective ring map), the image of the residue field of the strict henselization is unchanged, and `kmapG g s'` is surjective.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Theorems.hex_bc.hex_05.Thm_WeilConjectures_TraceFormula_Proj_rho_surjective_of_surjective
import Definitions.hex_58.hex_7f.Def_WeilConjectures_TraceFormula_ProjP1Points

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Residue fields of strict henselizations under closed immersions -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.TraceFormula.Proj

open WeilConjectures.Etale WeilConjectures.Etale.ShStalk WeilConjectures.ProjLine WeilConjectures.P1Proper WeilConjectures.TraceFormula.Finiteness

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

attribute [local instance] ULift.algebra'

section Residue

variable {Ω : Type} [Field Ω] [IsSepClosed Ω]

lemma range_shToΩ_subset_of_surjective {R R₀ : CommRingCat.{0}} (φ : R ⟶ R₀)
    (hφ : Function.Surjective φ.hom) (z : Spec (.of Ω) ⟶ Spec R₀) :
    Set.range (shToΩ z) ⊆ Set.range (shToΩ (z ≫ Spec.map φ)) := by
  rintro _ ⟨y, rfl⟩
  obtain ⟨x, rfl⟩ := WeilConjectures.TraceFormula.Proj.rho_surjective_of_surjective φ hφ z y
  exact ⟨x, by rw [← CommRingCat.comp_apply, rho_shToΩ]⟩

lemma range_shToΩ_subset_of_isClosedImmersion {X' X : Scheme.{0}} (g : X' ⟶ X)
    [IsClosedImmersion g] (s' : Spec (.of Ω) ⟶ X') :
    Set.range (shToΩ s') ⊆ Set.range (shToΩ (s' ≫ g)) := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (g (s' default))) isOpen_univ
  have hV : IsAffineOpen (g ⁻¹ᵁ U) := hU.preimage g
  obtain ⟨v, hv⟩ : s' default ∈ Set.range hV.fromSpec := by
    rw [IsAffineOpen.range_fromSpec]
    exact hxU
  obtain ⟨l, rfl, -⟩ := Scheme.exists_fac_of_etale_of_isSepClosed hV.fromSpec s' v hv
  let φ := g.appLE U (g ⁻¹ᵁ U) le_rfl
  have hφ : Function.Surjective φ.hom := by
    rw [show φ = g.app U from (Scheme.Hom.app_eq_appLE g).symm]
    exact g.app_surjective U hU
  have hsq : (l ≫ Spec.map φ) ≫ hU.fromSpec = (l ≫ hV.fromSpec) ≫ g := by
    rw [Category.assoc, Category.assoc, IsAffineOpen.SpecMap_appLE_fromSpec]
  rw [range_shToΩ_of_etale, ← hsq, range_shToΩ_of_etale]
  exact range_shToΩ_subset_of_surjective φ hφ l

variable {X' X : Scheme.{0}} (g : X' ⟶ X) (s' : Spec (.of Ω) ⟶ X')

lemma surjective_kmapG [IsClosedImmersion g] : Function.Surjective (kmapG g s') := by
  intro y
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨a, ha⟩ := range_shToΩ_subset_of_isClosedImmersion g s' ⟨b, rfl⟩
  refine ⟨IsLocalRing.residue _ a, ?_⟩
  change IsLocalRing.ResidueField.map _ (IsLocalRing.residue _ a) = IsLocalRing.residue _ b
  rw [IsLocalRing.ResidueField.map_residue]
  refine Ideal.Quotient.eq.mpr ?_
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, shToΩ_isUnit_iff, not_not, map_sub,
    ← CommRingCat.comp_apply, rho_shToΩ, ha, sub_self]

end Residue

section Geom

variable {W Y : Scheme.{0}} {f : Y ⟶ W} [QuasiCompact f] [QuasiSeparated f]
  {q : Y ⟶ P1 (ULift.{0} ℤ)} {c : W ⟶ SZ} (hY : IsPullback q f (P1.π (ULift.{0} ℤ)) c)
  {Ω : Type} [Field Ω] [IsSepClosed Ω] (s : Spec (.of Ω) ⟶ W)

variable {W' Y' : Scheme.{0}} {f' : Y' ⟶ W'} [QuasiCompact f'] [QuasiSeparated f'] {g : W' ⟶ W} {g' : Y' ⟶ Y}
  (h : IsPullback g' f' f g) (s' : Spec (.of Ω) ⟶ W')

end Geom

end WeilConjectures.TraceFormula.Proj


