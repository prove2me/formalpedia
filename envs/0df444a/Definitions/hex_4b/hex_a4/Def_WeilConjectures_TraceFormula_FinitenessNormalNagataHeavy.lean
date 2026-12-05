-- Prove2me | Definitions.hex_4b.hex_a4.Def_WeilConjectures_TraceFormula_FinitenessNormalNagataHeavy
-- name    : WeilConjectures_TraceFormula_FinitenessNormalNagataHeavy
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T15:39:42.582259+00:00
-- url     : https://prove2.me/theorems/4ba4e84b-fa79-5631-9771-9ad3b7b3fd37
-- title:
--   Finiteness of normalization over the projective line
-- statement:
--   Integral closures of affine sections are finite (`finite_integralClosure_sections`), hence `NormalizationFiniteHyp` holds (`normalizationFiniteHyp`).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_87.hex_e2.Def_WeilConjectures_TraceFormula_FinitenessNormalHyp
import Definitions.hex_98.hex_89.Def_WeilConjectures_TraceFormula_FinitenessNormalNagataField
import Theorems.hex_79.hex_53.Thm_WeilConjectures_TraceFormula_Finiteness_finite_integralClosure_of_injective

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Finiteness of normalization over the projective line -/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.ProjLine

set_option backward.isDefEq.respectTransparency.types false

theorem finite_integralClosure_sections (k : Type) [Field k] (B : Type) [CommRing B]
    [Algebra k B] [Algebra.FiniteType k B] {X : Scheme.{0}} (f : X ⟶ P1 B) [IsReduced X]
    [LocallyOfFiniteType f] [QuasiCompact f] {U : (P1 B).Opens} (hU : IsAffineOpen U) :
    letI := (f.app U).hom.toAlgebra
    Module.Finite Γ(P1 B, U) (integralClosure Γ(P1 B, U) Γ(X, f ⁻¹ᵁ U)) := by
  let _ := (f.app U).hom.toAlgebra

  have hB : (algebraMap k B).FiniteType := RingHom.finiteType_algebraMap.mpr inferInstance
  have h1 : ((P1.π B).appLE ⊤ U le_top).hom.FiniteType :=
    HasRingHomProperty.appLE (P := @LocallyOfFiniteType) (P1.π B) inferInstance
      ⟨⊤, isAffineOpen_top _⟩ ⟨U, hU⟩ _
  have h2 : (Scheme.ΓSpecIso (.of B)).inv.hom.FiniteType :=
    RingHom.FiniteType.of_surjective _
      (Scheme.ΓSpecIso (.of B)).commRingCatIsoToRingEquiv.symm.surjective
  let φ0 : k →+* Γ(P1 B, U) :=
    ((P1.π B).appLE ⊤ U le_top).hom.comp ((Scheme.ΓSpecIso (.of B)).inv.hom.comp (algebraMap k B))
  have hφ0 : φ0.FiniteType := h1.comp (h2.comp hB)
  let _ := φ0.toAlgebra
  have : Algebra.FiniteType k Γ(P1 B, U) := hφ0

  obtain ⟨Us, hUs, hfin, heq⟩ := X.isBasis_affineOpens.exists_finite_of_isCompact
    (f.isCompact_preimage hU.isCompact)
  have : Finite Us := hfin.to_subtype
  have hle : ∀ V : Us, V.1 ≤ f ⁻¹ᵁ U := fun V ↦ heq ▸ le_sSup V.2
  let _ : ∀ V : Us, Algebra Γ(P1 B, U) Γ(X, V.1) := fun V ↦
    (f.appLE U V.1 (hle V)).hom.toAlgebra
  have : ∀ V : Us, Algebra.FiniteType Γ(P1 B, U) Γ(X, V.1) := fun V ↦
    HasRingHomProperty.appLE (P := @LocallyOfFiniteType) f inferInstance ⟨U, hU⟩
      ⟨V.1, hUs V.2⟩ (hle V)
  let φ : ∀ V : Us, Γ(X, f ⁻¹ᵁ U) →ₐ[Γ(P1 B, U)] Γ(X, V.1) := fun V ↦
    { (X.presheaf.map (homOfLE (hle V)).op).hom with
      commutes' := fun r ↦ by
        change (X.presheaf.map (homOfLE (hle V)).op).hom ((f.app U).hom r) =
          (f.appLE U V.1 (hle V)).hom r
        rw [← CommRingCat.comp_apply, Scheme.Hom.app_eq_appLE, Scheme.Hom.appLE_map] }
  refine WeilConjectures.TraceFormula.Finiteness.finite_integralClosure_of_injective k Γ(P1 B, U) Γ(X, f ⁻¹ᵁ U)
    (fun V : Us ↦ Γ(X, V.1)) φ fun s t h ↦ ?_
  exact X.sheaf.eq_of_locally_eq' (fun V : Us ↦ V.1) (f ⁻¹ᵁ U) (fun V ↦ homOfLE (hle V))
    (by rw [heq, sSup_eq_iSup']) s t h

theorem normalizationFiniteHyp : NormalizationFiniteHyp := by
  intro k _ B _ _ _ X f _ _ _ _
  rw [isFinite_iff]
  refine ⟨inferInstance, fun U hU ↦ ?_⟩
  rw [Scheme.Hom.fromNormalization_app f hU, CommRingCat.hom_comp]
  refine RingHom.Finite.comp ?_ ?_
  · exact RingHom.Finite.of_surjective _
      (f.normalizationObjIso hU).commRingCatIsoToRingEquiv.symm.surjective
  · let _ := (f.app U).hom.toAlgebra
    rw [CommRingCat.hom_ofHom, RingHom.finite_algebraMap]
    exact finite_integralClosure_sections k B f hU

end WeilConjectures.TraceFormula.Finiteness


