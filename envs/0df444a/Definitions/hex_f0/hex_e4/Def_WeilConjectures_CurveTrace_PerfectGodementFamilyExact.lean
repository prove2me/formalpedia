-- Prove2me | Definitions.hex_f0.hex_e4.Def_WeilConjectures_CurveTrace_PerfectGodementFamilyExact
-- name    : WeilConjectures_CurveTrace_PerfectGodementFamilyExact
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T09:21:16.526336+00:00
-- url     : https://prove2.me/theorems/f0e45211-c857-551d-8754-cb379e23de8c
-- title:
--   Exactness of stalk families and skyscraper products
-- statement:
--   Taking stalk families preserves finite limits and colimits and is additive; the product of skyscrapers is a right adjoint, additive, preserves epimorphisms, homology and finite colimits (instances).
-- source:
--   SGA 4, tome 3 (M. Artin, A. Grothendieck, J.-L. Verdier, reedition), Exposé XVII, 4.2.1, Définition 4.2.2 and Proposition 4.2.3: Godement (canonical flasque) resolution relative to a conservative family of points, exact in the sheaf, with terms $k_*k^*$ and canonically split stalks, pp. 211-212 of the PDF. E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Ergebnisse 3. Folge 13, Springer, 1988, Chapter I, §12, proof of Theorem 12.15: the canonical Godement resolution, exact, flabby, injective when the stalks are injective, p. 129 (PDF p. 145). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_96.hex_46.Def_WeilConjectures_CurveTrace_PerfectGodementFamily

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Exactness of stalk families and skyscraper products -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.Godement

set_option backward.isDefEq.respectTransparency false

variable (X : Scheme.{0})

/-- Stalk families preserve finite limits. Registered as an instance. -/
instance fibres_preservesFiniteLimits : PreservesFiniteLimits (fibres X) where
  preservesFiniteLimits J _ _ := preservesLimitsOfShape_of_evaluation _ _ fun ⟨x⟩ => by
    change PreservesLimitsOfShape J (sf (point X x))
    infer_instance

/-- Stalk families preserve finite colimits. Registered as an instance. -/
instance fibres_preservesFiniteColimits : PreservesFiniteColimits (fibres X) where
  preservesFiniteColimits J _ _ := preservesColimitsOfShape_of_evaluation _ _ fun ⟨x⟩ => by
    change PreservesColimitsOfShape J (sf (point X x))
    infer_instance

/-- Stalk families are additive. Registered as an instance. -/
instance fibres_additive : (fibres X).Additive :=
  Functor.additive_of_preserves_binary_products _

/-- Products of skyscrapers form a right adjoint. Registered as an instance. -/
instance familySkyscrapers_isRightAdjoint : (familySkyscrapers X).IsRightAdjoint :=
  (familyAdjunction X).isRightAdjoint

/-- Products of skyscrapers are additive. Registered as an instance. -/
instance familySkyscrapers_additive : (familySkyscrapers X).Additive :=
  Functor.additive_of_preserves_binary_products _

theorem familySkyscrapers_epi_app {M N : Discrete X ⥤ Ab.{1}}
    (φ : M ⟶ N) [Epi φ] (V : X.Etaleᵒᵖ) :
    Epi (((familySkyscrapers X).map φ).hom.app V) := by
  let E := sheafToPresheaf (smallEtaleSiteTopology X) Ab.{1} ⋙
    (evaluation X.Etaleᵒᵖ Ab.{1}).obj V
  let A := fun x : X => (point X x).skyscraperSheafFunctor.obj (M.obj ⟨x⟩)
  let B := fun x : X => (point X x).skyscraperSheafFunctor.obj (N.obj ⟨x⟩)
  let ψ := fun x : X => (point X x).skyscraperSheafFunctor.map (φ.app ⟨x⟩)
  have hx (x : X) : Epi (E.map (ψ x)) := by
    change Epi (Limits.Pi.map (fun _ : (point X x).fiber.obj V.unop => φ.app ⟨x⟩))
    exact epi_product_map _
  have h : E.map ((familySkyscrapers X).map φ) ≫ piComparison E B =
      piComparison E A ≫ Limits.Pi.map (fun x => E.map (ψ x)) := by
    apply Pi.hom_ext
    intro x
    simp [familySkyscrapers, ψ, A, B, ← Functor.map_comp]
  have : Epi (E.map ((familySkyscrapers X).map φ) ≫ piComparison E B) := by
    rw [h]
    have : Epi (Limits.Pi.map (fun x => E.map (ψ x))) := epi_product_map _
    exact epi_comp _ (Limits.Pi.map (fun x => E.map (ψ x)))
  exact (epi_comp_iff_of_isIso _ (piComparison E B)).1 this

/-- Products of skyscrapers preserve epimorphisms. Registered as an instance. -/
instance familySkyscrapers_preservesEpimorphisms :
    (familySkyscrapers X).PreservesEpimorphisms where
  preserves φ _ := by
    have (V : X.Etaleᵒᵖ) : Epi (((familySkyscrapers X).map φ).hom.app V) :=
      familySkyscrapers_epi_app X φ V
    have : Epi ((familySkyscrapers X).map φ).hom := NatTrans.epi_of_epi_app _
    infer_instance

/-- Products of skyscrapers preserve homology. Registered as an instance. -/
instance familySkyscrapers_preservesHomology : (familySkyscrapers X).PreservesHomology :=
  Functor.preservesHomology_of_preservesEpis_and_kernels _

/-- Products of skyscrapers preserve finite colimits. Registered as an instance. -/
instance familySkyscrapers_preservesFiniteColimits :
    PreservesFiniteColimits (familySkyscrapers X) :=
  Functor.preservesFiniteColimits_of_preservesHomology _

end WeilConjectures.CurveTrace.Godement


