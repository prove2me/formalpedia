-- Prove2me | Definitions.hex_49.hex_d3.Def_WeilConjectures_CurveTrace_PerfectGodementSectionInjective
-- name    : WeilConjectures_CurveTrace_PerfectGodementSectionInjective
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T09:55:01.3779+00:00
-- url     : https://prove2.me/theorems/49d3d472-f3c3-5a09-9793-2b1a3303580a
-- title:
--   Sections of Godement steps with injective stalks
-- statement:
--   `sectionFunctor X V`: sections over an étale $V$, additive and limit-preserving (instances); stalk functors at canonical points are additive (instance). If the stalks of $F$ are injective $\mathbb Z/n[G]$-modules, so are the sections of its skyscraper components and Godement step, and the stalks of its Godement step.
-- source:
--   SGA 4, tome 3 (M. Artin, A. Grothendieck, J.-L. Verdier, reedition), Exposé XVII, 4.2.1, Définition 4.2.2 and Proposition 4.2.3: Godement (canonical flasque) resolution relative to a conservative family of points, exact in the sheaf, with terms $k_*k^*$ and canonically split stalks, pp. 211-212 of the PDF. E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Ergebnisse 3. Folge 13, Springer, 1988, Chapter I, §12, proof of Theorem 12.15: the canonical Godement resolution, exact, flabby, injective when the stalks are injective, p. 129 (PDF p. 145). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_c5.hex_e8.Def_WeilConjectures_CurveTrace_ActionModulesFunctors
import Definitions.hex_e3.hex_52.Def_WeilConjectures_CurveTrace_ActionModulesProducts
import Definitions.hex_dd.hex_df.Def_WeilConjectures_CurveTrace_ActionModulesStalks
import Definitions.hex_f0.hex_e4.Def_WeilConjectures_CurveTrace_PerfectGodementFamilyExact

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Sections of Godement steps with injective stalks -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.Godement

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable (X : Scheme.{0})

/-- Sections over an étale object as a functor. -/
def sectionFunctor (V : X.Etaleᵒᵖ) : SmallEtaleAbelianSheaf X ⥤ Ab.{1} :=
  sheafToPresheaf (smallEtaleSiteTopology X) Ab.{1} ⋙ (evaluation X.Etaleᵒᵖ Ab.{1}).obj V

/-- Sections over an étale object are additive. Registered as an instance. -/
instance instAdditiveSmallEtaleAbelianSheafAbSectionFunctor (V : X.Etaleᵒᵖ) : (sectionFunctor X V).Additive := inferInstanceAs
  (sheafToPresheaf (smallEtaleSiteTopology X) Ab.{1} ⋙
    (evaluation X.Etaleᵒᵖ Ab.{1}).obj V).Additive

/-- Sections over an étale object preserve limits. Registered as an instance. -/
instance instPreservesLimitsOfSizeSmallEtaleAbelianSheafAbSectionFunctor (V : X.Etaleᵒᵖ) : PreservesLimitsOfSize.{0, 0} (sectionFunctor X V) :=
  inferInstanceAs (PreservesLimitsOfSize.{0, 0}
    (sheafToPresheaf (smallEtaleSiteTopology X) Ab.{1} ⋙
      (evaluation X.Etaleᵒᵖ Ab.{1}).obj V))

/-- The stalk at a canonical point is additive. Registered as an instance. -/
instance canonicalFibre_additive (x : X) : (sf (point X x)).Additive :=
  Functor.additive_of_preserves_binary_products _

variable (n : ℕ) (F : SmallEtaleAbelianSheaf X) (hF : n • 𝟙 F = 0)
  {G : Type} [Monoid G] (ρ : G →* End F)

theorem component_section_injective (x : X) (V : X.Etaleᵒᵖ)
    (hi : Injective (TorsionActions.throughModule (sf (point X x)) n F hF ρ)) :
    Injective (TorsionActions.throughModule (component X x ⋙ sectionFunctor X V) n F hF ρ) := by
  let B := (sf (point X x)).obj F
  let hB := TorsionActions.throughKilled (sf (point X x)) n F hF
  let σ := TorsionActions.throughAction (sf (point X x)) F ρ
  let c : Fan (fun _ : (point X x).fiber.obj V.unop => B) := limit.cone _
  exact ActionProducts.injective_of_product n (fun _ => B) (fun _ => hB) (fun _ => σ)
    c (TorsionActions.throughKilled (component X x ⋙ sectionFunctor X V) n F hF)
    (TorsionActions.throughAction (component X x ⋙ sectionFunctor X V) F ρ)
    (by
      intro g i
      change Limits.Pi.map (fun _ => σ g) ≫ Pi.π _ i = Pi.π _ i ≫ σ g
      exact Pi.map_π _ i)
    (limit.isLimit _) (fun _ => hi)

theorem step_section_injective (V : X.Etaleᵒᵖ)
    (hi : ∀ x, Injective (TorsionActions.throughModule (sf (point X x)) n F hF ρ)) :
    Injective (TorsionActions.throughModule (step X ⋙ sectionFunctor X V) n F hF ρ) := by
  let E := sectionFunctor X V
  let B := fun x : X => (component X x).obj F
  let C := fun x : X => E.obj (B x)
  let hC := fun x => TorsionActions.throughKilled (component X x ⋙ E) n F hF
  let σ := fun x => TorsionActions.throughAction (component X x ⋙ E) F ρ
  let c : Fan C := Fan.mk (E.obj ((step X).obj F))
    (fun x => E.map (Pi.π B x))
  let e : Discrete.functor B ⋙ E ≅ Discrete.functor C :=
    Discrete.natIso fun _ => Iso.refl _
  have hc' := (IsLimit.postcomposeHomEquiv e
    (E.mapCone (limit.cone (Discrete.functor B)))).symm
      (isLimitOfPreserves E (limit.isLimit (Discrete.functor B)))
  have hc : IsLimit c := hc'.ofIsoLimit
    (Cone.ext (Iso.refl _) (by rintro ⟨x⟩; simp [c, e]))
  exact ActionProducts.injective_of_product n C hC σ c
    (TorsionActions.throughKilled (step X ⋙ E) n F hF)
    (TorsionActions.throughAction (step X ⋙ E) F ρ)
    (by
      intro g x
      change E.map ((step X).map (ρ g)) ≫ E.map (Pi.π B x) =
        E.map (Pi.π B x) ≫ E.map ((component X x).map (ρ g))
      rw [← Functor.map_comp, ← Functor.map_comp]
      congr 1
      exact Pi.lift_π _ x)
    hc (fun x => component_section_injective X n F hF ρ x V (hi x))

variable [Finite (MonoidAlgebra (ZMod n) G)]

theorem step_fibre_injective (y : X)
    (hi : ∀ x, Injective (TorsionActions.throughModule (sf (point X x)) n F hF ρ)) :
    Injective (TorsionActions.throughModule (step X ⋙ sf (point X y)) n F hF ρ) := by
  let P := ((step X).obj F).obj
  let hP : n • 𝟙 P = 0 := congrArg (fun f : (step X).obj F ⟶ (step X).obj F => f.hom)
    (nsmul_step X hF)
  let σ : G →* End P :=
    ((sheafToPresheaf (smallEtaleSiteTopology X) Ab.{1}).mapEnd ((step X).obj F)).comp
      (((step X).mapEnd F).comp ρ)
  have hj (j : X.Etaleᵒᵖ) : Module.Injective (MonoidAlgebra (ZMod n) G)
      (TorsionActions.moduleObject n (P.obj j) (TorsionActions.sectionKilled n P hP j)
        (TorsionActions.sectionAction P σ j)) := by
    change Module.Injective (MonoidAlgebra (ZMod n) G)
      (TorsionActions.throughModule (step X ⋙ sectionFunctor X j) n F hF ρ)
    exact Module.injective_module_of_injective_object _ _
      (inj := step_section_injective X n F hF ρ j hi)
  change Injective (TorsionActions.fibreModule (point X y) n P hP σ)
  exact Module.injective_object_of_injective_module _
    (TorsionActions.fibreModule (point X y) n P hP σ)
    (inj := TorsionActions.fibre_injective (point X y) n P hP σ hj)

end WeilConjectures.CurveTrace.Godement


