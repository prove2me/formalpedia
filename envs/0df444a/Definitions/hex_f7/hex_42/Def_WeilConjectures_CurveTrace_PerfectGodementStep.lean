-- Prove2me | Definitions.hex_f7.hex_42.Def_WeilConjectures_CurveTrace_PerfectGodementStep
-- name    : WeilConjectures_CurveTrace_PerfectGodementStep
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T05:21:35.488644+00:00
-- url     : https://prove2.me/theorems/f742cb18-50c9-5a16-94b8-4082d946a964
-- title:
--   The Godement step of an étale sheaf
-- statement:
--   - `point X x`: the canonical geometric point over $x$ (a separable closure of $\kappa(x)$); `component X x`: the skyscraper at $x$ of the stalk there, additive (instance).
--   - `step X`: the product of all components, additive (instance); `unit X`: $F\to$ `step X F`, a monomorphism (instance) because the canonical points are conservative.
--   - The step and the cokernel of the unit are killed by $n$ when $F$ is, and $0\to F\to$ step $\to$ coker $\to0$ is short exact.
-- source:
--   SGA 4, tome 3 (M. Artin, A. Grothendieck, J.-L. Verdier, reedition), Exposé XVII, 4.2.1, Définition 4.2.2 and Proposition 4.2.3: Godement (canonical flasque) resolution relative to a conservative family of points, exact in the sheaf, with terms $k_*k^*$ and canonically split stalks, pp. 211-212 of the PDF. E. Freitag, R. Kiehl, Etale Cohomology and the Weil Conjecture, Ergebnisse 3. Folge 13, Springer, 1988, Chapter I, §12, proof of Theorem 12.15: the canonical Godement resolution, exact, flabby, injective when the stalks are injective, p. 129 (PDF p. 145). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_d1.hex_4d.Def_WeilConjectures_Etale_StalkwiseInjectivity

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The Godement step of an étale sheaf -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale

namespace WeilConjectures.CurveTrace.Godement

set_option backward.isDefEq.respectTransparency.types false

variable (X : Scheme.{0})

/-- The canonical geometric point over a point of a scheme. -/
abbrev point (x : X) := Scheme.pointSmallEtale (geomPt X x)

/-- The skyscraper sheaf of the stalk at a canonical point. -/
def component (x : X) : SmallEtaleAbelianSheaf X ⥤ SmallEtaleAbelianSheaf X :=
  sf (point X x) ⋙ (point X x).skyscraperSheafFunctor

/-- Skyscraper components are additive. Registered as an instance. -/
instance instAdditiveSmallEtaleAbelianSheafComponent (x : X) : (component X x).Additive := by
  have : (sf (point X x)).Additive := Functor.additive_of_preserves_binary_products _
  have : ((point X x).skyscraperSheafFunctor (A := Ab.{1})).Additive :=
    Functor.additive_of_preserves_binary_products _
  dsimp only [component]
  infer_instance

/-- The Godement step: the product of the skyscraper components over all points. -/
def step : SmallEtaleAbelianSheaf X ⥤ SmallEtaleAbelianSheaf X where
  obj F := ∏ᶜ fun x : X => (component X x).obj F
  map {F G} φ := Pi.lift fun x => Pi.π (fun x : X => (component X x).obj F) x ≫
    (component X x).map φ
  map_id F := by apply Pi.hom_ext; intro x; simp
  map_comp φ ψ := by apply Pi.hom_ext; intro x; simp

/-- The Godement step is additive. Registered as an instance. -/
instance instAdditiveSmallEtaleAbelianSheafStep : (step X).Additive where
  map_add := by
    intro F G φ ψ
    change (Pi.lift (fun x : X => Pi.π (fun x : X => (component X x).obj F) x ≫
      (component X x).map (φ + ψ))) =
      (Pi.lift (fun x : X => Pi.π (fun x : X => (component X x).obj F) x ≫
        (component X x).map φ)) +
      (Pi.lift (fun x : X => Pi.π (fun x : X => (component X x).obj F) x ≫
        (component X x).map ψ))
    apply Pi.hom_ext
    intro x
    rw [Preadditive.add_comp]
    simp only [Pi.lift_π, Functor.map_add, Preadditive.comp_add]

/-- The unit from a sheaf into its Godement step. -/
def unit : 𝟭 (SmallEtaleAbelianSheaf X) ⟶ step X where
  app F := Pi.lift fun x => (point X x).skyscraperSheafAdjunction.unit.app F
  naturality F G φ := by
    apply Pi.hom_ext
    intro x
    simp only [Functor.id_map, step, Category.assoc, Pi.lift_π, Pi.lift_π_assoc]
    exact (point X x).skyscraperSheafAdjunction.unit.naturality φ

theorem mono_fibre_unit (F : SmallEtaleAbelianSheaf X) (x : X) :
    Mono ((sf (point X x)).map ((unit X).app F)) := by
  let adj := (point X x).skyscraperSheafAdjunction (A := Ab.{1})
  have hm : Mono ((sf (point X x)).map (adj.unit.app F)) :=
    (SplitMono.mk _ (adj.left_triangle_components F)).mono
  let π := Pi.π (fun x : X => (component X x).obj F) x
  have h : (sf (point X x)).map ((unit X).app F) ≫ (sf (point X x)).map π =
      (sf (point X x)).map (adj.unit.app F) := by
    rw [← Functor.map_comp]
    change (sf (point X x)).map ((Pi.lift _) ≫ Pi.π _ x) = _
    rw [Pi.lift_π]
    rfl
  have : Mono ((sf (point X x)).map ((unit X).app F) ≫ (sf (point X x)).map π) := by
    rw [h]
    exact hm
  exact mono_of_mono _ ((sf (point X x)).map π)

/-- The Godement unit is a monomorphism. Registered as an instance. -/
instance unit_mono (F : SmallEtaleAbelianSheaf X) : Mono ((unit X).app F) := by
  have hcons := isConservative_pointSmallEtale_ulift (fun x : X => geomPt X x) (by
    ext y
    simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
    exact ⟨y, default, geomPt_default X y⟩)
  have key : ∀ Φ : (ObjectProperty.ofObj (fun x : X =>
      Point.ulift.{0, 1} (Scheme.pointSmallEtale (geomPt X x)))).FullSubcategory,
      Mono (Φ.obj.sheafFiber (A := Ab.{1}).map ((unit X).app F)) := by
    rintro ⟨_, ⟨x⟩⟩
    change Mono ((Point.ulift.{0, 1} (Scheme.pointSmallEtale (geomPt X x))).sheafFiber
      (A := Ab.{1}).map ((unit X).app F))
    rw [mono_map_iff_of_iso (sheafFiberUliftIso _)]
    exact mono_fibre_unit X F x
  exact (hcons.jointlyReflectMonomorphisms Ab.{1}).mono _

theorem nsmul_step {F : SmallEtaleAbelianSheaf X} {n : ℕ} (hn : n • 𝟙 F = 0) :
    n • 𝟙 ((step X).obj F) = 0 := by
  rw [← CategoryTheory.Functor.map_id, ← Functor.map_nsmul, hn, Functor.map_zero]

theorem nsmul_cokernel {F : SmallEtaleAbelianSheaf X} {n : ℕ} (hn : n • 𝟙 F = 0) :
    n • 𝟙 (cokernel ((unit X).app F)) = 0 := by
  rw [← cancel_epi (cokernel.π ((unit X).app F)), Preadditive.comp_nsmul, Category.comp_id,
    ← Category.id_comp (cokernel.π ((unit X).app F)), ← Preadditive.nsmul_comp,
    nsmul_step X hn, zero_comp, comp_zero]

theorem shortExact (F : SmallEtaleAbelianSheaf X) :
    (ShortComplex.mk ((unit X).app F) (cokernel.π ((unit X).app F))
      (cokernel.condition _)).ShortExact :=
  ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel _) inferInstance inferInstance

end WeilConjectures.CurveTrace.Godement


