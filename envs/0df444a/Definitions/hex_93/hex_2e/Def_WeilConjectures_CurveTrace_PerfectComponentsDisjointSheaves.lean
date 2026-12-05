-- Prove2me | Definitions.hex_93.hex_2e.Def_WeilConjectures_CurveTrace_PerfectComponentsDisjointSheaves
-- name    : WeilConjectures_CurveTrace_PerfectComponentsDisjointSheaves
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T23:09:15.208623+00:00
-- url     : https://prove2.me/theorems/932e3881-8256-5c20-a679-547877f8ed5f
-- title:
--   Sheaves on a noetherian scheme split along connected components
-- statement:
--   For $Y$ noetherian: `componentCount`, `Index`, `enumeration`: its finitely many connected components; `piece`, `inclusion`: the open components, disjoint and covering; `componentFibreIso`: stalks at points of a component; `componentSheaf`, `sheafDecomposition`: $F\cong\bigoplus_i(\iota_i)_*\iota_i^{*}F$. A morphism is an isomorphism if it is so on every component.
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_e3.hex_33.Def_WeilConjectures_CurveTrace_PerfectComponentsGeometry

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Sheaves on a noetherian scheme split along connected components -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
namespace WeilConjectures.CurveTrace.ParallelComponents.Coproduct

variable (Y : Scheme.{0}) [IsNoetherian Y]
local instance perfectParallelComponentsDisjointSheavesFintype : Fintype (_root_.ConnectedComponents Y) := Fintype.ofFinite _

/-- The number of connected components. -/
def componentCount : ℕ := Fintype.card (_root_.ConnectedComponents Y)
/-- Indices of the connected components. -/
abbrev Index := Fin (componentCount Y)
/-- An enumeration of the connected components. -/
def enumeration : Index Y ≃ _root_.ConnectedComponents Y :=
  (Fintype.equivFin (_root_.ConnectedComponents Y)).symm

/-- A connected component as an open subscheme. -/
def piece (i : Index Y) : Y.Opens := componentOpen (enumeration Y i)
/-- The inclusion of a connected component. -/
abbrev inclusion (i : Index Y) : (piece Y i).toScheme ⟶ Y := (piece Y i).ι

theorem covers (y : Y) : ∃ i : Index Y, ∃ x : (piece Y i).toScheme, inclusion Y i x = y := by
  let i := (enumeration Y).symm (_root_.ConnectedComponents.mk y)
  have hi : _root_.ConnectedComponents.mk y = enumeration Y i := (Equiv.apply_symm_apply _ _).symm
  exact ⟨i, ⟨y, hi⟩, rfl⟩

theorem disjoint (i j : Index Y) (h : i ≠ j) :
    Disjoint (Set.range (inclusion Y i)) (Set.range (inclusion Y j)) := by
  rw [Scheme.Opens.range_ι, Scheme.Opens.range_ι]
  apply Set.disjoint_left.mpr
  intro y hi hj
  exact h ((enumeration Y).injective (hi.symm.trans hj))

theorem empty_pullback (i j : Index Y) (h : i ≠ j) :
    IsEmpty ↥(pullback (inclusion Y i) (inclusion Y j)) := by
  refine ⟨fun w => ?_⟩
  exact Set.disjoint_left.mp (disjoint Y i j h) ⟨pullback.fst (inclusion Y i) (inclusion Y j) w, rfl⟩
    ⟨pullback.snd (inclusion Y i) (inclusion Y j) w, by
      rw [← Scheme.Hom.comp_apply, ← pullback.condition, Scheme.Hom.comp_apply]⟩

/-- Stalks at a point of a component through restriction. -/
def componentFibreIso (i : Index Y) (x : (piece Y i).toScheme) :
    (Point.ulift.{0, 1} (Scheme.pointSmallEtale (geomPt _ x ≫ inclusion Y i))).sheafFiber
      (A := Ab.{1}) ≅ restr (inclusion Y i) ⋙ sf (Scheme.pointSmallEtale (geomPt _ x)) :=
  sheafFiberUliftIso _ ≪≫ sheafFiberPullbackIso (inclusion Y i) (geomPt _ x) ≪≫
    Functor.isoWhiskerRight (restrIsoPullback (inclusion Y i)).symm _

theorem isIso_of_component_restr {F H : SmallEtaleAbelianSheaf Y} (v : F ⟶ H)
    (hv : ∀ i : Index Y, IsIso ((restr (inclusion Y i)).map v)) : IsIso v := by
  let s := fun t : Σ i : Index Y, (piece Y i).toScheme => geomPt _ t.2 ≫ inclusion Y t.1
  have hs : ⋃ t, Set.range (s t) = Set.univ := by
    ext y
    simp only [Set.mem_iUnion, Set.mem_range, Set.mem_univ, iff_true]
    obtain ⟨i, x, rfl⟩ := covers Y y
    exact ⟨⟨i, x⟩, default, by change inclusion Y i (geomPt _ x default) = inclusion Y i x; rw [geomPt_default]⟩
  have hP := isConservative_pointSmallEtale_ulift s hs
  have ht : ∀ Φ : (ObjectProperty.ofObj (fun t : Σ i : Index Y, (piece Y i).toScheme =>
      Point.ulift.{0, 1} (Scheme.pointSmallEtale (s t)))).FullSubcategory,
      IsIso (Φ.obj.sheafFiber (A := Ab.{1}).map v) := by
    rintro ⟨_, ⟨⟨i, x⟩⟩⟩
    change IsIso ((Point.ulift.{0, 1} (Scheme.pointSmallEtale (geomPt _ x ≫ inclusion Y i))).sheafFiber.map v)
    rw [NatIso.isIso_map_iff (componentFibreIso Y i x)]
    change IsIso ((sf _).map ((restr (inclusion Y i)).map v))
    infer_instance
  exact (hP.jointlyReflectIsomorphisms Ab.{1}).isIso _

/-- The pushforward of the restriction to a component. -/
abbrev componentSheaf (F : SmallEtaleAbelianSheaf Y) (i : Index Y) :=
  (smallEtalePushforward (inclusion Y i)).obj ((restr (inclusion Y i)).obj F)

theorem unitDecomposition_isIso (F : SmallEtaleAbelianSheaf Y) :
    IsIso (biproduct.lift (f := componentSheaf Y F) (fun i : Index Y => (restrAdj (inclusion Y i)).unit.app F)) := by
  apply isIso_of_component_restr Y
  intro j
  refine isIso_map_biproduct_lift (restr (inclusion Y j)) _ _ j (fun i hij => ?_) ?_
  · have := empty_pullback Y j i hij.symm
    exact isZero_restr_pushforward (inclusion Y j) (inclusion Y i) _
  · have h := (restrAdj (inclusion Y j)).left_triangle_components F
    rw [← IsIso.inv_eq_of_inv_hom_id h]
    infer_instance

/-- A sheaf as the direct sum of its component pieces. -/
def sheafDecomposition (F : SmallEtaleAbelianSheaf Y) : F ≅ ⨁ (componentSheaf Y F) :=
  @asIso _ _ _ _
    (biproduct.lift (f := componentSheaf Y F) (fun i : Index Y => (restrAdj (inclusion Y i)).unit.app F))
    (unitDecomposition_isIso Y F)

end WeilConjectures.CurveTrace.ParallelComponents.Coproduct


