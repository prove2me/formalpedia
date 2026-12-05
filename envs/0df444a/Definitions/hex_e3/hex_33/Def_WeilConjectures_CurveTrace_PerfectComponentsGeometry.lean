-- Prove2me | Definitions.hex_e3.hex_33.Def_WeilConjectures_CurveTrace_PerfectComponentsGeometry
-- name    : WeilConjectures_CurveTrace_PerfectComponentsGeometry
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T22:53:57.552049+00:00
-- url     : https://prove2.me/theorems/e333a148-2d76-53d8-bec2-d7b35cbc2863
-- title:
--   Automorphisms permute connected components
-- statement:
--   For a scheme $Z$: `componentPermutation`, `componentAction`: automorphisms act on connected components; for $Z$ noetherian, `componentOpen`: a component as an open (clopen, connected) subscheme, moved by automorphisms; `componentSchemeIso`: the induced isomorphism of components; $Z$ is the coproduct of its components.
-- source:
--   Auxiliary constructions of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_8a.hex_50.Def_FiniteFields_Schemes_GeneralFrobeniusNaturality
import Definitions.hex_61.hex_85.Def_WeilConjectures_CurveTrace_PerfectFrameCompactComplex
import Definitions.hex_be.hex_49.Def_WeilConjectures_Etale_BaseChange

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Automorphisms permute connected components -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
namespace WeilConjectures.CurveTrace.ParallelComponents

universe u
variable {Z : Scheme.{u}}

/-- The permutation of connected components induced by an automorphism. -/
def componentPermutation (a : Aut Z) : Equiv.Perm (_root_.ConnectedComponents Z) where
  toFun := a.hom.continuous.connectedComponentsMap
  invFun := a.inv.continuous.connectedComponentsMap
  left_inv i := by
    obtain ⟨x, rfl⟩ := _root_.ConnectedComponents.surjective_coe i
    change _root_.ConnectedComponents.mk ((a.hom ≫ a.inv) x) = _root_.ConnectedComponents.mk x
    rw [a.hom_inv_id]
    rfl
  right_inv i := by
    obtain ⟨x, rfl⟩ := _root_.ConnectedComponents.surjective_coe i
    change _root_.ConnectedComponents.mk ((a.inv ≫ a.hom) x) = _root_.ConnectedComponents.mk x
    rw [a.inv_hom_id]
    rfl

@[simp] theorem componentPermutation_mk (a : Aut Z) (x : Z) :
    componentPermutation a (_root_.ConnectedComponents.mk x) = _root_.ConnectedComponents.mk (a.hom x) := rfl

/-- The action of automorphisms on connected components. -/
def componentAction : Aut Z →* Equiv.Perm (_root_.ConnectedComponents Z) where
  toFun := componentPermutation
  map_one' := by
    ext i
    obtain ⟨x, rfl⟩ := _root_.ConnectedComponents.surjective_coe i
    rfl
  map_mul' a b := by
    ext i
    obtain ⟨x, rfl⟩ := _root_.ConnectedComponents.surjective_coe i
    rfl

variable [IsNoetherian Z]

/-- A connected component as an open subscheme. -/
def componentOpen (i : _root_.ConnectedComponents Z) : Z.Opens :=
  ⟨_root_.ConnectedComponents.mk ⁻¹' {i},
    (isOpen_discrete {i}).preimage _root_.ConnectedComponents.continuous_coe⟩

@[simp] theorem mem_componentOpen (i : _root_.ConnectedComponents Z) (x : Z) :
    x ∈ componentOpen i ↔ _root_.ConnectedComponents.mk x = i := Iff.rfl

theorem componentOpen_clopen (i : _root_.ConnectedComponents Z) :
    IsClopen (componentOpen i : Set Z) :=
  ⟨(isClosed_discrete {i}).preimage _root_.ConnectedComponents.continuous_coe, (componentOpen i).isOpen⟩

theorem componentOpen_image (a : Aut Z) (i : _root_.ConnectedComponents Z) :
    a.hom '' (componentOpen i : Set Z) = componentOpen (componentPermutation a i) := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    change _root_.ConnectedComponents.mk (a.hom y) = componentPermutation a i
    exact congrArg (componentPermutation a) hy
  · intro hx
    refine ⟨a.inv x, ?_, ?_⟩
    · change _root_.ConnectedComponents.mk (a.inv x) = i
      apply (componentPermutation a).injective
      change _root_.ConnectedComponents.mk ((a.inv ≫ a.hom) x) = componentPermutation a i
      rw [a.inv_hom_id]
      exact hx
    · change (a.inv ≫ a.hom) x = x
      rw [a.inv_hom_id]
      rfl

/-- The isomorphism between a component and its image under an automorphism. -/
def componentSchemeIso (a : Aut Z) (i : _root_.ConnectedComponents Z) :
    (componentOpen i).toScheme ≅ (componentOpen (componentPermutation a i)).toScheme :=
  IsOpenImmersion.isoOfRangeEq ((componentOpen i).ι ≫ a.hom)
    (componentOpen (componentPermutation a i)).ι (by
      change Set.range (a.hom ∘ (componentOpen i).ι) = _
      rw [Set.range_comp, Scheme.Opens.range_ι, componentOpen_image, Scheme.Opens.range_ι])

theorem componentSchemeIso_inclusion (a : Aut Z) (i : _root_.ConnectedComponents Z) :
    (componentSchemeIso a i).hom ≫ (componentOpen (componentPermutation a i)).ι =
      (componentOpen i).ι ≫ a.hom :=
  IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _

theorem componentOpen_connected (i : _root_.ConnectedComponents Z) :
    _root_.IsConnected (componentOpen i : Set Z) := by
  obtain ⟨x, rfl⟩ := _root_.ConnectedComponents.surjective_coe i
  change _root_.IsConnected (_root_.ConnectedComponents.mk ⁻¹' {_root_.ConnectedComponents.mk x})
  rw [connectedComponents_preimage_singleton]
  exact isConnected_connectedComponent

theorem componentSchemeDesc_isIso :
    IsIso (Sigma.desc (fun i : _root_.ConnectedComponents Z => (componentOpen i).ι)) := by
  have hi : IsOpenImmersion
      (Sigma.desc (fun i : _root_.ConnectedComponents Z => (componentOpen i).ι)) := by
    apply isOpenImmersion_sigmaDesc
    intro i j hij
    change Disjoint (Set.range (componentOpen i).ι) (Set.range (componentOpen j).ι)
    rw [Scheme.Opens.range_ι, Scheme.Opens.range_ι]
    apply Set.disjoint_left.mpr
    intro x hx hy
    exact hij (hx.symm.trans hy)
  apply isIso_of_isOpenImmersion_of_opensRange_eq_top
  apply top_unique
  intro x _
  change x ∈ Set.range (Sigma.desc (fun i : _root_.ConnectedComponents Z => (componentOpen i).ι))
  refine ⟨Sigma.ι (fun i : _root_.ConnectedComponents Z => (componentOpen i).toScheme)
    (_root_.ConnectedComponents.mk x) ⟨x, rfl⟩, ?_⟩
  simp only [← Scheme.Hom.comp_apply, Sigma.ι_desc]
  rfl

end WeilConjectures.CurveTrace.ParallelComponents


