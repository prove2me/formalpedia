-- Prove2me | Definitions.hex_0f.hex_ed.Def_WeilConjectures_Betti_Artin_Components
-- name    : WeilConjectures_Betti_Artin_Components
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T14:38:35.172626+00:00
-- url     : https://prove2.me/theorems/0fed2f92-90d3-50f8-9299-f45985e3a5ba
-- title:
--   Connected components of a noetherian topological space are open and finite in number
-- statement:
--   Let $Y$ be a noetherian topological space. Each connected component is open; hence the space of connected components is discrete and finite (instances `discreteTopology_connectedComponents`, `finite_connectedComponents`). For an abelian group $M$, `ofComponents` and `locallyConstantEquiv` identify locally constant functions $Y\to M$ with functions on the connected components.
-- source:
--   Auxiliary material of this formalization (topology), with no single counterpart in the literature. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Connected components of a noetherian topological space are open and finite in number -/

open Topology TopologicalSpace

namespace FiniteFields.Betti.Artin

variable {Y : Type*} [TopologicalSpace Y]

theorem isOpen_connectedComponent_of_noetherian [NoetherianSpace Y] (x : Y) :
    IsOpen (connectedComponent x) := by
  have hfin := NoetherianSpace.finite_irreducibleComponents (α := Y)
  have hcl : IsClosed (⋃ Z ∈ {Z ∈ irreducibleComponents Y | Disjoint Z (connectedComponent x)}, Z) :=
    (hfin.subset fun Z hZ ↦ hZ.1).isClosed_biUnion fun Z hZ ↦ isClosed_of_mem_irreducibleComponents Z hZ.1
  convert hcl.isOpen_compl using 1
  ext y
  simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_ofPred_eq, not_exists]
  obtain ⟨Z, hZ, hyZ⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible {y}
    isIrreducible_singleton
  have hZy : Z ⊆ connectedComponent y :=
    hZ.1.isConnected.subset_connectedComponent
      (hyZ rfl)
  constructor
  · intro hy Z' hZ' hyZ'
    exact Set.disjoint_left.mp hZ'.2 hyZ' hy
  · intro h
    by_contra hy
    have hne : connectedComponent y ≠ connectedComponent x := fun e ↦
      hy (e ▸ mem_connectedComponent)
    exact h Z ⟨hZ, (connectedComponent_disjoint hne).mono_left hZy⟩ (hyZ rfl)

variable [NoetherianSpace Y]

/-- The connected components of a noetherian space form a discrete space. -/
instance discreteTopology_connectedComponents : DiscreteTopology (ConnectedComponents Y) := by
  rw [discreteTopology_iff_isOpen_singleton]
  intro c
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  rw [← ConnectedComponents.isQuotientMap_coe.isOpen_preimage, connectedComponents_preimage_singleton]
  exact isOpen_connectedComponent_of_noetherian x

/-- A noetherian space has finitely many connected components. -/
instance finite_connectedComponents : Finite (ConnectedComponents Y) := finite_of_compact_of_discrete

/-- A function on connected components, as a locally constant function. -/
def ofComponents (M : Type*) [AddCommGroup M] : (ConnectedComponents Y → M) →+ LocallyConstant Y M where
  toFun g := ⟨g ∘ (↑), (IsLocallyConstant.of_discrete g).comp_continuous
    ConnectedComponents.continuous_coe⟩
  map_zero' := rfl
  map_add' _ _ := rfl

theorem ofComponents_bijective (M : Type*) [AddCommGroup M] :
    Function.Bijective (ofComponents (Y := Y) M) := by
  refine ⟨fun g g' h ↦ funext fun c ↦ ?_, fun f ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    exact congrArg (fun φ : LocallyConstant Y M ↦ φ x) h
  · refine ⟨fun c ↦ f (Function.surjInv ConnectedComponents.surjective_coe c), ?_⟩
    apply LocallyConstant.ext
    intro x
    change f (Function.surjInv ConnectedComponents.surjective_coe (x : ConnectedComponents Y)) = f x
    have hx := Function.surjInv_eq ConnectedComponents.surjective_coe (x : ConnectedComponents Y)
    rw [ConnectedComponents.coe_eq_coe] at hx
    exact f.isLocallyConstant.apply_eq_of_isPreconnected isPreconnected_connectedComponent
      (hx ▸ mem_connectedComponent) mem_connectedComponent

/-- Locally constant functions on a noetherian space are functions on its connected components. -/
noncomputable def locallyConstantEquiv (M : Type*) [AddCommGroup M] :
    LocallyConstant Y M ≃+ (ConnectedComponents Y → M) :=
  (AddEquiv.ofBijective (ofComponents M) (ofComponents_bijective M)).symm

theorem locallyConstantEquiv_apply (M : Type*) [AddCommGroup M] (f : LocallyConstant Y M) (x : Y) :
    locallyConstantEquiv M f x = f x := by
  conv_rhs => rw [← (AddEquiv.ofBijective (ofComponents M) (ofComponents_bijective M)).apply_symm_apply f]
  rfl

end FiniteFields.Betti.Artin


