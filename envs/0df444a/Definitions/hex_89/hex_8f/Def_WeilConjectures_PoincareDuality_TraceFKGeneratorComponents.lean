-- Prove2me | Definitions.hex_89.hex_8f.Def_WeilConjectures_PoincareDuality_TraceFKGeneratorComponents
-- name    : WeilConjectures_PoincareDuality_TraceFKGeneratorComponents
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-03T02:16:49.527805+00:00
-- url     : https://prove2.me/theorems/898f17d7-4018-4ded-bf27-6c8ed450c234
-- title:
--   Connected components of an étale object
-- statement:
--   Locally noetherian schemes are locally connected; the connected components of an étale object $V$ are étale objects, mono, disjoint and covering.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_12.hex_08.Def_WeilConjectures_PoincareDuality_TraceFKCompactCoproduct
import Definitions.hex_2a.hex_44.Def_WeilConjectures_PoincareDuality_TraceFKGeneratorDisjoint

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Connected components of an étale object -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale.TorsionColim
open scoped AlgebraicGeometry

namespace WeilConjectures.PoincareDuality.TraceFK

theorem locallyConnected_of_locallyNoetherian (X : Scheme.{0}) [IsLocallyNoetherian X] :
    LocallyConnectedSpace X := by
  rw [locallyConnectedSpace_iff_subsets_isOpen_isConnected]
  intro x S hS
  obtain ⟨V, hVS, hV, hxV⟩ := mem_nhds_iff.mp hS
  obtain ⟨_, ⟨O, hO, rfl⟩, hxO, hOV⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open hxV hV
  have : IsNoetherianRing Γ(X, O) := IsLocallyNoetherian.component_noetherian ⟨O, hO⟩
  have : TopologicalSpace.NoetherianSpace ↥(O : Set X) := noetherianSpace_of_isAffineOpen O hO
  let y : ↥(O : Set X) := ⟨x, hxO⟩
  let C := connectedComponent y
  refine ⟨Subtype.val '' C, ?_, ?_, ⟨y, mem_connectedComponent, rfl⟩,
    isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn⟩
  · rintro _ ⟨z, _, rfl⟩
    exact hVS (hOV z.2)
  · exact O.isOpen.isOpenMap_subtype_val _
      (FiniteFields.Betti.Artin.isOpen_connectedComponent_of_noetherian y)

variable {U P : Scheme.{0}} (j : U ⟶ P) [IsOpenImmersion j] [CompactSpace P]
  [QuasiSeparatedSpace P] (r : ℕ) (V : U.Etale) [IsLocallyNoetherian V.left]

/-- A connected component of `V`, as an open. -/
private def generatorComponentOpen (c : _root_.ConnectedComponents V.left) : V.left.Opens := by
  haveI := locallyConnected_of_locallyNoetherian V.left
  exact ⟨_root_.ConnectedComponents.mk ⁻¹' {c},
    (isOpen_discrete _).preimage _root_.ConnectedComponents.continuous_coe⟩

/-- A connected component of `V`, as an étale object. -/
def generatorComponent (c : _root_.ConnectedComponents V.left) : U.Etale := by
  haveI : Etale V.hom := V.prop
  exact MorphismProperty.Over.mk ⊤ ((generatorComponentOpen V c).ι ≫ V.hom) inferInstance

/-- The inclusion of a connected component into `V`. -/
def generatorComponentι (c : _root_.ConnectedComponents V.left) :
    generatorComponent V c ⟶ V :=
  MorphismProperty.Over.homMk (generatorComponentOpen V c).ι rfl trivial

theorem generatorComponent_cover :
    ⋃ c, Set.range (generatorComponentι V c).left = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  refine Set.mem_iUnion.2 ⟨_root_.ConnectedComponents.mk x, ?_⟩
  change x ∈ Set.range (generatorComponentOpen V (_root_.ConnectedComponents.mk x)).ι
  rw [Scheme.Opens.range_ι]
  exact rfl

theorem generatorComponent_mono (c : _root_.ConnectedComponents V.left) :
    Mono (generatorComponentι V c) := by
  constructor
  intro Z a b h
  apply MorphismProperty.Over.Hom.ext
  apply (cancel_mono (generatorComponentOpen V c).ι).1
  exact congrArg (fun f ↦ f.left) h

theorem generatorComponent_disjoint (c d : _root_.ConnectedComponents V.left) (hne : c ≠ d)
    (T : U.Etale) (a : T ⟶ generatorComponent V c) (b : T ⟶ generatorComponent V d)
    (h : a ≫ generatorComponentι V c = b ≫ generatorComponentι V d) : IsEmpty T.left := by
  constructor
  intro x
  have he : (generatorComponentOpen V c).ι (a.left x) =
      (generatorComponentOpen V d).ι (b.left x) :=
    congrArg (fun m ↦ m.left x) h
  have hc : _root_.ConnectedComponents.mk ((generatorComponentOpen V c).ι (a.left x)) = c := by
    exact (a.left x).2
  have hd : _root_.ConnectedComponents.mk ((generatorComponentOpen V d).ι (b.left x)) = d := by
    exact (b.left x).2
  exact hne (hc.symm.trans ((congrArg _root_.ConnectedComponents.mk he).trans hd))

end WeilConjectures.PoincareDuality.TraceFK


