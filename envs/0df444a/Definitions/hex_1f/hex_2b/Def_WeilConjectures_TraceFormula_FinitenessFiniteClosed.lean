-- Prove2me | Definitions.hex_1f.hex_2b.Def_WeilConjectures_TraceFormula_FinitenessFiniteClosed
-- name    : WeilConjectures_TraceFormula_FinitenessFiniteClosed
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T07:29:26.503458+00:00
-- url     : https://prove2.me/theorems/1f2bba46-655d-5d65-8cf3-81eef614a5cd
-- title:
--   Extending a stratification of a closed subscheme
-- statement:
--   For a closed immersion $i:Z\to X$ with $X$ noetherian, `closedStratification S` extends a constructible étale stratification $S$ of $Z$ to $X$ by adding the open complement of $Z$ as a stratum.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_96.hex_0c.Def_WeilConjectures_Etale_Excision
import Definitions.hex_23.hex_1b.Def_WeilConjectures_Etale_FiniteStrataStratification

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Extending a stratification of a closed subscheme -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Topology

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale

universe u

set_option backward.isDefEq.respectTransparency.types false

section Closed

variable {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]

/-- The stratification of `X` made of the strata of `S` (through `i`) and the complement of `Z`. -/
def closedStratification [TopologicalSpace.NoetherianSpace X]
    (S : ConstructibleEtaleStratification Z) : ConstructibleEtaleStratification X where
  ι := Option S.ι
  stratum o := Option.rec (openCompl i).toScheme S.stratum o
  map o := Option.rec (motive := fun o ↦ Option.rec (openCompl i).toScheme S.stratum o ⟶ X)
    (jCompl i) (fun k ↦ S.map k ≫ i) o
  map_isImmersion o := by
    cases o with
    | none => change IsImmersion (jCompl i); infer_instance
    | some k => change IsImmersion (S.map k ≫ i); infer_instance
  range_constructible' o := by
    cases o with
    | none => exact isConstructible_of_isLocallyClosed (jCompl i).isLocallyClosed_range
    | some k => exact isConstructible_of_isLocallyClosed (S.map k ≫ i).isLocallyClosed_range
  pairwise_disjoint' := by
    have hJ : Set.range (jCompl i) = (Set.range i)ᶜ := Scheme.Opens.range_ι _
    rintro (_ | k) (_ | l) hkl
    · exact absurd rfl hkl
    · refine Set.disjoint_left.2 fun x hx hx' ↦ ?_
      change x ∈ Set.range (jCompl i) at hx
      change x ∈ Set.range (S.map l ≫ i) at hx'
      rw [hJ] at hx
      obtain ⟨y, rfl⟩ := hx'
      exact hx ⟨_, rfl⟩
    · refine Set.disjoint_left.2 fun x hx hx' ↦ ?_
      change x ∈ Set.range (S.map k ≫ i) at hx
      change x ∈ Set.range (jCompl i) at hx'
      rw [hJ] at hx'
      obtain ⟨y, rfl⟩ := hx
      exact hx' ⟨_, rfl⟩
    · have hkl' : k ≠ l := fun h ↦ hkl (by rw [h])
      refine Set.disjoint_left.2 fun x hx hx' ↦ ?_
      change x ∈ Set.range (S.map k ≫ i) at hx
      change x ∈ Set.range (S.map l ≫ i) at hx'
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, hb⟩ := hx'
      simp only [Scheme.Hom.comp_apply] at hb
      have hab := i.isClosedEmbedding.injective hb
      exact Set.disjoint_left.1 (S.pairwise_disjoint hkl') ⟨a, rfl⟩ ⟨b, hab⟩
  iUnion_range' := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    rcases openCompl_cover i x with hx | ⟨z, rfl⟩
    · exact ⟨none, hx⟩
    · have hz : z ∈ ⋃ k, Set.range (S.map k) := by rw [S.iUnion_range]; trivial
      obtain ⟨k, y, rfl⟩ := Set.mem_iUnion.1 hz
      exact ⟨some k, y, rfl⟩

end Closed

end WeilConjectures.TraceFormula.Finiteness


