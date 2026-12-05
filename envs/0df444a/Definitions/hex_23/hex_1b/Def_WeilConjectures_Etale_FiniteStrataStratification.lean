-- Prove2me | Definitions.hex_23.hex_1b.Def_WeilConjectures_Etale_FiniteStrataStratification
-- name    : WeilConjectures_Etale_FiniteStrataStratification
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T07:26:44.265492+00:00
-- url     : https://prove2.me/theorems/231b879f-4ce2-5a45-90cf-556e954ad893
-- title:
--   Finite stratifications over which an étale morphism is finite
-- statement:
--   - In a noetherian space, locally closed subsets are constructible.
--   - `FiniteStrata j Z`: for $j:U\to X$, the subset $Z$ is a finite disjoint union of images of immersions $t_i:T_i\to X$ with $U\times_XT_i\to T_i$ finite.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 72.1 (tag 03S0): partition of $X$ over whose parts an étale $U\to X$ becomes finite, p. 120. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_6f.hex_9c.Def_WeilConjectures_Etale_EtaleGenericFinitenessSchemes
import Definitions.hex_1f.hex_16.Def_WeilConjectures_Etale_FiniteEtaleSplitting

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Finite stratifications over which an étale morphism is finite -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology FiniteFields.Etale

namespace WeilConjectures.Etale

universe u

set_option backward.isDefEq.respectTransparency.types false

lemma isConstructible_of_isLocallyClosed {T : Type*} [TopologicalSpace T]
    [TopologicalSpace.NoetherianSpace T] {s : Set T} (hs : IsLocallyClosed s) :
    IsConstructible s := by
  have hopen : ∀ V : Set T, IsOpen V → IsConstructible V := fun V hV ↦
    IsRetrocompact.isConstructible hV
      (fun W _ _ ↦ TopologicalSpace.NoetherianSpace.isCompact (V ∩ W))
  obtain ⟨V, Z, hV, hZ, rfl⟩ := hs
  refine (hopen V hV).inter ?_
  have := (hopen _ hZ.isOpen_compl).compl
  rwa [compl_compl] at this

variable {U X : Scheme.{u}} (j : U ⟶ X)

/-- A subset is a finite disjoint union of locally closed strata over which `j` is finite. -/
def FiniteStrata (Z : Set X) : Prop :=
  ∃ (ι : Type u) (_ : Finite ι) (T : ι → Scheme.{u}) (t : ∀ i, T i ⟶ X),
    (∀ i, IsImmersion (t i)) ∧ (∀ i, IsFinite (pullback.snd j (t i))) ∧
    (Pairwise fun i k ↦ Disjoint (Set.range (t i)) (Set.range (t k))) ∧
    ⋃ i, Set.range (t i) = Z

variable [Etale j] [IsSeparated j] [QuasiCompact j]

end WeilConjectures.Etale


