-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Finiteness.lccStrata_of_closeds
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T09:12:13.239486+00:00
-- url     : https://prove2.me/submissions/18fd599d-ce8b-4bde-808c-0af7390aa5c8

import Mathlib
import Definitions.hex_0e.hex_e5.Def_FiniteFields_Etale_FiniteLocalSystems
import Definitions.hex_cf.hex_4b.Def_FiniteFields_Etale_FunctorialityIdentity
import Definitions.hex_7f.hex_15.Def_WeilConjectures_TraceFormula_FinitenessFiniteNoeth

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Finiteness.lccStrata_of_closeds`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Topology

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale

universe u

set_option backward.isDefEq.respectTransparency.types false

section Noeth

variable {X : Scheme.{u}} (F : SmallEtaleAbelianSheaf X)

variable {F}

/-- Closed subsets are unions of locally constant strata -/
theorem _root_.solution [IsNoetherian X] (hstep : GenericStratumStep F)
    (Z : TopologicalSpace.Closeds X) : LccStrata F (Z : Set X) := by
  induction Z using WellFoundedLT.induction with
  | _ Z ih =>
  by_cases hZ : (Z : Set X).Nonempty
  · obtain ⟨T, t, ht, hfin, hne, hsub, hcl⟩ := hstep Z hZ
    let Z' : TopologicalSpace.Closeds X := ⟨(Z : Set X) \ Set.range t, hcl⟩
    have hlt : Z' < Z := by
      refine lt_of_le_of_ne (fun y hy ↦ hy.1) ?_
      intro h
      obtain ⟨y, hy⟩ := hne
      have hyZ : y ∈ (Z' : Set X) := by rw [h]; exact hsub hy
      exact hyZ.2 hy
    obtain ⟨ι, hι, T', t', hi, hf, hd, hu⟩ := ih Z' hlt
    let T'' : Option ι → Scheme.{u} := fun o ↦ Option.rec T T' o
    let t'' : ∀ o, T'' o ⟶ X := fun o ↦ Option.rec (motive := fun o ↦ T'' o ⟶ X) t t' o
    have hsub' : ∀ k, Set.range (t' k) ⊆ (Z : Set X) \ Set.range t := by
      intro k
      have : Set.range (t' k) ⊆ ⋃ k, Set.range (t' k) :=
        Set.subset_iUnion (fun k ↦ Set.range (t' k)) k
      rw [hu] at this
      exact this
    refine ⟨Option ι, inferInstance, T'', t'', ?_, ?_, ?_, ?_⟩
    · rintro (_ | k)
      · exact ht
      · exact hi k
    · rintro (_ | k)
      · exact hfin
      · exact hf k
    · rintro (_ | k) (_ | l) hkl
      · exact absurd rfl hkl
      · exact Set.disjoint_left.2 fun y hy hy' ↦ (hsub' l hy').2 hy
      · exact Set.disjoint_left.2 fun y hy hy' ↦ (hsub' k hy).2 hy'
      · exact hd (fun h ↦ hkl (by rw [h]))
    · ext y
      simp only [Set.mem_iUnion]
      constructor
      · rintro ⟨(_ | k), hy⟩
        · exact hsub hy
        · exact (hsub' k hy).1
      · intro hy
        by_cases hyt : y ∈ Set.range t
        · exact ⟨none, hyt⟩
        · have : y ∈ ⋃ k, Set.range (t' k) := by rw [hu]; exact ⟨hy, hyt⟩
          obtain ⟨k, hk⟩ := Set.mem_iUnion.1 this
          exact ⟨some k, hk⟩
  · refine ⟨PEmpty, inferInstance, PEmpty.elim, fun i ↦ PEmpty.elim i, fun i ↦ PEmpty.elim i,
      fun i ↦ PEmpty.elim i, fun i ↦ PEmpty.elim i, ?_⟩
    rw [Set.not_nonempty_iff_eq_empty] at hZ
    rw [hZ]
    exact Set.iUnion_of_empty _

end Noeth

end WeilConjectures.TraceFormula.Finiteness
end

end
