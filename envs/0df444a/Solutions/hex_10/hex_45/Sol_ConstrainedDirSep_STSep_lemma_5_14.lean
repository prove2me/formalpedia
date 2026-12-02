-- Prove2me | solution 1 for ConstrainedDirSep.STSep.lemma_5_14
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:00:39.846055+00:00
-- url     : https://prove2.me/submissions/60d61010-c729-43a9-a329-6b3f57d32f16

import Definitions.hex_06.hex_93.Def_ConstrainedDirSep_STSep_Separator
import Mathlib.Combinatorics.Digraph.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Order.Preorder.Finite
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
set_option autoImplicit false

open ConstrainedDirSep.STSep

private theorem inducedMem_subset (H : DigraphClass) (hher : Hereditary H)
    {n : ℕ} (D : Digraph (Fin n)) {S T : Finset (Fin n)}
    (hTS : T ⊆ S) (hS : InducedMem H D S) : InducedMem H D T := by
  classical
  obtain ⟨e, he⟩ := hS
  let X : Finset (Fin S.card) := Finset.univ.filter (fun a => (e a : Fin n) ∈ T)
  let ex : X ≃ T := {
    toFun := fun a => ⟨(e a.val : Fin n), (Finset.mem_filter.mp a.property).2⟩
    invFun := fun v => ⟨e.symm ⟨v, hTS v.property⟩, by simp [X]⟩
    left_inv := by
      intro a
      apply Subtype.ext
      change e.symm ⟨(e a.val : Fin n), _⟩ = a.val
      exact e.symm_apply_apply a.val
    right_inv := by
      intro v
      apply Subtype.ext
      change (e (e.symm ⟨v, hTS v.property⟩) : Fin n) = v.val
      simp
  }
  have hcard : X.card = T.card := by
    simpa only [Fintype.card_coe] using Fintype.card_congr ex
  obtain ⟨eX, hX⟩ := hher S.card ⟨fun a b => D.Adj (e a : Fin n) (e b : Fin n)⟩ X he
  have castH : ∀ {a b : ℕ} (hab : a = b) (F : Digraph (Fin a)), H a F →
      H b ⟨fun x y => F.Adj ((finCongr hab).symm x) ((finCongr hab).symm y)⟩ := by
    intro a b hab
    cases hab
    intro F hF
    exact hF
  refine ⟨(finCongr hcard).symm.trans (eX.trans ex), ?_⟩
  exact castH hcard _ hX

theorem solution (H : DigraphClass) (hiso : IsoClosed H) (hher : Hereditary H)
    {n : ℕ} (D : Digraph (Fin n)) (hD : Loopless D) (s t : Fin n) (hst : s ≠ t) (k : ℕ)
    (S : Finset (Fin n)) (hS : IsFeasible H D s t k S) :
    ∃ S' : Finset (Fin n), IsFeasible H D s t k S' ∧
      IsMinimalSTSeparator D s t (S' : Set (Fin n)) := by
  classical
  obtain ⟨T, hTS, hT⟩ := Finite.exists_le_minimal
    (α := Finset (Fin n))
    (p := fun U => IsSTSeparator D s t (U : Set (Fin n))) hS.1
  refine ⟨T, ⟨hT.1, (Finset.card_le_card hTS).trans hS.2.1,
    inducedMem_subset H hher D hTS hS.2.2⟩, hT.1, ?_⟩
  intro U hUT hU
  have hsub : T ⊆ U.toFinset := hT.2 (by simpa using hU) (by simpa using hUT.1)
  exact hUT.2 (by simpa using hsub)
