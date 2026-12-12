-- Prove2me | Definitions.hex_5b.hex_29.Def_SidGenericBasis
-- name    : SidGenericBasis
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T16:06:15.68876+00:00
-- url     : https://prove2.me/theorems/5b29c559-6c5b-51fe-b292-d81d2a6a1d7d
-- title:
--   Sidorenko residual module GenericBasis
-- statement:
--   Module `GenericBasis` of the Sidorenko residual certificate (35-vertex example, rank budget and ordering), published as supporting definitions for the placed-residual theorems. Source mvp593/math sidorenko, retargeted to Lean v4.33.1.
-- source:
--   mvp593/math sidorenko/Sidorenko/GenericBasis.lean (Apache-2.0).

/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

namespace Sidorenko

open Module Submodule

section
variable {K H : Type*} [Field K] [Fintype K] [AddCommGroup H] [Module K H]
  [Fintype H] [FiniteDimensional K H]

noncomputable def subspacePoints (S : Submodule K H) : Finset H := by
  classical
  exact Finset.univ.filter (fun x => x ∈ S)

omit [Fintype K] [FiniteDimensional K H] in
@[simp] theorem mem_subspacePoints (S : Submodule K H) (x : H) :
    x ∈ subspacePoints S ↔ x ∈ S := by
  classical
  simp [subspacePoints]

omit [FiniteDimensional K H] in
theorem subspacePoints_card (S : Submodule K H) :
    (subspacePoints S).card = Fintype.card K ^ finrank K S := by
  classical
  let _ : Fintype S := Fintype.ofFinite S
  rw [← Module.card_eq_pow_finrank (K := K) (V := S), ← Fintype.card_coe]
  exact Fintype.card_congr (Equiv.subtypeEquivProp (funext fun x =>
    propext (mem_subspacePoints S x)))

theorem proper_points_cap (hH : finrank K H = 2) (S : Submodule K H) (hS : S ≠ ⊤) :
    (subspacePoints S).card ≤ Fintype.card K := by
  have h := Submodule.finrank_lt hS
  rw [hH] at h
  rw [subspacePoints_card]
  calc
    _ ≤ Fintype.card K ^ (1 : Nat) := Nat.pow_le_pow_right Fintype.card_pos (by omega)
    _ = _ := pow_one _

/-- The first vector avoids zero and all three prescribed proper subspaces
of the two-space. Top subspaces impose no restriction. -/
noncomputable def genericFirst (s t u : Submodule K H) : Finset H := by
  classical
  exact Finset.univ \ ({0} ∪ (if s = ⊤ then ∅ else subspacePoints s) ∪
    (if t = ⊤ then ∅ else subspacePoints t) ∪
    (if u = ⊤ then ∅ else subspacePoints u))

omit [Fintype K] [FiniteDimensional K H] in
theorem mem_genericFirst (s t u : Submodule K H) (x : H) :
    x ∈ genericFirst s t u ↔ x ≠ 0 ∧ (x ∈ s → s = ⊤) ∧
      (x ∈ t → t = ⊤) ∧ (x ∈ u → u = ⊤) := by
  classical
  by_cases hs : s = ⊤ <;> by_cases ht : t = ⊤ <;> by_cases hu : u = ⊤ <;>
    simp [genericFirst, hs, ht, hu, mem_subspacePoints] <;> aesop

theorem genericFirst_card (hH : finrank K H = 2) (s t u : Submodule K H) :
    Fintype.card K ^ 2 - 4 * Fintype.card K ≤ (genericFirst s t u).card := by
  classical
  let bad := fun S : Submodule K H => if S = ⊤ then (∅ : Finset H) else subspacePoints S
  have hb (S : Submodule K H) : (bad S).card ≤ Fintype.card K := by
    by_cases hs : S = ⊤
    · simp [bad, hs]
    · simpa [bad, hs] using proper_points_cap hH S hs
  let z : Finset H := {0}
  let union := z ∪ bad s ∪ bad t ∪ bad u
  have h₁ := Finset.card_union_le z (bad s)
  have h₂ := Finset.card_union_le (z ∪ bad s) (bad t)
  have h₃ := Finset.card_union_le (z ∪ bad s ∪ bad t) (bad u)
  have hz : z.card = 1 := by simp [z]
  have hq : 0 < Fintype.card K := Fintype.card_pos
  have hcap : union.card ≤ 4 * Fintype.card K := by
    dsimp [union]
    have hs := hb s
    have ht := hb t
    have hu := hb u
    omega
  change _ ≤ (Finset.univ \ union).card
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Module.card_eq_pow_finrank (K := K) (V := H), hH]
  omega

open Classical in
/-- For a nonzero first choice, the second choices are precisely the
complement of its line. -/
theorem genericSecond_card (hH : finrank K H = 2) {x : H} (hx : x ≠ 0) :
    (Finset.univ \ subspacePoints (K ∙ x)).card = Fintype.card K ^ 2 - Fintype.card K := by
  classical
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Module.card_eq_pow_finrank (K := K) (V := H), hH, subspacePoints_card,
    finrank_span_singleton hx, pow_one]

open Classical in
/-- The number of permitted ordered pairs, with first vector generic and
second vector outside the line of the first. -/
theorem genericPairs_card (hH : finrank K H = 2) (s t u : Submodule K H) :
    (Fintype.card K ^ 2 - 4 * Fintype.card K) * (Fintype.card K ^ 2 - Fintype.card K) ≤
      ((genericFirst s t u).sigma fun x => Finset.univ \ subspacePoints (K ∙ x)).card := by
  classical
  rw [Finset.card_sigma]
  calc
    _ ≤ (genericFirst s t u).card * (Fintype.card K ^ 2 - Fintype.card K) :=
      Nat.mul_le_mul_right _ (genericFirst_card hH s t u)
    _ = ∑ x ∈ genericFirst s t u, (Fintype.card K ^ 2 - Fintype.card K) := by
      rw [Finset.sum_const_nat]
      simp
    _ = ∑ x ∈ genericFirst s t u, (Finset.univ \ subspacePoints (K ∙ x)).card := by
      apply Finset.sum_congr rfl
      intro x hx
      exact (genericSecond_card hH ((mem_genericFirst s t u x).mp hx).1).symm

end
end Sidorenko
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


