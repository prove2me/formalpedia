-- Prove2me | solution 1 for FiniteGroupTesting.LinearQuery.lemma_2_2
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T04:10:39.895972+00:00
-- url     : https://prove2.me/submissions/37ec867d-a843-4d22-b8e1-e63df0a371c8

import Definitions.hex_63.hex_fe.Def_FiniteGroupTesting_LinearQuery_StoredActions

set_option autoImplicit false

namespace FiniteGroupTesting.LinearQuery

namespace L22Proof

variable {X : Type} (P : Subgroup (Equiv.Perm X)) (e : X)

theorem rep_spec (hP : Regular P) (x : X) : (representative P e x).val e = x := by
  have h : ∃ p : P, p.val e = x := (hP e x).exists
  unfold representative
  rw [dif_pos h]
  exact Classical.choose_spec h

theorem rep_eq (hP : Regular P) (x : X) (p : P) (hp : p.val e = x) :
    representative P e x = p :=
  (hP e x).unique (rep_spec P e hP x) hp

theorem lemma_2_2 [Fintype X] (hP : Regular P) :
    GroupLawAt (inducedLaw P e) e ∧
      Function.Bijective (representative P e) ∧
      representative P e e = 1 ∧
      ∀ x y : X, representative P e (inducedLaw P e x y) =
        representative P e x * representative P e y := by
  have hmul : ∀ x y : X, representative P e (inducedLaw P e x y) =
      representative P e x * representative P e y := by
    intro x y
    apply rep_eq P e hP
    show (representative P e x).val ((representative P e y).val e) = inducedLaw P e x y
    rw [rep_spec P e hP y]
    rfl
  have hone : representative P e e = 1 := rep_eq P e hP e 1 rfl
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, hone, hmul⟩
  · intro x y z
    show (representative P e (inducedLaw P e x y)).val z =
      (representative P e x).val ((representative P e y).val z)
    rw [hmul]
    rfl
  · intro x
    show (representative P e e).val x = x
    rw [hone]
    rfl
  · intro x
    exact rep_spec P e hP x
  · intro x
    let y := ((representative P e x)⁻¹).val e
    have hy : representative P e y = (representative P e x)⁻¹ := rep_eq P e hP y _ rfl
    refine ⟨y, ?_, ?_⟩
    · show (representative P e x).val (((representative P e x)⁻¹).val e) = e
      rw [Subgroup.coe_inv, ← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
    · show (representative P e y).val x = e
      rw [hy, Subgroup.coe_inv]
      have hx := rep_spec P e hP x
      calc ((representative P e x).val)⁻¹ x
          = ((representative P e x).val)⁻¹ ((representative P e x).val e) := by rw [hx]
        _ = e := by rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]
  · intro x y hxy
    rw [← rep_spec P e hP x, ← rep_spec P e hP y, hxy]
  · intro p
    exact ⟨p.val e, rep_eq P e hP _ p rfl⟩

end L22Proof

end FiniteGroupTesting.LinearQuery

open FiniteGroupTesting.LinearQuery in
theorem solution {X : Type} [Fintype X] (P : Subgroup (Equiv.Perm X))
    (e : X) (hP : Regular P) :
    GroupLawAt (inducedLaw P e) e ∧
      Function.Bijective (representative P e) ∧
      representative P e e = 1 ∧
      ∀ x y : X, representative P e (inducedLaw P e x y) =
        representative P e x * representative P e y :=
  L22Proof.lemma_2_2 P e hP

