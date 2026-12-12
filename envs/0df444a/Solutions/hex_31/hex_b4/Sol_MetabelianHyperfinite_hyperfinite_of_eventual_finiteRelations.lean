-- Prove2me | solution 1 for MetabelianHyperfinite.hyperfinite_of_eventual_finiteRelations
-- status  : ACCEPTED   (prove)
-- author  : @21604
-- created : 2026-12-12T18:24:35.323243+00:00
-- url     : https://prove2.me/submissions/fdbfd038-1b21-4846-ae09-5ee0c3df2c47

import Definitions.hex_d4.hex_f8.Def_HellmanLevy_CBER_IsHyperfinite

theorem solution {X : Type*} [MeasurableSpace X]
    (E : X → X → Prop) (F : ℕ → X → X → Prop)
    (hEq : ∀ n, Equivalence (F n))
    (hBorel : ∀ n, HellmanLevy.CBER.IsBorelRel (F n))
    (hFinite : ∀ n x, {y | F n x y}.Finite)
    (hSub : ∀ n x y, F n x y → E x y)
    (hEventually : ∀ x y, E x y → ∃ N, ∀ n, N ≤ n → F n x y) :
    HellmanLevy.CBER.IsHyperfinite E := by
  -- Intersect each tail to get an increasing family, even if F oscillates.
  let G (n : ℕ) (x y : X) := ∀ m : {m : ℕ // n ≤ m}, F m.val x y
  have first (n : ℕ) (x y : X) (h : G n x y) : F n x y := h ⟨n, le_rfl⟩
  refine ⟨G, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    exact ⟨fun x m => (hEq m.val).refl x,
      fun h m => (hEq m.val).symm (h m),
      fun h k m => (hEq m.val).trans (h m) (k m)⟩
  · intro n
    have graph : {p : X × X | G n p.1 p.2} =
        ⋂ m : {m : ℕ // n ≤ m}, {p : X × X | F m.val p.1 p.2} := by
      ext p
      simp only [Set.mem_iInter, Set.mem_ofPred_eq, G]
    unfold HellmanLevy.CBER.IsBorelRel
    rw [graph]
    exact MeasurableSet.iInter fun m => hBorel m.val
  · intro n x
    exact (hFinite n x).subset fun y hy => first n x y hy
  · intro n x y h m
    exact h ⟨m.val, le_trans (Nat.le_succ n) m.property⟩
  · intro x y
    constructor
    · intro h
      obtain ⟨N, hN⟩ := hEventually x y h
      exact ⟨N, fun m => hN m.val m.property⟩
    · rintro ⟨n, h⟩
      exact hSub n x y (first n x y h)
