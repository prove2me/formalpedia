-- Prove2me | solution 1 for CountingLinExt33.duality
-- status  : ACCEPTED   (prove)
-- author  : @Helton
-- created : 2026-11-30T07:02:00.098887+00:00
-- url     : https://prove2.me/submissions/bc9fbdbd-3e57-4a1f-8dbf-4430181ec366

import Definitions.hex_fc.hex_c5.Def_CountingLinExt33_Combinatorics

open CountingLinExt33.Main
open CountingLinExt33

theorem solution (n : ℕ) (P : PartialOrder (Fin n)) (B : Finset (Fin n)) :
    extensionCount (dualOrder P) = extensionCount P ∧
    (Antichain (dualOrder P) B ↔ Antichain P B) ∧
    lowerCore (dualOrder P) B = upperCore P B ∧
    upperCore (dualOrder P) B = lowerCore P B ∧
    comparability (dualOrder P) = comparability P := by
  classical
  refine ⟨?_, ?_, rfl, rfl, ?_⟩
  · unfold extensionCount
    let reverse (e : Fin n ≃ Fin (Fintype.card (Fin n))) := e.trans Fin.revPerm
    have hrev (e : Fin n ≃ Fin (Fintype.card (Fin n))) : reverse (reverse e) = e := by
      apply Equiv.ext
      intro x
      change (e x).rev.rev = e x
      exact Fin.rev_rev _
    apply Set.BijOn.ncard_eq (f := reverse)
    refine ⟨?_, ?_, ?_⟩
    · intro e he x y hxy
      exact Fin.rev_le_rev.2 (he y x hxy)
    · intro e _ f _ h
      simpa only [hrev] using congrArg reverse h
    · intro e he
      refine ⟨reverse e, ?_, hrev e⟩
      intro x y hxy
      exact Fin.rev_le_rev.2 (he y x hxy)
  · exact ⟨fun h x hx y hy => h y hy x hx, fun h x hx y hy => h y hy x hx⟩
  · ext x y
    exact or_comm
