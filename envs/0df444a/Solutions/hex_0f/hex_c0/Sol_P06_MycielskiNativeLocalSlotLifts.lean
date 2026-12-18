-- Prove2me | solution 1 for P06_MycielskiNativeLocalSlotLifts
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T11:54:23.890311+00:00
-- url     : https://prove2.me/submissions/48d28a30-c9f7-48bf-b763-55b7891a5a58

import Definitions.hex_92.hex_96.Def_P06_MycielskiNativeLocalSlotLiftModel
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Tactic.Ring

noncomputable section
namespace P06MycielskiNativeLocalSlotLifts

local instance : CharP P 2 :=
  charP_of_injective_algebraMap
    (R := ZMod 2) (A := P)
    (MvPolynomial.C_injective (Fin 11) (ZMod 2)) 2

theorem coverage_factors_telescoping (s : P) (ys : List P) :
    coverageFactorsH s ys + coverageFactorsJ ys =
      (1 + s) * coverageFactorsK s ys := by
  have htwo : (2 : P) = 0 := CharP.cast_eq_zero P 2
  induction ys with
  | nil =>
      simp [coverageFactorsH, coverageFactorsJ, coverageFactorsK]
      rw [← two_mul (1 : P), htwo]
      simp
  | cons y ys ih =>
      change (1 + s * y) * coverageFactorsH s ys +
        (1 + y) * coverageFactorsJ ys =
        (1 + s) * (y * coverageFactorsJ ys +
          (1 + s * y) * coverageFactorsK s ys)
      have ih' : coverageFactorsH s ys =
          (1 + s) * coverageFactorsK s ys + coverageFactorsJ ys := by
        calc
          coverageFactorsH s ys =
              coverageFactorsH s ys + coverageFactorsJ ys +
                coverageFactorsJ ys := by ring_nf; rw [htwo]; simp
          _ = (1 + s) * coverageFactorsK s ys + coverageFactorsJ ys := by rw [ih]
      rw [ih']
      ring_nf
      rw [htwo]
      simp

theorem edge_zero (x s y x' s' y' : P) :
    edgeSlotLift 0 0 0 0 x s y x' s' y' = 0 := by
  simp [edgeSlotLift]

theorem edge_native (x s y x' s' y' : P) :
    edgeSlotLift (x * x') (y * x') (x * y') (s * s') x s y x' s' y' =
      nativeEdge x s y x' s' y' := by
  unfold edgeSlotLift nativeEdge recolor
  ring

theorem coverage_zero (guard w s F K J : P) :
    coverageRowLift guard w s F K J 0 0 0 = 0 := by
  simp [coverageRowLift]

theorem coverage_native (guard w s F : P) (ys : List P) (t : P) :
    coverageRowLift guard w s F (coverageFactorsK s ys)
      (coverageFactorsJ ys) ((1 + s) * F)
      ((1 + t) * coverageFactorsJ ys) (w * t) =
      (guard * w) * F * coverageFactorsH s ys := by
  unfold coverageRowLift
  have htwo : (2 : P) = 0 := CharP.cast_eq_zero P 2
  have htel := coverage_factors_telescoping s ys
  have hH : coverageFactorsH s ys =
      (1 + s) * coverageFactorsK s ys + coverageFactorsJ ys := by
    calc
      coverageFactorsH s ys =
          coverageFactorsH s ys + coverageFactorsJ ys +
            coverageFactorsJ ys := by ring_nf; rw [htwo]; simp
      _ = (1 + s) * coverageFactorsK s ys + coverageFactorsJ ys := by
        rw [htel]
  rw [hH]
  ring_nf
  rw [htwo]
  simp

end P06MycielskiNativeLocalSlotLifts

section RootSolution
open P06MycielskiNativeLocalSlotLifts

/-- Native ordinary polynomial lifts for the four old edge generators and an
arbitrary finite row of coverage generators. Neither identity assumes Boolean
slots or idempotence. This local theorem does not assert a global recursion. -/
theorem solution :
    (∀ x s y x' s' y' : P,
      edgeSlotLift 0 0 0 0 x s y x' s' y' = 0 ∧
      edgeSlotLift (x * x') (y * x') (x * y') (s * s') x s y x' s' y' =
        nativeEdge x s y x' s' y') ∧
    (∀ guard w s F : P, ∀ ys : List P, ∀ t : P,
      coverageRowLift guard w s F (coverageFactorsK s ys)
        (coverageFactorsJ ys) ((1 + s) * F)
        ((1 + t) * coverageFactorsJ ys) (w * t) =
          (guard * w) * F * coverageFactorsH s ys ∧
      coverageRowLift guard w s F (coverageFactorsK s ys)
        (coverageFactorsJ ys) 0 0 0 = 0) := by
  constructor
  · intro x s y x' s' y'
    exact ⟨P06MycielskiNativeLocalSlotLifts.edge_zero x s y x' s' y',
      P06MycielskiNativeLocalSlotLifts.edge_native x s y x' s' y'⟩
  · intro guard w s F ys t
    exact ⟨P06MycielskiNativeLocalSlotLifts.coverage_native guard w s F ys t,
      P06MycielskiNativeLocalSlotLifts.coverage_zero guard w s F
        (P06MycielskiNativeLocalSlotLifts.coverageFactorsK s ys)
        (P06MycielskiNativeLocalSlotLifts.coverageFactorsJ ys)⟩

end RootSolution
#check _root_.solution
#print axioms _root_.solution
end
