-- Prove2me | Definitions.hex_22.hex_63.Def_TC433_LinearAlgebra_Matrix_GeneralLinearGroup_Symplectic_RootGeneration_8f777adace
-- name    : TC433_LinearAlgebra_Matrix_GeneralLinearGroup_Symplectic_RootGeneration_8f777adace
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-05T17:38:23.616342+00:00
-- url     : https://prove2.me/theorems/2263f226-03f1-4704-804b-9b46f803b5d7
-- title:
--   TauCeti: LinearAlgebra / Matrix / GeneralLinearGroup / Symplectic / RootGeneration
-- statement:
--   Compatibility port of the definitions and proved supporting lemmas in TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Symplectic.RootGeneration for the concrete CFSG catalog. This module does not assert the classification theorem.
-- source:
--   https://github.com/TauCetiProject/TauCeti/blob/6e0c6acab5f4c6f42e5f5bab9bd5e4e84f74c380/TauCeti/LinearAlgebra/Matrix/GeneralLinearGroup/Symplectic/RootGeneration.lean

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Definitions.hex_95.hex_cd.Def_TC433_LinearAlgebra_Matrix_GeneralLinearGroup_Symplectic_ChevalleyRelations_985093fc45
import Definitions.hex_62.hex_3f.Def_TC433_LinearAlgebra_Matrix_GeneralLinearGroup_Symplectic_Generation_4f0d101b17
import Definitions.hex_42.hex_09.Def_TC433_LinearAlgebra_Matrix_GeneralLinearGroup_Symplectic_SumRootGeneration_03fa14019c
import Definitions.hex_9e.hex_0b.Def_TC433_LinearAlgebra_Matrix_GeneralLinearGroup_Symplectic_Weyl_c564ba8e40

/-!
# Generating long and sum roots in the symplectic group

This file develops the root-subgroup generation step for the standard type-`C` symplectic group
beyond its type-`A` subsystem of difference roots. Over an arbitrary commutative ring, the
difference-root subgroups and one pair of opposite long-root subgroups generate every long and sum
root subgroup.

The difference-root word

```text
n_{i,j} = x_{eᵢ-eⱼ}(1) x_{eⱼ-eᵢ}(-1) x_{eᵢ-eⱼ}(1)
```

represents the Weyl reflection exchanging `i` and `j`, so conjugation by it carries
`x_{±2eⱼ}(c)` to `x_{±2eᵢ}(c)`. The sum roots are then isolated from the multiply-laced
Chevalley commutator relations. In particular, the numbered adjacent difference roots and the
final pair of opposite long roots generate every root subgroup in all characteristics, including
characteristic two.

## Main results

* `TauCeti.GLSymplecticFin.positiveLongRootTransvectionUnit_mem_of_difference_of_long` and its
  negative analogue transport one long-root subgroup to a target index by Weyl conjugation.
* `TauCeti.GLSymplecticFin.RootSubgroupIndex.hom_apply_mem_of_difference_of_long` packages the
  result for every standard symplectic root subgroup.
* `TauCeti.GLSymplecticFin.RootSubgroupIndex.hom_apply_mem_of_adjacent_of_long` reduces the
  hypotheses further to the positive and negative simple-root families.

## References

* R. W. Carter, *Simple Groups of Lie Type* (1972), §5.2.
* R. Steinberg, *Lectures on Chevalley Groups* (1968), §§3--4.

This advances Layer 9, "The Chevalley--Demazure construction", of
`TauCetiRoadmap/ReductiveGroups/README.md`: it supplies every root subgroup required for the
reverse inclusion of the full-weight type-`C` carrier in the standard symplectic group. Removing
the former invertibility-of-two hypothesis is necessary for the characteristic-two type-`C`
branch consumed by milestone L0 of `TauCetiRoadmap/CFSGStatement/README.md`.
-/

public section
set_option backward.isDefEq.respectTransparency.types false

namespace TauCeti.GLSymplecticFin

universe u

variable {R : Type u} [CommRing R] {m : ℕ} {i j : Fin m}

/-- If a subgroup contains the two difference-root elements forming the Weyl word from `r` to `i`
and the positive long-root element at `r`, then it contains the corresponding positive long-root
element at `i`. -/
theorem positiveLongRootTransvectionUnit_mem_of_difference_of_long
    (H : Subgroup (GLSymplecticFin m R)) (r i : Fin m)
    (hforward : ∀ hir : i ≠ r, differenceShortRootUnit hir 1 ∈ H)
    (hbackward : ∀ hir : i ≠ r, differenceShortRootUnit hir.symm (-1) ∈ H)
    (c : R) (hpivot : positiveLongRootTransvectionUnit r c ∈ H) :
    positiveLongRootTransvectionUnit i c ∈ H := by
  by_cases hir : i = r
  · subst i
    exact hpivot
  · let w := differenceShortRootWeylElement (R := R) hir
    have hw : w ∈ H := differenceShortRootWeylElement_mem H hir
      (hforward hir) (hbackward hir)
    have hconj := H.mul_mem (H.mul_mem hw hpivot) (H.inv_mem hw)
    simpa only [w, differenceShortRootWeylElement_inv,
      differenceShortRootWeylElement_mul_positiveLongRootTransvectionUnit_mul_inv] using hconj

/-- If a subgroup contains the two difference-root elements forming the Weyl word from `r` to `i`
and the negative long-root element at `r`, then it contains the corresponding negative long-root
element at `i`. -/
theorem negativeLongRootTransvectionUnit_mem_of_difference_of_long
    (H : Subgroup (GLSymplecticFin m R)) (r i : Fin m)
    (hforward : ∀ hir : i ≠ r, differenceShortRootUnit hir 1 ∈ H)
    (hbackward : ∀ hir : i ≠ r, differenceShortRootUnit hir.symm (-1) ∈ H)
    (c : R) (hpivot : negativeLongRootTransvectionUnit r c ∈ H) :
    negativeLongRootTransvectionUnit i c ∈ H := by
  by_cases hir : i = r
  · subst i
    exact hpivot
  · let w := differenceShortRootWeylElement (R := R) hir
    have hw : w ∈ H := differenceShortRootWeylElement_mem H hir
      (hforward hir) (hbackward hir)
    have hconj := H.mul_mem (H.mul_mem hw hpivot) (H.inv_mem hw)
    simpa only [w, differenceShortRootWeylElement_inv,
      differenceShortRootWeylElement_mul_negativeLongRootTransvectionUnit_mul_inv] using hconj

namespace RootSubgroupIndex

/-- **Difference roots and one opposite pair of long-root subgroups generate every symplectic root
subgroup.** More precisely, if `H` contains every difference-root element and both long-root
subgroups at one index, then the value of every root one-parameter subgroup lies in `H`. -/
theorem hom_apply_mem_of_difference_of_long
    (H : Subgroup (GLSymplecticFin m R)) (r : Fin m)
    (hdifference : ∀ {i j : Fin m} (hij : i ≠ j) (c : R),
      differenceShortRootUnit hij c ∈ H)
    (hpositive : ∀ c : R, positiveLongRootTransvectionUnit r c ∈ H)
    (hnegative : ∀ c : R, negativeLongRootTransvectionUnit r c ∈ H)
    (root : RootSubgroupIndex m) (c : Multiplicative R) : root.hom c ∈ H := by
  have hp (i : Fin m) (a : R) : positiveLongRootTransvectionUnit i a ∈ H :=
    positiveLongRootTransvectionUnit_mem_of_difference_of_long
      H r i (fun hir => hdifference hir 1) (fun hir => hdifference hir.symm (-1)) a (hpositive a)
  have hn (i : Fin m) (a : R) : negativeLongRootTransvectionUnit i a ∈ H :=
    negativeLongRootTransvectionUnit_mem_of_difference_of_long
      H r i (fun hir => hdifference hir 1) (fun hir => hdifference hir.symm (-1)) a (hnegative a)
  exact rootSubgroupHom_mem_of_difference_long H hdifference hp hn root c

/-- **The positive and negative simple-root families generate every standard symplectic root
subgroup.** It is enough for `H` to contain the two orientations of every adjacent difference
root and one pair of opposite long-root subgroups. This formulation matches the numbered simple
roots of type `C` and holds over every commutative ring. -/
theorem hom_apply_mem_of_adjacent_of_long
    (H : Subgroup (GLSymplecticFin m R)) (r : Fin m)
    (hadjacent : ∀ {i j : Fin m} (hij : i ≠ j) (c : R),
      i.val + 1 = j.val ∨ j.val + 1 = i.val → differenceShortRootUnit hij c ∈ H)
    (hpositive : ∀ c : R, positiveLongRootTransvectionUnit r c ∈ H)
    (hnegative : ∀ c : R, negativeLongRootTransvectionUnit r c ∈ H)
    (root : RootSubgroupIndex m) (c : Multiplicative R) : root.hom c ∈ H := by
  apply hom_apply_mem_of_difference_of_long H r _ hpositive hnegative
  exact differenceShortRootUnit_mem_of_adjacent H hadjacent

end RootSubgroupIndex

end TauCeti.GLSymplecticFin


