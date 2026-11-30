-- Prove2me | Definitions.hex_e7.hex_d2.Def_TC433_Algebra_Lie_Orthogonal_TypeD_SpinCarrier_Frobenius_3ebfd4dc9e
-- name    : TC433_Algebra_Lie_Orthogonal_TypeD_SpinCarrier_Frobenius_3ebfd4dc9e
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-05T17:06:31.85514+00:00
-- url     : https://prove2.me/theorems/e7d24a6c-27fe-489a-b76c-bb10fab30903
-- title:
--   TauCeti: Algebra / Lie / Orthogonal / TypeD / SpinCarrier / Frobenius
-- statement:
--   Compatibility port of the definitions and proved supporting lemmas in TauCeti.Algebra.Lie.Orthogonal.TypeD.SpinCarrier.Frobenius for the concrete CFSG catalog. This module does not assert the classification theorem.
-- source:
--   https://github.com/TauCetiProject/TauCeti/blob/6e0c6acab5f4c6f42e5f5bab9bd5e4e84f74c380/TauCeti/Algebra/Lie/Orthogonal/TypeD/SpinCarrier/Frobenius.lean

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Definitions.hex_10.hex_2c.Def_TC433_Algebra_AlgebraicGroup_Frobenius_GeneralLinear_ac50b89ba4
import Definitions.hex_10.hex_02.Def_TC433_Algebra_Group_End_d8d4f6efdf
public import Definitions.hex_cf.hex_a1.Def_TC433_Algebra_Lie_Orthogonal_TypeD_SpinCarrier_PointsFunctor_1a008b61d2
import Definitions.hex_36.hex_6e.Def_TC433_Algebra_CharP_Frobenius_Basic_fa012c2f75

/-!
# Frobenius on the full-weight type-D spin carrier

`TauCeti.TypeDSpinCarrier.groupScheme n hn` is the explicit full-weight Chevalley carrier of type
`Dₙ`, cut out inside `GL_(2^n)` over `ℤ` by the split spin representation and its exterior
coordinate lattice. For a commutative value ring `A` of exponential characteristic `p`, this file
equips its point group `TauCeti.TypeDSpinCarrier.points n hn A` with the `p ^ k`-power Frobenius
endomorphism.

The endomorphism raises every matrix entry to its `p ^ k`-th power. In particular it satisfies the
pinned root-subgroup equation

```text
F (x_i(u)) = x_i(u ^ (p ^ k))
```

for every Bourbaki-numbered raising or lowering generator, and it raises every coordinate of the
split spin weight torus by the same exponent. Its fixed points are exactly the points of the same
carrier over the Frobenius-fixed subring of `A`.

The construction is the carrier's functorial point map at the iterated Frobenius of the value
ring. Nothing asserts that the carrier is reductive, that it is the spin group scheme, or that
any fixed-point group is finite or simple.

## Main definitions

* `TauCeti.TypeDSpinCarrier.frobenius`: the `p ^ k`-power Frobenius endomorphism of the type-`Dₙ`
  spin carrier's point group.

## Main results

* `TauCeti.TypeDSpinCarrier.coe_frobenius` and `TauCeti.TypeDSpinCarrier.coe_frobenius_apply`: the
  endomorphism acts by entrywise Frobenius.
* `TauCeti.TypeDSpinCarrier.frobenius_eq_map`: it is the functorial point map induced by the
  iterated Frobenius endomorphism of the value ring.
* `TauCeti.TypeDSpinCarrier.frobenius_rootSubgroupPoints` and
  `TauCeti.TypeDSpinCarrier.frobenius_weightTorusPoints`: the equations on the pinned generating
  root subgroups and split spin weight torus.
* `TauCeti.TypeDSpinCarrier.frobenius_zero`, `TauCeti.TypeDSpinCarrier.frobenius_add` and
  `TauCeti.TypeDSpinCarrier.frobenius_pow`: the iteration laws.
* `TauCeti.TypeDSpinCarrier.frobenius_eq_self_iff` and
  `TauCeti.TypeDSpinCarrier.map_subtype_fixedSubgroup_frobenius_eq`: a point is fixed exactly when
  its entries lie in the Frobenius-fixed subring, so the fixed points are the points of the same
  carrier over that subring.

## References

* R. W. Carter, *Finite Groups of Lie Type: Conjugacy Classes and Complex Characters*, §1.17.
* J. C. Jantzen, *Representations of Algebraic Groups*, II.1.

The organization follows the sibling carrier specialization
`TauCeti.Algebra.Lie.Orthogonal.TypeB.SpinCarrier.Frobenius`.
-/

public section
set_option backward.isDefEq.respectTransparency.types false

namespace TauCeti.TypeDSpinCarrier

open TauCeti.UniversalEnvelopingAlgebra

universe v

noncomputable section

variable (n : ℕ) (hn : 4 ≤ n) (p k : ℕ) (A : Type v) [CommRing A] [ExpChar A p]

/-- **The `p ^ k`-power Frobenius endomorphism of the full-weight type-`Dₙ` spin carrier.**

For `p` prime, `0 < k`, and `A` an algebraic closure of `ZMod p`, this is the Frobenius component
intended for a future construction of the `Dₙ(p ^ k)`, `²Dₙ(p ^ k)` and `³D₄(p ^ k)` Steinberg
maps. -/
def frobenius : points n hn A →* points n hn A :=
  (pointsPresentation n hn A).map (pointsPresentation n hn A) (iterateFrobenius A p k)

/-- The Frobenius endomorphism of the type-`Dₙ` spin carrier acts by entrywise Frobenius.

This is not a `simp` lemma because `coe_frobenius_apply` is the canonical coefficient-level normal
form. -/
theorem coe_frobenius (g : points n hn A) :
    (frobenius n hn p k A g : _root_.Matrix.GeneralLinearGroup (Fin (dimension n)) A) =
      _root_.Matrix.GeneralLinearGroup.map (iterateFrobenius A p k) g := by
  rw [frobenius, GeneralLinear.IntegralPointsPresentation.coe_map]

/-- **The carrier Frobenius is the functorial map on points** induced by the iterated Frobenius
endomorphism of the value ring. -/
theorem frobenius_eq_map :
    frobenius n hn p k A =
      (pointsPresentation n hn A).map (pointsPresentation n hn A) (iterateFrobenius A p k) := by
  rw [frobenius]

/-- Entrywise, the Frobenius endomorphism raises each matrix coefficient to its `p ^ k`-th
power. -/
@[simp]
theorem coe_frobenius_apply (g : points n hn A) (r c : Fin (dimension n)) :
    ((frobenius n hn p k A g : _root_.Matrix.GeneralLinearGroup (Fin (dimension n)) A) :
        _root_.Matrix (Fin (dimension n)) (Fin (dimension n)) A) r c =
      ((g : _root_.Matrix.GeneralLinearGroup (Fin (dimension n)) A) :
        _root_.Matrix (Fin (dimension n)) (Fin (dimension n)) A) r c ^ p ^ k := by
  rw [coe_frobenius, _root_.Matrix.GeneralLinearGroup.map_apply, iterateFrobenius_def]

/-- **Frobenius raises the parameter of a numbered type-`Dₙ` root subgroup to its `p ^ k`-th
power**, that is, `F (x_i(u)) = x_i(u ^ (p ^ k))` on both the raising and the lowering
generators. -/
@[simp]
theorem frobenius_rootSubgroupPoints (i : Fin n ⊕ Fin n) (u : Multiplicative A) :
    frobenius n hn p k A (rootSubgroupPoints n hn i A u) =
      rootSubgroupPoints n hn i A
        (Multiplicative.ofAdd (Multiplicative.toAdd u ^ p ^ k)) := by
  rw [frobenius, map_rootSubgroupPoints]
  exact Subtype.ext (by rw [iterateFrobenius_def])

/-- **Frobenius raises every coordinate of the pinned split spin weight torus to its `p ^ k`-th
power.** -/
@[simp]
theorem frobenius_weightTorusPoints (s : Fin n → Aˣ) :
    frobenius n hn p k A (weightTorusPoints n hn A s) =
      weightTorusPoints n hn A (s ^ p ^ k) := by
  rw [frobenius, map_weightTorusPoints, map_iterateFrobenius_units_eq_pow]

/-- The zeroth Frobenius iterate is the identity on the type-`Dₙ` spin carrier's point group. -/
@[simp]
theorem frobenius_zero : frobenius n hn p 0 A = MonoidHom.id _ := by
  rw [frobenius, iterateFrobenius_zero, GeneralLinear.IntegralPointsPresentation.map_id]

/-- Frobenius iterates add under composition on the type-`Dₙ` spin carrier's point group. -/
theorem frobenius_add (m : ℕ) :
    frobenius n hn p (k + m) A = (frobenius n hn p k A).comp (frobenius n hn p m A) := by
  rw [frobenius, frobenius, frobenius, iterateFrobenius_add,
    GeneralLinear.IntegralPointsPresentation.map_comp (Q := pointsPresentation n hn A)]

/-- **Frobenius exponents multiply under taking powers**: the `m`-th power of the `p ^ k`-power
Frobenius of the type-`Dₙ` spin carrier's point group, in the endomorphism monoid of its points,
is its `p ^ (k * m)`-power Frobenius. -/
-- `Monoid.End` is definitionally a bundled `MonoidHom`; the `show` picks its composition monoid
-- structure before the power is elaborated.
theorem frobenius_pow (m : ℕ) :
    (show Monoid.End _ from frobenius n hn p k A) ^ m = frobenius n hn p (k * m) A :=
  Monoid.End.pow_eq_of_add_eq_comp (fun j => frobenius n hn p j A) (frobenius_zero n hn p A)
    (fun a b => frobenius_add n hn p a A b) k m

/-- A type-`Dₙ` spin carrier point is fixed by Frobenius exactly when all of its matrix entries lie
in the Frobenius-fixed subring. -/
@[simp]
theorem frobenius_eq_self_iff (g : points n hn A) :
    frobenius n hn p k A g = g ↔
      ∀ r c, ((g : _root_.Matrix.GeneralLinearGroup (Fin (dimension n)) A) :
          _root_.Matrix (Fin (dimension n)) (Fin (dimension n)) A) r c ∈
        frobeniusFixedSubring A p k := by
  rw [← SetLike.coe_eq_coe, coe_frobenius,
    _root_.Matrix.GeneralLinearGroup.map_iterateFrobenius_eq_self_iff]

/-- **The Frobenius-fixed points of the full-weight type-`Dₙ` spin carrier are its points over the
Frobenius-fixed subring.** For `p` prime, `0 < k`, `A` an algebraic closure of `ZMod p` and
`q = p ^ k` this reads the fixed group of the untwisted `Dₙ(q)` Steinberg map as the carrier's
`𝔽_q`-points; no finiteness of either side is asserted. -/
theorem map_subtype_fixedSubgroup_frobenius_eq :
    (fixedSubgroup (frobenius n hn p k A)).map (points n hn A).subtype =
      (points n hn ↥(frobeniusFixedSubring A p k)).map
        (_root_.Matrix.GeneralLinearGroup.map (frobeniusFixedSubring A p k).subtype) := by
  rw [TauCeti.map_subtype_fixedSubgroup_of_coe_eq (frobenius n hn p k A) _
      (coe_frobenius n hn p k A),
    points_def n hn A, points_def n hn ↥(frobeniusFixedSubring A p k),
    TauCeti.GeneralLinear.map_hopfIdealPointsSubgroup_frobeniusFixedSubring]

end

end TauCeti.TypeDSpinCarrier


