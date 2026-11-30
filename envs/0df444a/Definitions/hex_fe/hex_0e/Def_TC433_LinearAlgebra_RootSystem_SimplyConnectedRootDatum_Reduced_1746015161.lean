-- Prove2me | Definitions.hex_fe.hex_0e.Def_TC433_LinearAlgebra_RootSystem_SimplyConnectedRootDatum_Reduced_1746015161
-- name    : TC433_LinearAlgebra_RootSystem_SimplyConnectedRootDatum_Reduced_1746015161
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-05T15:21:37.578015+00:00
-- url     : https://prove2.me/theorems/fe0e708a-cb00-43a6-94d7-aec0244aba5e
-- title:
--   TauCeti: LinearAlgebra / RootSystem / SimplyConnectedRootDatum / Reduced
-- statement:
--   Compatibility port of the definitions and proved supporting lemmas in TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.Reduced for the concrete CFSG catalog. This module does not assert the classification theorem.
-- source:
--   https://github.com/TauCetiProject/TauCeti/blob/6e0c6acab5f4c6f42e5f5bab9bd5e4e84f74c380/TauCeti/LinearAlgebra/RootSystem/SimplyConnectedRootDatum/Reduced.lean

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Definitions.hex_80.hex_34.Def_TC433_LinearAlgebra_RootSystem_Reduced_d16b67435f
public import Definitions.hex_14.hex_65.Def_TC433_LinearAlgebra_RootSystem_SimplyConnectedRootDatum_Assembly_b7e6ad61d8
public import Definitions.hex_e2.hex_5b.Def_TC433_LinearAlgebra_RootSystem_SimplyConnectedRootDatum_NonSimplyLaced_51ce040e94

/-!
# Reducedness of the pinned root data

The pinned simply connected root data of types `A`, `D`, `E₆`, `E₇`, and `E₈` are reduced. Their
character and cocharacter lattices use different preferred bases, so reducedness is not obtained
by identifying each root with its coroot. Instead, their coordinate constructions all exhibit a
symmetric root--coroot pairing. `RootPairing.isReduced_of_pairing_comm` then rules out nontrivial
multiples among their roots.

These instances supply the reducedness hypothesis needed to apply Mathlib's Geck construction to
the rational scalar extensions of the pinned data. The non-simply-laced cases are supplied by
`TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.NonSimplyLaced`; the final theorem here
joins the two cases uniformly.

## Main results

* Reducedness results for `DynkinType.typeASimplyConnectedRootDatum`,
  `typeDSimplyConnectedRootDatum`, `e6SimplyConnectedRootDatum`,
  `e7SimplyConnectedRootDatum`, and `e8SimplyConnectedRootDatum`.
* `DynkinType.isReduced_simplyConnectedRootDatum_of_isSimplyLaced`: the uniform reducedness
  theorem for every valid simply-laced Dynkin type.
* `DynkinType.isReduced_simplyConnectedRootDatum`: the uniform reducedness theorem for every
  valid Dynkin type.

## References

* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4--6*, Plates I, IV--VII.
* M. Geck, *On the construction of semisimple Lie algebras and Chevalley groups*.
-/

public section
set_option backward.isDefEq.respectTransparency.types false

namespace TauCeti.DynkinType

/-- The pinned simply connected root datum of type `A` is reduced. -/
instance isReduced_typeASimplyConnectedRootDatum (n : ℕ) :
    (typeASimplyConnectedRootDatum n).IsReduced :=
  RootPairing.isReduced_of_pairing_comm _ pairing_typeASimplyConnectedRootDatum_comm

/-- The pinned simply connected root datum of type `D` is reduced. -/
instance isReduced_typeDSimplyConnectedRootDatum (n : ℕ) (hn : 4 ≤ n) :
    (typeDSimplyConnectedRootDatum n hn).IsReduced :=
  RootPairing.isReduced_of_pairing_comm _ (pairing_typeDSimplyConnectedRootDatum_comm hn)

/-- The pinned simply connected root datum of type `E₆` is reduced. -/
instance instIsReducedE6SimplyConnectedRootDatum : e6SimplyConnectedRootDatum.IsReduced :=
  RootPairing.isReduced_of_pairing_comm _ fun i j => by
    simpa only [e6SimplyConnectedRootDatum_pairing] using e6Root_dotProduct_e6Coroot_comm i j

/-- The pinned simply connected root datum of type `E₇` is reduced. -/
instance instIsReducedE7SimplyConnectedRootDatum : e7SimplyConnectedRootDatum.IsReduced :=
  RootPairing.isReduced_of_pairing_comm _ fun i j => by
    simpa only [e7SimplyConnectedRootDatum_pairing] using e7Root_dotProduct_e7Coroot_comm i j

/-- The pinned simply connected root datum of type `E₈` is reduced. -/
instance instIsReducedE8SimplyConnectedRootDatum : e8SimplyConnectedRootDatum.IsReduced :=
  RootPairing.isReduced_of_pairing_comm _ fun i j => by
    simpa only [e8SimplyConnectedRootDatum_pairing] using e8Root_dotProduct_e8Coroot_comm i j

/-- The pinned simply connected root datum of every valid simply-laced Dynkin type is reduced. -/
theorem isReduced_simplyConnectedRootDatum_of_isSimplyLaced (t : DynkinType) (ht : t.Valid)
    (hs : t.IsSimplyLaced) : (t.simplyConnectedRootDatum ht).IsReduced := by
  cases t with
  | A n =>
      rw [simplyConnectedRootDatum_A]
      exact isReduced_typeASimplyConnectedRootDatum n
  | B n => simp at hs
  | C n => simp at hs
  | D n =>
      rw [simplyConnectedRootDatum_D]
      exact isReduced_typeDSimplyConnectedRootDatum n (valid_D.mp ht)
  | E6 =>
      rw [simplyConnectedRootDatum_E6]
      exact instIsReducedE6SimplyConnectedRootDatum
  | E7 =>
      rw [simplyConnectedRootDatum_E7]
      exact instIsReducedE7SimplyConnectedRootDatum
  | E8 =>
      rw [simplyConnectedRootDatum_E8]
      exact instIsReducedE8SimplyConnectedRootDatum
  | F4 => simp at hs
  | G2 => simp at hs

/-- **The pinned integral datum is reduced**, uniformly in the valid Dynkin type. The simply-laced
and non-simply-laced halves are proved by different criteria, so this only joins them. -/
theorem isReduced_simplyConnectedRootDatum (t : DynkinType) (ht : t.Valid) :
    (t.simplyConnectedRootDatum ht).IsReduced := by
  by_cases hs : t.IsSimplyLaced
  · exact isReduced_simplyConnectedRootDatum_of_isSimplyLaced t ht hs
  · exact isReduced_simplyConnectedRootDatum_of_not_isSimplyLaced t ht hs

end TauCeti.DynkinType


