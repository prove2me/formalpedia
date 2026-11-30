-- Prove2me | Definitions.hex_ca.hex_19.Def_Lean4_cover_lemma
-- name    : Lean4_cover_lemma
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T06:09:03.189145+00:00
-- url     : https://prove2.me/theorems/ca19e720-47db-56a3-aed9-e8a3ac620b25
-- title:
--   cover lemma
-- statement:
--   Definitions and structural lemmas for cover lemma, from Arthur742Ramos, adapted with directed-topology helpers by Basold, Bruin, and Lawson (Arthur742Ramos/classical-svk-lean; see pinned Apache-2.0 LICENSE and PROVENANCE.md)'s pinned Classical Seifert-van Kampen theorem for the fundamental groupoid development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/cover_lemma.lean

import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.UnitInterval
import Definitions.hex_67.hex_3b.Def_Lean4_fraction
set_option autoImplicit true
universe u
open scoped unitInterval
namespace UnitIntervalSub
open Set
lemma mem_I_of_mem_interval {t : ℝ} {n i : ℕ} (hi : i < n.succ) (h : t ∈ Icc ((i:ℝ)/↑(n.succ)) (↑(i+1)/↑(n.succ))) :
    t ∈ I := by
  constructor
  exact le_trans (div_nonneg (Nat.cast_nonneg i) (Nat.cast_nonneg n.succ)) h.1
  exact le_trans h.2 ((div_le_one (show (n.succ : ℝ) > 0 by
    exact Nat.cast_pos.mpr (Nat.succ_pos n))).mpr (Nat.cast_le.mpr (Nat.succ_le_of_lt hi)))
end UnitIntervalSub
def UnitSquare : Set (I × I) := Set.univ
def UnitSubrectangle {n m i j : ℕ} (hi : i < n.succ) (hj : j < m.succ) : Set (I × I) :=  setOf $
  fun (a : I × I) =>
    ((Fraction (Nat.succ_pos n) (le_of_lt hi)) ≤ a.1 ∧ a.1 ≤ (Fraction (Nat.succ_pos n) (Nat.succ_le_of_lt hi))) ∧
    (Fraction (Nat.succ_pos m) (le_of_lt hj)) ≤ a.2 ∧ a.2 ≤ (Fraction (Nat.succ_pos m) (Nat.succ_le_of_lt hj))
namespace UnitSubrectangle
open Set
end UnitSubrectangle


