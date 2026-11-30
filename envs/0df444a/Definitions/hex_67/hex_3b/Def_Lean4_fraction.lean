-- Prove2me | Definitions.hex_67.hex_3b.Def_Lean4_fraction
-- name    : Lean4_fraction
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T06:07:31.141479+00:00
-- url     : https://prove2.me/theorems/673be9c2-26a7-5669-b0cd-bbcbee23dd46
-- title:
--   fraction
-- statement:
--   Definitions and structural lemmas for fraction, from Arthur742Ramos, adapted with directed-topology helpers by Basold, Bruin, and Lawson (Arthur742Ramos/classical-svk-lean; see pinned Apache-2.0 LICENSE and PROVENANCE.md)'s pinned Classical Seifert-van Kampen theorem for the fundamental groupoid development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Arthur742Ramos/classical-svk-lean/blob/874680e16db88b4a41daadf56eafbac79fd2f748/Lean4/fraction.lean

import Mathlib.Topology.Connected.PathConnected
import Mathlib.Tactic
set_option autoImplicit true
open scoped unitInterval
noncomputable section
@[reducible]
def Fraction {i n : ℕ} (hn : 0 < n) (hi : i ≤ n) : I :=
  ⟨(i : ℝ)/(n : ℝ), ⟨div_nonneg (Nat.cast_nonneg i) (Nat.cast_nonneg n), (div_le_one (Nat.cast_pos.mpr hn)).mpr (Nat.cast_le.mpr hi)⟩⟩
namespace Fraction
@[reducible]
def ofPos {n : ℕ} (hn : 0 < n) : I := Fraction hn (Nat.succ_le_iff.mpr hn)
end Fraction


