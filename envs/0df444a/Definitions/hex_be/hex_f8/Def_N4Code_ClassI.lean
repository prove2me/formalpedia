-- Prove2me | Definitions.hex_be.hex_f8.Def_N4Code_ClassI
-- name    : N4Code_ClassI
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T19:29:15.71257+00:00
-- url     : https://prove2.me/theorems/bef87fb1-e4b3-4c53-9896-1a1869adecc5
-- title:
--   Class I
-- statement:
--   Definitions and structural lemmas for Class I, from Shenghao Yang, Yanyan Dong (shhyang/n4code_lean; see pinned Apache-2.0 LICENSE)'s pinned N4Code: optimal finite-length block codes of size four for binary symmetric channels development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/shhyang/n4code_lean/blob/1a501146e430d46c355aa937689f88f24e5ea822/N4Code/ClassI.lean

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
set_option autoImplicit true
namespace N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
abbrev Y5WeightCond {n : ℕ} (C : Code n) (w3 w5 w6 : ℕ) : Prop :=
  count C 6 + 2 * w5 = count C 5 + 2 * w6 ∧
  count C 3 + count C 5 + 1 ≤ 2 * (w3 + w5) ∧
  count C 3 + 2 * w6 + 1 ≤ 2 * w3 + count C 6
abbrev dRow3WeightEq {n : ℕ} (C : Code n) (w3 w5 w6 d : ℕ) : Prop :=
  (count C 3 - w3) + (count C 5 - w5) + w6 = d
abbrev Y3WeightCondA {n : ℕ} (C : Code n) (w3 w5 w6 : ℕ) : Prop :=
  count C 5 + count C 6 ≥ 2 * (w5 + w6) ∧
  count C 3 + count C 6 = 2 * (w3 + w6) ∧
  count C 3 + count C 5 ≥ 2 * (w3 + w5) + 1
abbrev Y3WeightCondB {n : ℕ} (C : Code n) (w3 w5 w6 : ℕ) : Prop :=
  2 * (w5 + w6) ≥ count C 5 + count C 6 + 1 ∧
  count C 3 + 2 * w5 = count C 5 + 2 * w3 ∧
  count C 3 + 2 * w6 ≥ count C 6 + 2 * w3 + 1
abbrev dRow2WeightEq {n : ℕ} (C : Code n) (w3 w5 w6 d : ℕ) : Prop :=
  1 + (count C 3 - w3) + w5 + (count C 6 - w6) = d
def swap12 : Equiv (Fin 4) (Fin 4) := Equiv.swap (1 : Fin 4) (2 : Fin 4)
def swap12Code {n : ℕ} (C : Code n) : Code n := fun u => rowPermute swap12 (C u)
def swapVal12 (i : ℕ) : ℕ :=
  if i = 3 then 5 else if i = 5 then 3 else i
abbrev W5mem {n : ℕ} (C : Code n) (d w3 w6 : ℕ) : Prop :=
  count C 3 + count C 6 + 2 ≤ 2 * (w3 + w6) ∧
  2 * w6 + count C 3 + 2 ≤ 2 * w3 + count C 6 ∧
  n + count C 3 + 1 ≤ 2 * w3 + 2 * d ∧
  w3 ≤ count C 3 ∧ w6 ≤ count C 6
abbrev W3primeMem {n : ℕ} (C : Code n) (d w3 w6 : ℕ) : Prop :=
  count C 3 + count C 6 + 2 ≤ 2 * (w3 + w6) ∧
  2 * w6 + count C 3 + 2 ≤ 2 * w3 + count C 6 ∧
  n + count C 3 + 1 ≤ 2 * w3 + 2 * d ∧
  count C 3 ≤ 2 * w3 + count C 6 ∧
  2 * w3 ≤ count C 3 + count C 6 ∧
  count C 6 ≤ 2 * w6 + count C 3 ∧
  2 * w6 ≤ count C 3 + count C 6
abbrev dRow3Less {n : ℕ} (C : Code n) (w3 w5 w6 d : ℕ) : Prop :=
  (count C 3 - w3) + (count C 5 - w5) + w6 < d
abbrev dRow2Le {n : ℕ} (C : Code n) (w3 w5 w6 d : ℕ) : Prop :=
  1 + (count C 3 - w3) + w5 + (count C 6 - w6) ≤ d
def w5Arg {n : ℕ} (C : Code n) (w6 : ℕ) : ℕ :=
  if count C 5 ≤ count C 6 then w6 - (count C 6 - count C 5) / 2
  else (count C 5 - count C 6) / 2 + w6
def W5Sum {n : ℕ} (C : Code n) (d : ℕ) : ℕ :=
  ∑ w3 ∈ Finset.Icc 0 (count C 3),
    ∑ w6 ∈ Finset.Icc 0 (count C 6),
      if W5mem C d w3 w6 then
        Nat.choose (count C 3) w3 * Nat.choose (count C 5) (w5Arg C w6) *
          Nat.choose (count C 6) w6
      else 0
def w5ArgY3 {n : ℕ} (C : Code n) (w3 : ℕ) : ℕ :=
  (count C 5 - count C 3) / 2 + w3
abbrev W3mem {n : ℕ} (C : Code n) (d w3 w6 : ℕ) : Prop :=
  count C 3 + count C 6 + 1 ≤ 2 * (w3 + w6) ∧
  2 * w3 + count C 6 + 1 ≤ 2 * w6 + count C 3 ∧
  n + count C 6 + 1 ≤ 2 * w6 + 2 * d ∧
  w3 ≤ count C 3 ∧ w6 ≤ count C 6
def W3Sum {n : ℕ} (C : Code n) (d : ℕ) : ℕ :=
  ∑ w3 ∈ Finset.Icc 0 (count C 3),
    ∑ w6 ∈ Finset.Icc 0 (count C 6),
      if W3mem C d w3 w6 then
        Nat.choose (count C 3) w3 * Nat.choose (count C 5) (w5ArgY3 C w3) *
          Nat.choose (count C 6) w6
      else 0
def W3primeSum {n : ℕ} (C : Code n) (d : ℕ) : ℕ :=
  ∑ w3 ∈ Finset.Icc 0 (count C 3),
    ∑ w6 ∈ Finset.Icc 0 (count C 6),
      if W3primeMem C d w3 w6 then
        Nat.choose (count C 3) (w6 - (count C 6 - count C 3) / 2) *
        Nat.choose (count C 5) (w5Arg C w6) *
        Nat.choose (count C 6) ((count C 6 - count C 3) / 2 + w3)
      else 0
def W3primeSumWide {n : ℕ} (C : Code n) (d : ℕ) : ℕ :=
  ∑ w3 ∈ Finset.Icc 0 ((count C 3 + count C 6) / 2),
    ∑ w6 ∈ Finset.Icc 0 ((count C 3 + count C 6) / 2),
      if W3primeMem C d w3 w6 then
        Nat.choose (count C 3) (w6 - (count C 6 - count C 3) / 2) *
        Nat.choose (count C 5) (w5Arg C w6) *
        Nat.choose (count C 6) ((count C 6 - count C 3) / 2 + w3)
      else 0
def swap36Code {n : ℕ} (C : Code n) : Code n := fun u =>
  if colVal (C u) = 3 then col6 else if colVal (C u) = 6 then col3 else C u
def swapVal36 (i : ℕ) : ℕ :=
  if i = 3 then 6 else if i = 6 then 3 else i
abbrev Y5HighCondC3one {n : ℕ} (C : Code n) (w1 w5 w6 : ℕ) : Prop :=
  w1 + w5 + (count C 6 - w6) = (count C 1 - w1) + (count C 5 - w5) + w6 + 1 ∧
    count C 6 + 1 ≤ 2 * w6 ∧ 2 * w5 + 1 ≤ count C 5
abbrev Y5LowCondC3one {n : ℕ} (C : Code n) (w1 w5 w6 : ℕ) : Prop :=
  w1 + w5 + (count C 6 - w6) = (count C 1 - w1) + (count C 5 - w5) + w6 + 1 ∧
    count C 6 + 3 ≤ 2 * w6 ∧ 2 * w5 + 3 ≤ count C 5
abbrev Y5WeightCondC3zero {n : ℕ} (C : Code n) (w1 w5 w6 : ℕ) : Prop :=
  w1 + w5 + (count C 6 - w6) = (count C 1 - w1) + (count C 5 - w5) + w6 + 1 ∧
    count C 6 + 1 ≤ 2 * w6 ∧ 2 * w5 + 1 ≤ count C 5
abbrev Y5WeightCondC3one {n : ℕ} (C : Code n) (w3 w1 w5 w6 : ℕ) : Prop :=
  w3 ≤ 1 ∧
    w1 + w5 + (count C 6 - w6) = (count C 1 - w1) + (count C 5 - w5) + w6 + 1 ∧
    count C 6 + 3 ≤ 2 * (w3 + w6) ∧
    2 * w5 + 3 ≤ 2 * w3 + count C 5
end N4Code


