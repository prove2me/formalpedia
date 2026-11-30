-- Prove2me | Definitions.hex_fc.hex_87.Def_Scott1980_Neighborhood_RationalPrimrec
-- name    : Scott1980_Neighborhood_RationalPrimrec
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T18:47:53.467493+00:00
-- url     : https://prove2.me/theorems/fc879023-8b8b-5c76-b38e-01782e6a86dd
-- title:
--   Rational Primrec
-- statement:
--   Definitions and structural lemmas for Rational Primrec, from Lars Warren Ericson (catskillsresearch/scott1980; see pinned Apache-2.0 LICENSE, NOTICE, and formalization.yaml)'s pinned Scott 1981: Universality of the neighborhood system U (Theorem 8.8) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/RationalPrimrec.lean

import Definitions.hex_0f.hex_08.Def_Scott1980_Neighborhood_Recursive
set_option autoImplicit true
namespace Scott1980.Neighborhood
open Domain.Recursive
def decodeInt (c : ℕ) : ℤ := (c.unpair.1 : ℤ) - (c.unpair.2 : ℤ)
def encodeInt (z : ℤ) : ℕ := Nat.pair z.toNat (-z).toNat
def decodeRat (c : ℕ) : ℚ := mkRat (decodeInt c.unpair.1) (c.unpair.2 + 1)
def encodeRat (q : ℚ) : ℕ := Nat.pair (encodeInt q.num) (q.den - 1)
def qNumP (c : ℕ) : ℕ := c.unpair.1.unpair.1
def qNumN (c : ℕ) : ℕ := c.unpair.1.unpair.2
def qDen (c : ℕ) : ℕ := c.unpair.2 + 1
def ratLeCode (t : ℕ) : ℕ :=
  let c1 := t.unpair.1; let c2 := t.unpair.2
  isZero ((qNumP c1 * qDen c2 + qNumN c2 * qDen c1) -
    (qNumP c2 * qDen c1 + qNumN c1 * qDen c2))
def ratLtCode (t : ℕ) : ℕ := 1 - ratLeCode (Nat.pair t.unpair.2 t.unpair.1)
def ratMaxCode (t : ℕ) : ℕ := selectFn (ratLeCode t) t.unpair.2 t.unpair.1
def ratMinCode (t : ℕ) : ℕ := selectFn (ratLeCode t) t.unpair.1 t.unpair.2
def zeroCode : ℕ := Nat.pair (Nat.pair 0 0) 0
def oneCode : ℕ := Nat.pair (Nat.pair 1 0) 0
def ratMidCode (t : ℕ) : ℕ :=
  let c1 := t.unpair.1; let c2 := t.unpair.2
  Nat.pair (Nat.pair (qNumP c1 * qDen c2 + qNumP c2 * qDen c1)
                      (qNumN c1 * qDen c2 + qNumN c2 * qDen c1))
    (2 * qDen c1 * qDen c2 - 1)
end Scott1980.Neighborhood


