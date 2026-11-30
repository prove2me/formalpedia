-- Prove2me | Definitions.hex_a5.hex_a7.Def_Lean_Code_AbstractBessel
-- name    : Lean_Code_AbstractBessel
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T07:22:51.308059+00:00
-- url     : https://prove2.me/theorems/a5a70301-8224-5aae-a708-430b1f7aad01
-- title:
--   Abstract Bessel
-- statement:
--   Definitions and structural lemmas for Abstract Bessel, from Lukas Liehr, Mitchell A. Taylor, and Peiyang Yu (lukasliehr/GrothendieckBessel; see pinned Apache-2.0 LICENSE and README.md)'s pinned Grothendieck's Theorem for Countable Bessel Sequences with Sharp Constant K = 1 development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/lukasliehr/GrothendieckBessel/blob/f1ad1c7680bce2b1ab4218a02bddd694fb57062a/Lean_Code/AbstractBessel.lean

import Definitions.hex_d4.hex_a2.Def_Lean_Code_UnitIntervalRealization
set_option autoImplicit true
noncomputable section
open scoped BigOperators ComplexConjugate
namespace GrothendieckBessel
universe u
def besselGram
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (x : ℕ → H) : ℕ → ℕ → ℂ :=
  fun j k => inner ℂ (x k) (x j)
end GrothendieckBessel


