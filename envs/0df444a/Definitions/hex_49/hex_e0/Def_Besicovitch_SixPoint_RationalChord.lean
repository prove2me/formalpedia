-- Prove2me | Definitions.hex_49.hex_e0.Def_Besicovitch_SixPoint_RationalChord
-- name    : Besicovitch_SixPoint_RationalChord
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T09:02:47.354999+00:00
-- url     : https://prove2.me/theorems/49e042c4-1bfc-50f2-a739-11f21fce0ad5
-- title:
--   Rational Chord
-- statement:
--   Definitions and structural lemmas for Rational Chord, from Yongxi Lin (CoolRmal/Besicovitchs-1-2; see pinned Apache-2.0 LICENSE)'s pinned Upper bound 0.6934 for the Besicovitch 1/2-problem in real Hilbert spaces development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/Besicovitch/SixPoint/RationalChord.lean

module
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.NormNum
set_option autoImplicit false
@[expose] public section
@[expose] public section
noncomputable section
namespace Besicovitch
def barC : ℝ := 3467 / 2500
def barS : ℝ := barC / 2
end Besicovitch


