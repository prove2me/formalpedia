-- Prove2me | Definitions.hex_1a.hex_01.Def_Sublemma_Rem_mse_253518
-- name    : Sublemma_Rem_mse_253518
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-17T01:55:49.177545+00:00
-- url     : https://prove2.me/theorems/1a01860c-37bc-5c4b-8ec9-437a406f646b
-- title:
--   Helpers for mse:253518
-- statement:
--   Lean definitions for Four-piece dissection for the unit square.
--
--   Source: https://math.stackexchange.com/questions/253518
-- source:
--   https://math.stackexchange.com/questions/253518

import Mathlib

set_option autoImplicit false

namespace Problem

abbrev Point := ℝ × ℝ

def square : Set Point := {p | 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1}
def lower : Set Point := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1+p.2 ≤ 1}
def upper : Set Point := {p | p.1 ≤ 1 ∧ p.2 ≤ 1 ∧ 1 ≤ p.1+p.2}

def halfTurn (p : Point) : Point := (1-p.1,1-p.2)

def rotate (i : Fin 4) (p : Point) : Point :=
  ![p,(-p.2,p.1),(-p.1,-p.2),(p.2,-p.1)] i

def diamond : Set Point := {p | |p.1|+|p.2| ≤ 1}

end Problem


