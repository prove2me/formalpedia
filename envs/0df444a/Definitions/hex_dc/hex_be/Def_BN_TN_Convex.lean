-- Prove2me | Definitions.hex_dc.hex_be.Def_BN_TN_Convex
-- name    : BN_TN_Convex
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T15:00:24.81707+00:00
-- url     : https://prove2.me/theorems/dcbef6fa-6c41-5370-b19f-7233d0a75738
-- title:
--   Convex
-- statement:
--   Definitions and structural lemmas for Convex, from Gabriel Coutinho, Yinchen Liu, Thomás Jung Spier, Quanyu Tang, and Shengtong Zhang (ShengtongZhang-alt/BN; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Proof of the Bollobás–Nikiforov conjecture and weighted spectral graph inequality development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/ShengtongZhang-alt/BN/blob/4625b2daaa48a5d1781315e78d933cc78ea6e0fb/BN/TN/Convex.lean

import Definitions.hex_d9.hex_3a.Def_BN_TN_Basic
import Mathlib.Analysis.Convex.Slope
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
set_option autoImplicit true
open Function Matrix Set
namespace BN
variable {f : ℝ → ℝ}
def row3 (f : ℝ → ℝ) (t : ℝ) : Fin 3 → ℝ := ![1, t, f t]
def convexRowMatrix {ι : Type*} (f : ℝ → ℝ) (t : ι → ℝ) : Matrix ι (Fin 3) ℝ :=
  fun i j ↦ row3 f (t i) j
def row3Triple (t u v : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  of ![row3 f t, row3 f u, row3 f v]
def row3Pair (t u : ℝ) (J : Fin 2 → Fin 3) : Matrix (Fin 2) (Fin 2) ℝ :=
  of ![row3 f t ∘ J, row3 f u ∘ J]
end BN


