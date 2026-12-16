-- Prove2me | Definitions.hex_83.hex_9f.Def_Sublemma_Defs_mo_249345
-- name    : Sublemma_Defs_mo_249345
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-16T20:19:24.463832+00:00
-- url     : https://prove2.me/theorems/839f5a8e-8d77-56dc-bec2-26a2149dcb88
-- title:
--   Definitions for Makespan and squared load for six jobs on three machines
-- statement:
--   Supporting definitions for Makespan and squared load for six jobs on three machines.
-- source:
--   https://mathoverflow.net/questions/249345

import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Basic

set_option autoImplicit false

namespace Sublemma.Defs.mo_249345
def xs : Fin 6 → ℕ := ![13, 9, 9, 6, 6, 6]

def load (σ : Fin 6 → Fin 3) (j : Fin 3) : ℕ := ∑ i, if σ i = j then xs i else 0

def makespan (σ : Fin 6 → Fin 3) : ℕ := Finset.univ.sup (load σ)

def sumsq (σ : Fin 6 → Fin 3) : ℕ := ∑ j, load σ j ^ 2
end Sublemma.Defs.mo_249345


