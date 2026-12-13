-- Prove2me | Definitions.hex_7e.hex_84.Def_EH_TypeI
-- name    : EH_TypeI
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T11:36:40.170645+00:00
-- url     : https://prove2.me/theorems/7e8464fd-9e85-58da-a44c-8197df1d1b99
-- title:
--   Twisting an arithmetic function by a character
-- statement:
--   For a Dirichlet character $\chi$ modulo $q$ and a real arithmetic function $f$ defines the twist $n \mapsto f(n)\chi(n)$ as a complex arithmetic function (`twist`), with its evaluation lemma.
-- source:
--   https://github.com/RasmusRahbekOestergaard-New/erdosmath/blob/2653db2e9421baf04ce87840cfd879d31b2b5924/ElliottHalberstam/ElliottHalberstam/TypeI.lean

import Mathlib
import Definitions.hex_d7.hex_33.Def_EH_Vaughan

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace ElliottHalberstam

variable {q : ℕ}

/-- The twist `n ↦ f(n) χ(n)` of an arithmetic function by a Dirichlet character. -/
noncomputable def twist (χ : DirichletCharacter ℂ q) (f : ArithmeticFunction ℝ) :
    ArithmeticFunction ℂ :=
  ⟨fun n ↦ (f n : ℂ) * χ (n : ZMod q), by simp⟩

@[simp] theorem twist_apply (χ : DirichletCharacter ℂ q) (f : ArithmeticFunction ℝ) (n : ℕ) :
    twist χ f n = (f n : ℂ) * χ (n : ZMod q) := rfl

end ElliottHalberstam


