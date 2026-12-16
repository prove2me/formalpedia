-- Prove2me | Definitions.hex_37.hex_75.Def_Sublemma_Defs_mo_96347
-- name    : Sublemma_Defs_mo_96347
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-16T20:19:26.960645+00:00
-- url     : https://prove2.me/theorems/37756974-f3e0-5717-bc80-341856711abe
-- title:
--   Definitions for Entropy of repeated Bernoulli trials
-- statement:
--   Supporting definitions for Entropy of repeated Bernoulli trials.
-- source:
--   https://mathoverflow.net/questions/96347

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Sublemma.Defs.mo_96347
noncomputable def weights (p : ℝ) : ℕ → List ℝ
  | 0 => [1]
  | n+1 => (weights p n).map ((1-p)*·) ++ (weights p n).map (p*·)

noncomputable def entropy : List ℝ → ℝ
  | [] => 0
  | x::xs => -x*Real.log x+entropy xs
end Sublemma.Defs.mo_96347


