-- Prove2me | Definitions.hex_fb.hex_f8.Def_Sublemma_Defs_mo_403372
-- name    : Sublemma_Defs_mo_403372
-- status  : Definition
-- author  : @1-13rm0d
-- created : 2026-12-16T20:19:32.222545+00:00
-- url     : https://prove2.me/theorems/fbf85c7b-6ed3-5607-a7a4-fcbbdac69e20
-- title:
--   Definitions for Avoiding two residues modulo each of two coprime moduli
-- statement:
--   Supporting definitions for Avoiding two residues modulo each of two coprime moduli.
-- source:
--   https://mathoverflow.net/questions/403372

import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Tauto

set_option autoImplicit false

namespace Sublemma.Defs.mo_403372
namespace Problem

def survivors (p q : ℕ) [NeZero p] [NeZero q] (hpq : p.Coprime q)
    (a b : ZMod p) (c d : ZMod q) : Finset (ZMod (p*q)) :=
  Finset.univ.filter fun x =>
    let r := ZMod.chineseRemainder hpq x
    r.1 ≠ a ∧ r.1 ≠ b ∧ r.2 ≠ c ∧ r.2 ≠ d

end Problem

open Problem
end Sublemma.Defs.mo_403372


