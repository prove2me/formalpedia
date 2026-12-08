-- Prove2me | Definitions.hex_15.hex_37.Def_KurodaLBA_Noncontracting
-- name    : KurodaLBA_Noncontracting
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:34:09.980853+00:00
-- url     : https://prove2.me/theorems/153789f3-8b98-5688-9bec-d4c32cd33091
-- title:
--   Noncontracting grammars (the Section 1 sense of 'context-sensitive')
-- statement:
--   A grammar is **noncontracting** if every rule $\varphi\to\psi$ satisfies $|\varphi|\le|\psi|$. In Section 1 of the paper such grammars are also called context-sensitive (p. 210).
-- source:
--   Kuroda, Inform. Control 7 (1964), Section 1, p. 210

import Mathlib
import Definitions.hex_af.hex_6e.Def_KurodaLBA_Grammar

/-!
Noncontracting grammars — Kuroda, Inform. Control 7 (1964), Section 1, p. 210: a grammar each
of whose rules `φ → ψ` has `|φ| ≤ |ψ|`.  In Section 1 of the paper such grammars are also
called "context-sensitive".
-/

namespace KurodaLBA

variable {α : Type}

/-- `G` is noncontracting (the Section 1 sense of "context-sensitive", p. 210): every rule
`φ → ψ` has `|φ| ≤ |ψ|`. -/
def Grammar.IsNoncontracting (G : Grammar α) : Prop :=
  ∀ r ∈ G.rules, r.1.length ≤ r.2.length

end KurodaLBA


