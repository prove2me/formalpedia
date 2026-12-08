-- Prove2me | Definitions.hex_c8.hex_ae.Def_KurodaLBA_Order
-- name    : KurodaLBA_Order
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:34:13.998584+00:00
-- url     : https://prove2.me/theorems/c8ae9da6-09ba-5937-b364-bc60976a3a97
-- title:
--   Definition 1: order of a grammar; equivalent grammars
-- statement:
--   A grammar is **of order $n$** if no string of length greater than $n$ appears in any of its rules, i.e. both sides of every rule have length at most $n$. Two grammars $G,G'$ are **equivalent** if $L(G)=L(G')$.
--
--   **Formalization Note** The paper defines order for context-sensitive (noncontracting) grammars; the predicate is defined for every grammar and the theorems add noncontraction as a hypothesis or conclusion.
-- source:
--   Kuroda, Inform. Control 7 (1964), Definition 1, p. 210

import Mathlib
import Definitions.hex_af.hex_6e.Def_KurodaLBA_Grammar

/-!
Definition 1 of Kuroda, Inform. Control 7 (1964), p. 210: the order of a grammar, and
equivalence of grammars.
-/

namespace KurodaLBA

variable {α : Type}

/-- Definition 1 (p. 210): `G` is of order `n` if no string of length greater than `n` appears
in any rule of `G` (both sides of every rule have length `≤ n`). -/
def Grammar.HasOrder (G : Grammar α) (n : ℕ) : Prop :=
  ∀ r ∈ G.rules, r.1.length ≤ n ∧ r.2.length ≤ n

/-- Definition 1 (p. 210): two grammars are equivalent if they generate the same language. -/
def Grammar.Equivalent (G G' : Grammar α) : Prop :=
  G.language = G'.language

end KurodaLBA


