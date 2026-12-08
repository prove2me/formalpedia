-- Prove2me | Definitions.hex_de.hex_aa.Def_KurodaLBA_LinearBoundedGrammar
-- name    : KurodaLBA_LinearBoundedGrammar
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:34:42.431826+00:00
-- url     : https://prove2.me/theorems/deaab5e7-9fb2-526c-bede-a66a3d45751b
-- title:
--   Definitions 2 and 3: length-preserving and linear-bounded grammars
-- statement:
--   **Definition 2.** A grammar with initial symbol $S$ is **length-preserving** if for every rule $\varphi\to\psi$, either $\varphi=S$, or $\psi$ does not contain $S$ and $|\varphi|=|\psi|$.
--
--   **Definition 3.** A context-sensitive (noncontracting) grammar is **linear-bounded** if it is of order 2, length-preserving, and every rule $S\to EF$ has $E=S$.
--
--   **Formalization Note** `IsLinearBounded` includes noncontraction, since Definition 3 is stated for context-sensitive grammars in the Section 1 sense.
-- source:
--   Kuroda, Inform. Control 7 (1964), Definitions 2 and 3, p. 211

import Mathlib
import Definitions.hex_af.hex_6e.Def_KurodaLBA_Grammar
import Definitions.hex_15.hex_37.Def_KurodaLBA_Noncontracting
import Definitions.hex_c8.hex_ae.Def_KurodaLBA_Order

/-!
Definitions 2 and 3 of Kuroda, Inform. Control 7 (1964), p. 211: length-preserving and
linear-bounded (context-sensitive, i.e. noncontracting) grammars.
-/

namespace KurodaLBA

variable {α : Type}

/-- Definition 2 (p. 211): `G` is length-preserving if for every rule `φ → ψ`, either `φ` is the
initial symbol, or `ψ` does not contain the initial symbol and `|φ| = |ψ|`. -/
def Grammar.IsLengthPreserving (G : Grammar α) : Prop :=
  ∀ r ∈ G.rules, r.1 = [Sum.inr G.S] ∨ (Sum.inr G.S ∉ r.2 ∧ r.1.length = r.2.length)

/-- Definition 3 (p. 211): a context-sensitive (Section 1 sense: noncontracting) grammar is
linear-bounded if it is of order 2, length-preserving, and every rule `S → EF` (`S` the initial
symbol) has `E = S`. -/
def Grammar.IsLinearBounded (G : Grammar α) : Prop :=
  G.IsNoncontracting ∧ G.HasOrder 2 ∧ G.IsLengthPreserving ∧
    ∀ r ∈ G.rules, ∀ E F : α ⊕ G.N, r.1 = [Sum.inr G.S] → r.2 = [E, F] → E = Sum.inr G.S

end KurodaLBA


