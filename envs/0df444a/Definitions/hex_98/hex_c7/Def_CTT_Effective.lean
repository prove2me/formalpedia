-- Prove2me | Definitions.hex_98.hex_c7.Def_CTT_Effective
-- name    : CTT_Effective
-- status  : Definition
-- author  : @LG
-- created : 2026-12-06T17:04:04.427215+00:00
-- url     : https://prove2.me/theorems/98c76cf4-99bf-5946-ac2b-00e33b96f3b4
-- title:
--   The Church–Turing thesis as a parameterized proposition with an extensionality constraint
-- statement:
--   The schema that separates definition, constraint, and assumption in the Church–Turing thesis:
--
--   1. `CTT.ExtensionalPredicate (Eff : (ℕ →. ℕ) → Prop)` is the constraint any admissible candidate for "effectively computable" must satisfy: membership depends only on the graph of the partial function — if $f$ and $g$ agree pointwise ($\forall n, f\,n = g\,n$), then $\mathrm{Eff}(f) \leftrightarrow \mathrm{Eff}(g)$. This rules out presentations that distinguish intensional data (program size, description length).
--   2. `CTT.ChurchTuringThesis (Eff : (ℕ →. ℕ) → Prop)` is the thesis for a given candidate: $\forall f : \mathbb{N} \rightharpoonup \mathbb{N},\; \mathrm{Eff}(f) \leftrightarrow \mathrm{TuringComputable}(f)$.
--
--   **Formalization Note (anti-circularity).** Effective computability is *not defined here* — it enters only as a parameter $\mathrm{Eff}$, unconstrained except by extensionality. Nothing translates "effective" into machine terms, so the schema is not circular. For $\mathrm{Eff} := \mathrm{TuringComputable}$ the thesis holds trivially (vacuous as a claim); for candidates defined independently of Turing machines — e.g. $\lambda$-definability, `CTT.LambdaComputable` — it is a genuine mathematical statement. The informal Church–Turing thesis itself ("every effectively computable function is Turing-computable") is a conceptual identification, not a provable theorem, and is deliberately not stated as one.
-- source:
--   A. M. Turing, "On computable numbers, with an application to the Entscheidungsproblem", Proceedings of the London Mathematical Society s2-42 (1936), 230-265, https://doi.org/10.1112/plms/s2-42.1.230. and A. Church, "An unsolvable problem of elementary number theory", American Journal of Mathematics 58 (1936), 345-363, https://doi.org/10.2307/2371045. — the two 1936 identifications the schema parameterizes.

import Definitions.hex_09.hex_48.Def_CTT_Turing

/-!
# The Church-Turing thesis as a parameterized proposition

The Church-Turing thesis is *not* a theorem: it identifies an informal,
pre-mathematical notion — effective computability, the practice-bound idea of
a function computable by a finite mechanical procedure — with a formal one.
What mathematics can do is:

1. turn the informal notion into a *parameter* `Eff : (ℕ →. ℕ) → Prop` of a
   proposition, together with a precise, non-circular constraint that any
   admissible candidate must satisfy;
2. exhibit the constraint (extensionality: membership in `Eff` depends only on
   the graph of the function, not on its presentation) — this rules out
   presentations that distinguish intensional data such as program size;
3. state the thesis for a given candidate as
   `CTT.ChurchTuringThesis Eff : ∀ f, Eff f ↔ CTT.TuringComputable f`,
   which for candidates defined *independently of Turing machines* (for
   instance λ-definability, `CTT.LambdaComputable`) is a genuine mathematical
   statement.

Crucially, `Eff` is a parameter: nothing in this file defines
"effectively computable" by translation into machine terms, so the schema is
not circular. Whether a *particular* non-circular `Eff` satisfies the thesis
is then an ordinary mathematical question.
-/

namespace CTT

/-- The extensionality constraint on a candidate effective-computability
predicate: membership depends only on the pointwise graph of the partial
function, never on its description or presentation. -/
def ExtensionalPredicate (Eff : (ℕ →. ℕ) → Prop) : Prop :=
  ∀ f g : ℕ →. ℕ, (∀ n : ℕ, f n = g n) → (Eff f ↔ Eff g)

/-- The Church-Turing thesis for a candidate predicate `Eff`:
a partial function is effectively computable (in the sense of `Eff`)
exactly when it is computable by a Turing machine.
For `Eff` defined independently of Turing machines this is a genuine
mathematical statement; for the informal notion itself it is a conceptual
identification, not a provable theorem. -/
def ChurchTuringThesis (Eff : (ℕ →. ℕ) → Prop) : Prop :=
  ∀ f : ℕ →. ℕ, Eff f ↔ TuringComputable f

end CTT


