-- Prove2me | Definitions.hex_df.hex_cd.Def_ProperEqExtensive_L56Clauses
-- name    : ProperEqExtensive_L56Clauses
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-18T20:55:35.85579+00:00
-- url     : https://prove2.me/theorems/dfcd3c5c-7925-5c3b-991b-1d2c4fcd157e
-- title:
--   Gate clauses of an arithmetic circuit (Lemma 5.6)
-- statement:
--   This is the gate-clause system used in the proof of Lemma 5.6 to express circuit evaluation as a formula of the first-order theory of the reals.
--
--   Let $C$ be an arithmetic circuit whose gates are listed in order, each gate using only earlier gates. Let $\tilde x$ be an input assignment and $y$ an assignment of a real number $y[i]$ to every gate $i$. The clause of gate $i$ is:
--
--   1. $y[i]=\tilde x[k]$ if gate $i$ reads input $k$;
--   2. $y[i]=q$ if gate $i$ is the rational constant $q$;
--   3. $y[i]=y[a]+y[b]$, $y[a]-y[b]$ or $y[a]\cdot y[b]$ for an addition, subtraction or multiplication gate with operands $a,b$;
--   4. $\bigl(y[a]\ge y[b]\Rightarrow y[i]=y[a]\bigr)\wedge\bigl(y[b]\ge y[a]\Rightarrow y[i]=y[b]\bigr)$ for a $\max$ gate;
--   5. $\bigl(y[a]\ge y[b]\Rightarrow y[i]=y[b]\bigr)\wedge\bigl(y[b]\ge y[a]\Rightarrow y[i]=y[a]\bigr)$ for a $\min$ gate.
--
--   The predicate $\mathrm{Clauses}(C,\tilde x,y)$ states that every gate clause holds. Each clause is a quantifier-free polynomial condition, so $\exists y\,\mathrm{Clauses}(C,\tilde x,y)$ is an existential formula in the theory of the reals. This is the building block of the formula $\mathrm{AlmostFP}$ in the proof of Lemma 5.6.
--
--   **Formalization Note** Gates are the `Gate` constructors of `Definitions.Def_ProperEqExtensive_Circuit`, gate assignments are functions `ℕ → ℝ`, and the clause of gate `i` is `Gate.clause inp y i`.
-- source:
--   arXiv:2602.10096v1 (The Complexity of Proper Equilibrium in Extensive-Form and Polytope Games), proof of Lemma 5.6 (clauses for +, *, max, min gates in AlmostFP), p. 15 (PDF p. 17).

import Mathlib
import Definitions.hex_4f.hex_8a.Def_ProperEqExtensive_Circuit

noncomputable section

namespace ProperEqExtensive

/-- Lemma 5.6 (proof), p. 15 (PDF 17): the polynomial clause of a single gate `i` for an
assignment `y` of real values to the gates, with input assignment `inp`: `y[i] = x̃[k]` for an
input gate, `y[i] = q` for a constant, `y[i] = y[a] ∘ y[b]` for `+, −, ×`, and for `max`/`min` the
pair of implications `(y[a] ≥ y[b] ⇒ y[i] = y[a]) ∧ (y[b] ≥ y[a] ⇒ y[i] = y[b])` (resp. with
`a, b` swapped in the conclusions). -/
def Gate.clause (inp y : ℕ → ℝ) (i : ℕ) : Gate → Prop
  | .input k => y i = inp k
  | .const q => y i = q
  | .add a b => y i = y a + y b
  | .sub a b => y i = y a - y b
  | .mul a b => y i = y a * y b
  | .max a b => (y b ≤ y a → y i = y a) ∧ (y a ≤ y b → y i = y b)
  | .min a b => (y b ≤ y a → y i = y b) ∧ (y a ≤ y b → y i = y a)

/-- All gate clauses of a circuit hold for the gate assignment `y`. -/
def Circuit.Clauses (C : Circuit) (inp y : ℕ → ℝ) : Prop :=
  ∀ i (h : i < C.gates.length), (C.gates[i]).clause inp y i

end ProperEqExtensive


