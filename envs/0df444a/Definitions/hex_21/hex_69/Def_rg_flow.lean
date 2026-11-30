-- Prove2me | Definitions.hex_21.hex_69.Def_rg_flow
-- name    : rg_flow
-- status  : Definition
-- author  : @LG
-- created : 2026-11-28T14:38:36.188545+00:00
-- url     : https://prove2.me/theorems/2169b8ca-793a-4d43-abc3-af37fc2a41f5
-- title:
--   Coupling space, the beta function as an RG step, and running couplings
-- statement:
--   **Coupling space, the RG step, and running couplings.** The article's § Elementary theory sets the elementary model: "A generic theory is described by a certain function $Z$ of the state variables $\{s_i\}$ and a certain set of coupling constants $\{J_k\}$", and for a transformation of the state variables $\{s_i\} \to \{\tilde s_i\}$ (with fewer $\tilde s_i$ than $s_i$), "if the $Z$ function can be rewritten only in terms of the $\tilde s_i$ by a certain change in the parameters, $\{J_k\} \to \{\tilde J_k\}$, then the theory is said to be renormalizable. The change in the parameters is implemented by a certain beta function: $\{\tilde J_k\} = \beta(\{J_k\})$, which is said to induce a **renormalization group flow** (or RG flow) on the $J$-space. The values of $J$ under the flow are called **running couplings**."
--
--   The formalization models the flow-level content exactly. **Coupling space** is `Couplings k := Fin k → ℝ` — the finite coupling set $\{J_k\}$ indexed abstractly. The **beta function** is an arbitrary self-map `beta : Couplings k → Couplings k`, wrapped by the transparent alias `rgStep beta = beta` recording the interpretation: one RG step (one blocking $\{s_i\} \to \{\tilde s_i\}$ plus the induced parameter change) acts on couplings. The **running couplings** are the iterates: `runningCouplings beta J m := beta^[m] J`, the couplings after $m$ RG steps (the article's $H(T,J) \to H(T',J') \to H(T'',J'')$ iteration, "this process increases the observation scale with each RG step"). A **fixed point** is `IsFixedPoint beta J := beta J = J` — the lede's "special values, known as a 'fixed point', where the field theory is conformally invariant and any running couplings cease to change".
--
--   The blocking transformation itself (the averaging of microscopic variables into blocks) is deliberately not modeled: the article's formal content at flow level is the induced map on couplings, its iterates, and its fixed points, and that is what the theorems of this mission use.
-- source:
--   Wikipedia, 'Renormalization group', https://en.wikipedia.org/wiki/Renormalization_group, §Lead (special values, known as a 'fixed point', where any running couplings cease to change), §Elementary theory (a function Z of the state variables {s_i} and coupling constants {J_k}; {J̃_k} = β({J_k}) induces a renormalization group flow on the J-space; the values of J under the flow are called running couplings), §Simple model: block spins (iterating H(T,J) → H(T',J') increases the observation scale with each RG step)

import Mathlib

/-!
# The renormalization group flow on coupling space

The elementary discrete model of the renormalization group: coupling space,
the beta function as an RG step, the running couplings as its iterates, and
fixed points. Part of the `RenormalizationGroup` namespace shared by the whole
mission.
-/

namespace RenormalizationGroup

/-- **Coupling space**: the article's "certain set of coupling constants
$\{J_k\}$", modeled as finitely many real couplings indexed by an abstract
index set of size $k$. -/
abbrev Couplings (k : ℕ) : Type := Fin k → ℝ

/-- The **renormalization group step**: the article's beta function,
"$\{\tilde J_k\} = \beta(\{J_k\})$, which is said to induce a renormalization
group flow (or RG flow) on the $J$-space". Modeled as an arbitrary
self-map of coupling space; the underlying blocking transformation
$\{s_i\} \to \{\tilde s_i\}$ (which decreases the number of variables) is not
modeled explicitly — the flow-level content is what this mission formalizes. -/
def rgStep {k : ℕ} (beta : Couplings k → Couplings k) : Couplings k → Couplings k :=
  beta

/-- The **running couplings**: "the values of $J$ under the flow", modeled as
the iterates of the RG step — $m$ applications of $\beta$ to the initial
couplings $J$. -/
def runningCouplings {k : ℕ} (beta : Couplings k → Couplings k) (J : Couplings k)
    (m : ℕ) : Couplings k :=
  beta^[m] J

/-- A **fixed point** of the RG flow: "special values, known as a 'fixed
point', where the field theory is conformally invariant and any running
couplings cease to change" — equivalently, where the beta function vanishes,
$\beta(g) = 0$. -/
def IsFixedPoint {k : ℕ} (beta : Couplings k → Couplings k) (J : Couplings k) : Prop :=
  beta J = J

end RenormalizationGroup


