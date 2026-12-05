-- Prove2me | Definitions.hex_22.hex_12.Def_pvsnp_indep_core
-- name    : pvsnp_indep_core
-- status  : Definition
-- author  : @LG
-- created : 2026-12-04T23:32:11.489579+00:00
-- url     : https://prove2.me/theorems/22129943-60dc-5501-a116-c8875be5ce8a
-- title:
--   Independence-of-P-vs-NP core: Wainer domination, PA₁, standard complexity functions, approximation and non-uniform rates
-- statement:
--   ## Definition bundle `pvsnp_indep_core` — the definitional layer of Ben-David–Halevi 1991
--
--   This bundle transcribes the definitions of S. Ben-David and S. Halevi, *On the
--   Independence of P versus NP*, Technion CS Technical Report #699 (November
--   1991), into namespace `PvsNPInd`, over the published platform bundles `PvsNP`
--   (Cook 2000) and `NaturalProofs_Defs` (circuit model).
--
--   **Domination and the Wainer hierarchy (Definitions 1.1–1.2).**
--   `PvsNPInd.Dominate f g` says $g$ is *eventually dominated* by $f$: $\exists N,\ \forall n \ge N,\ g(n) < f(n)$.
--   `PvsNPInd.ProvRecur` is the abstract predicate of **PA-provably-recursive**
--   functions; its extension is fixed by Wainer's theorem [Wa70] — exactly the
--   functions dominated by some $F_\alpha$, $\alpha < \varepsilon_0$, where
--   $F_1(n) = 2n$, $F_{k+1}(n) = F_k^{(n)}(n)$, and $\varepsilon_0$ is the first
--   ordinal with $\omega^\alpha = \alpha$. Ackermann's function is $F_\omega$ (see
--   the platform theorem `FamousTheorems.ackermann_not_primitive_recursive`).
--   `PvsNPInd.WDom g` — "$g$ is dominated by the Wainer hierarchy" — is
--   $\exists f,\ \mathrm{ProvRecur}(f) \wedge \mathrm{Dominate}(f, g)$.
--
--   **Standard complexity functions (Definition 2).**
--   `PvsNPInd.SCF f`: $f$ is provably total (`ProvRecur f`), monotone, and
--   unbounded ($\forall n,\ \exists m,\ n \le f(m)$). The paper's *inverse* of $f$,
--   $f^{-1}(n) = \max\{i : f(i) \le n\}$, is `PvsNPInd.invRate`.
--
--   **PA₁ and totality sentences (Section 3.1).**
--   `PvsNPInd.PA1` is provability in $\mathrm{PA}_1 = \mathrm{PA} \cup \{\text{all
--   true } \Pi_1 \text{ sentences}\}$ — the strong variation the paper uses
--   throughout ("Note again that we refer here to our strong variation of PA₁ (See
--   section 3.1)"). `PvsNPInd.TotSent f` is the arithmetized totality sentence of
--   $f$. Both are abstract predicates: the paper uses only their interaction —
--   representation completeness (Lemma 2, Corollary 1) and the Kreisel–Wainer
--   bridge (Lemma 1 [Wa70], Lemma 4) — which enter the theorems as explicit
--   hypotheses.
--
--   **Approximation rates (Definition 5).**
--   For a language `L : ℕ → Bool` and a canonical enumeration of machines
--   `M : ℕ → ℕ → Bool` (paper's standard enumeration: `DESC(i) = Mᵢ` computable in
--   linear time; `Mᵢ` runs at most $n^{\log i}$ steps):
--
--   * `PvsNPInd.approxRate L M i` $= \min\{ n : \forall j \le i,\ \exists x \le n,\ M_j(x) \neq L(x) \}$ — the *approximation rate* $R_L^{\mathcal{C}}(i)$: the least $n$ by which every machine $M_j$, $j \le i$, has already failed on some input of length $\le n$.
--   * `PvsNPInd.ApproxTotal L M` — the rate is total (every prefix of the enumeration fails by the rate).
--   * `PvsNPInd.NotInEnum L M` — "$L$ is decided by none of the enumerated machines": $\forall i,\ \exists x,\ M_i(x) \neq L(x)$; for $L = \mathrm{SAT}$ and $M$ enumerating P this is "$\mathrm{P} \neq \mathrm{NP}$".
--   * `PvsNPInd.NotInEnumBound L M g` — the bounded (arithmetized, $\Pi_1$) form: $\forall i,\ \exists x \le g(i),\ M_i(x) \neq L(x)$.
--
--   **Non-uniform layer (Definition 6).**
--   Against the published `NaturalProofs.Circuit` model (gates, output wire,
--   `Circuit.size = gates.length`, `Circuit.eval`): `PvsNPInd.fromBits` decodes a
--   Boolean vector as a natural number ($\sum_i [\text{bit}_i] \cdot 2^i$),
--   `PvsNPInd.slice L n x = L (fromBits x)` restricts $L$ to inputs of length $n$,
--   `PvsNPInd.nuApproxRate L i` is the *non-uniform approximation rate*
--   $\min\{ n : \text{every } n\text{-input circuit of size} \le n^i \text{ fails on some slice-}n \text{ input} \}$, and `PvsNPInd.InNUPoly L` is membership in $\mathrm{NU}(\mathrm{P})$: $\exists d,\ \forall n,\ \exists C$ of size $\le n^d$ computing the slice $L$ exactly.
-- source:
--   S. Ben-David, S. Halevi, "On the Independence of P versus NP", Technion CS Technical Report #699 (November 1991), https://perma.cc/DH3N-2AAL — Definitions 1–6 and Section 3.1, over the published bundles PvsNP (Cook 2000) and NaturalProofs_Defs

import Mathlib
import Definitions.hex_ed.hex_71.Def_NaturalProofs_Defs

set_option autoImplicit false

/-!
# On the Independence of P versus NP — core definitions

Formalizes the definitional layer of S. Ben-David and S. Halevi, "On the
Independence of P versus NP", Technion Computer Science Technical Report #699
(November 1991), <https://perma.cc/DH3N-2AAL>.

The paper measures the distance between a language and a complexity class by the
**approximation rate** (Definition 5) and characterizes non-provability of
separations in Peano Arithmetic through the **Wainer hierarchy** of
fast-growing functions (Lemma 1, [Wa70]): a total recursive function is provably
total in PA exactly when it is dominated by some `F_α` with `α < ε₀`.

Against the published platform bundle `NaturalProofs_Defs` (the Razborov–Rudich
`Circuit` model, reused here for the non-uniform section), this bundle adds,
in namespace `PvsNPInd`:

* `PvsNPInd.Dominate` / `PvsNPInd.WDom` — domination and "dominated by the
  Wainer hierarchy" (Definitions 1.1–1.2; the hierarchy itself is captured by
  the abstract predicate `ProvRecur` of PA-provably-recursive functions, whose
  extension is fixed by Wainer's theorem);
* `PvsNPInd.SCF` — standard complexity functions (Definition 2: provably total,
  monotone, unbounded);
* `PvsNPInd.PA1` — provability in `PA₁ = PA ∪ {all true Π₁ sentences}`
  (Definition 3.2), and `PvsNPInd.TotSent` — the arithmetized totality sentence
  of a function; both are abstract predicates, since only their interaction
  (soundness; true Π₁ introduction; the Kreisel–Wainer bridge) is used;
* `PvsNPInd.approxRate` — the approximation rate of a language by a class given
  through a canonical enumeration of machines (Definition 5), and
  `PvsNPInd.invRate` — the inverse of a rate (Definition 2);
* `PvsNPInd.ApproxTotal`, `PvsNPInd.NotInEnum`, `PvsNPInd.NotInEnumBound` —
  totality of the rate, the (unbounded and bounded/Π₁ forms of the) separation
  statement "L is decided by none of the enumerated machines";
* the non-uniform layer: `PvsNPInd.fromBits`, `PvsNPInd.slice`,
  `PvsNPInd.nuApproxRate` (Definition 6) and `PvsNPInd.InNUPoly` — membership
  in non-uniform-P (`NU(P) = ⋃ₖ NU(nᵏ)`) in the published `NaturalProofs`
  circuit model.
-/

namespace PvsNPInd

open NaturalProofs

/-! ## Domination and the Wainer hierarchy -/

/-- **Definition 1.1 (domination).** `f` dominates `g` when `g n < f n` for all
sufficiently large `n`. -/
def Dominate (f g : ℕ → ℕ) : Prop := ∃ N, ∀ n ≥ N, g n < f n

/-- **PA-provably-recursive functions** (Definition 1.3). Abstract predicate:
its extension is pinned by Wainer's theorem (Lemma 1, [Wa70]) — a total
recursive function is provably recursive in PA iff it is dominated by some
`F_α` of the Wainer hierarchy with `α < ε₀`. -/
opaque ProvRecur : (ℕ → ℕ) → Prop

/-- **Definition 1.1 + Lemma 1.** `g` is Wainer-dominated: some PA-provably-total
function (equivalently, some `F_α`, `α < ε₀`) dominates `g`. -/
def WDom (g : ℕ → ℕ) : Prop := ∃ f, ProvRecur f ∧ Dominate f g

/-- **Definition 2 (standard complexity function).** A function is an SCF when it
is provably total in PA, monotone, and unbounded. Examples: `nᵏ`, `log n`,
`2ⁿ`, the Ackermann function and its inverse. -/
def SCF (f : ℕ → ℕ) : Prop :=
  ProvRecur f ∧ Monotone f ∧ ∀ n, ∃ m, n ≤ f m

/-! ## Provability in PA₁ -/

/-- **Definition 3.2 (the theory PA₁).** Provability in `PA₁ = PA ∪ {φ : φ is a
Π₁ sentence true in ℕ}`. Abstract predicate; the paper only uses that PA₁ is
sound, proves every true bounded sentence, and (by Lemma 4) has the same
provably-recursive functions as PA. -/
opaque PA1 : Prop → Prop

/-- The arithmetized totality sentence of a function `f` ("`f` is total"),
cf. Definition 1.3. Abstract: only its interaction with `PA1` and `WDom`
(the Kreisel–Wainer bridge of Lemma 1 and Lemma 4) is used. -/
opaque TotSent : (ℕ → ℕ) → Prop

/-! ## Languages, canonical enumerations, approximation rate -/

/-- **Definition 5 (approximation rate).** For a language `L` and a canonical
enumeration `M 0, M 1, …` of a complexity class (machines as deciders
`ℕ → Bool` on length-coded inputs), `approxRate L M i` is the least input
length `n` such that every machine among `M 0, …, M i` disagrees with `L` on
some input of length at most `n`. (`sInf` of the empty set is `0`, which is
exactly the degenerate case where `L` *is* one of the enumerated languages.) -/
-- (Nat.instInfSet is noncomputable)
noncomputable def approxRate (L : ℕ → Bool) (M : ℕ → ℕ → Bool) (i : ℕ) : ℕ :=
  sInf {n : ℕ | ∀ j ≤ i, ∃ x ≤ n, M j x ≠ L x}

/-- **Definition 2 (inverse).** For a total monotone unbounded rate `f`,
`invRate f n` is the largest `i` with `f i ≤ n` (`sSup` of an unbounded set is
`0` by convention; totality hypotheses rule this out where it matters). -/
noncomputable def invRate (f : ℕ → ℕ) (n : ℕ) : ℕ := sSup {i : ℕ | f i ≤ n}

/-- **Totality of the approximation rate** (Lemma 6): the rate is total exactly
when the defining set is inhabited at `approxRate L M i` for every `i` —
equivalently (the equivalence is Lemma 6) when `L` is decided by none of the
enumerated machines. -/
def ApproxTotal (L : ℕ → Bool) (M : ℕ → ℕ → Bool) : Prop :=
  ∀ i, ∀ j ≤ i, ∃ x ≤ approxRate L M i, M j x ≠ L x

/-- **"P ≠ NP" relative to the enumeration** (the unbounded separation
statement): no enumerated machine decides `L`. For `L = SAT` and `M` a canonical
enumeration of P this is the paper's "P ≠ NP". -/
def NotInEnum (L : ℕ → Bool) (M : ℕ → ℕ → Bool) : Prop := ∀ i, ∃ x, M i x ≠ L x

/-- **The Π₁ form of the separation**: for every `i` some input of length at
most `g i` refutes machine `M i`. With `g` PA-provably total this is the
bounded sentence whose truth makes the separation a true Π₁ statement, hence
provable in PA₁. -/
def NotInEnumBound (L : ℕ → Bool) (M : ℕ → ℕ → Bool) (g : ℕ → ℕ) : Prop :=
  ∀ i, ∃ x ≤ g i, M i x ≠ L x

/-! ## The non-uniform side (published NaturalProofs circuit model) -/

/-- Little-endian value of an `n`-bit vector: the input `x : Fin n → Bool` codes
the natural number `Σᵢ (if x i then 2ⁱ else 0)`. -/
def fromBits {n : ℕ} (x : Fin n → Bool) : ℕ :=
  ∑ i : Fin n, if x i then 2 ^ (i : ℕ) else 0

/-- The length-`n` slice of the language `L`, as a Boolean function on `n`-bit
inputs. -/
def slice (L : ℕ → Bool) (n : ℕ) : (Fin n → Bool) → Bool := fun x => L (fromBits x)

/-- **Definition 6 (non-uniform approximation rate).** `nuApproxRate L i` is the
least input length `n` at which no circuit of size at most `n ^ i` computes the
length-`n` slice of `L` (circuits in the published `NaturalProofs` model). -/
noncomputable def nuApproxRate (L : ℕ → Bool) (i : ℕ) : ℕ :=
  sInf {n : ℕ | ∀ C : Circuit (Fin n), C.size ≤ n ^ i →
    ∃ x : Fin n → Bool, C.eval x ≠ slice L n x}

/-- **Non-uniform P** (`NU(P) = ⋃ₖ NU(nᵏ)`, Definition 6 context): `L` has
polynomial-size circuit families in the published `NaturalProofs` model. -/
def InNUPoly (L : ℕ → Bool) : Prop :=
  ∃ d : ℕ, ∀ n, ∃ C : Circuit (Fin n), C.size ≤ n ^ d ∧ ∀ x : Fin n → Bool,
    C.eval x = slice L n x

end PvsNPInd


