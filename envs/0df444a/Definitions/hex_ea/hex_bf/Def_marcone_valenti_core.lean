-- Prove2me | Definitions.hex_ea.hex_bf.Def_marcone_valenti_core
-- name    : marcone_valenti_core
-- status  : Definition
-- author  : @LG
-- created : 2026-12-05T16:18:25.873179+00:00
-- url     : https://prove2.me/theorems/eabfb8e1-8f97-5d58-930e-0cd2a3e9d654
-- title:
--   The Ramsey space [N^N]: subsequences, homogeneous solutions, the Ramsey property, phi_f-pullback slices, the shift theta_n, domains of the open/clopen Ramsey theorem, and opaque Weihrauch markers
-- statement:
--   # `marcone_valenti_core` — the Ramsey space $[\mathbb{N}^\mathbb{N}]$, homogeneous solutions, and the 8 Ramsey-theorem problems
--
--   ## Source
--
--   Alberto Marcone and Manlio Valenti, *"The open and clopen Ramsey theorems in the
--   Weihrauch lattice"*, **Journal of Symbolic Logic** 86(2) (2021) 499–522,
--   DOI 10.1017/jsl.2021.10, §3–§4 (Definitions 3.5, 4.1, 4.2 and the problems of §2).
--
--   ## The paper's setting (verbatim)
--
--   §3: the space $[\mathbb{N}^\mathbb{N}]$ is "the space of total functions $f : \mathbb{N}
--   \to\mathbb{N}$ that are strictly increasing (i.e. $n < m \Rightarrow f(n) < f(m))$".
--   Notation: "If $f, g \in \mathbb{N}^\mathbb{N}$ we denote the composition $f \circ g$ by
--   $fg$. Moreover, we write $f \sqsubseteq g$ if $f$ is a subsequence of $g$, i.e. if there
--   exists $h \in [\mathbb{N}]^\mathbb{N}$ s.t. $f = gh$. In particular for every
--   $h \in [\mathbb{N}]^\mathbb{N}$ we have $gh \sqsubseteq g$."
--
--   §3: "Let $P \subseteq [\mathbb{N}]^\mathbb{N}$. We say that $f$ is a homogeneous solution
--   for $P$ iff $(\forall g \in [\mathbb{N}]^\mathbb{N})(fg \in P) \vee (\forall g \in
--   [\mathbb{N}]^\mathbb{N})(fg \notin P)$. If $f$ is homogeneous for $P$ we say that $f$
--   lands in $P$ if the first disjunct holds, i.e. if $(\forall g \in
--   [\mathbb{N}]^\mathbb{N})(fg \in P)$. Vice versa, if $(\forall g \in
--   [\mathbb{N}]^\mathbb{N})(fg \notin P)$ then we say that $f$ avoids $P$. A set
--   $P \subseteq [\mathbb{N}]^\mathbb{N}$ is called Ramsey (or we say that it has the Ramsey
--   property) iff it has a homogeneous solution. We will denote the set of homogeneous
--   solutions for $P$ (which may either land in it or avoid it) with $\mathrm{HS}(P)$."
--
--   Prop. 3.1: "every $f \in [\mathbb{N}]^\mathbb{N}$ induces a $f$-computable homeomorphism
--   $\varphi_f : [\mathbb{N}]^\mathbb{N} \to [f]_\mathbb{N}$ defined as $\varphi_f(p) := n
--   \mapsto f(p(n))$ … In particular this homeomorphism preserves subsequences, i.e. for
--   every $q \sqsubseteq p$ we have $\varphi_f(q) \sqsubseteq \varphi_f(p)$."
--
--   Def. 3.5: "For every $n > 1$ let $\mathrm{pow}_n := i \mapsto n^{i+1}$. We can define the
--   map $\theta_n$ … $\theta_n(f) := \mathrm{pow}_n \circ f = i \mapsto n^{f(i)+1}$. It is
--   clear that $\theta_n$ is a computable injection with computable inverse."
--
--   Def. 4.1 (domains): "$\mathrm{dom}(\mathrm{FindHS}_{\Sigma^0_1}) := \{P \in
--   \Sigma^0_1([\mathbb{N}]^\mathbb{N}) : \mathrm{HS}(P) \cap P \neq \emptyset\}$;
--   $\mathrm{dom}(\mathrm{FindHS}_{\Pi^0_1}) := \{P : \mathrm{HS}(P) \setminus P \neq
--   \emptyset\}$; $\mathrm{dom}(\mathrm{wFindHS}_{\Sigma^0_1}) := \{P : \mathrm{HS}(P)
--   \subseteq P\}$; $\mathrm{dom}(\mathrm{wFindHS}_{\Pi^0_1}) := \{P : \mathrm{HS}(P) \cap P
--   = \emptyset\}$."
--
--   ## Formalization
--
--   All declarations are in namespace `MarconeValenti2021` with an explicit universe `u`.
--
--   * `Subseq g f := ∃ h, StrictMono h ∧ g = f ∘ h` — the paper's $g \sqsubseteq f$ ($g$ is
--     a subsequence of $f$).
--   * `LandsIn P f := ∀ g, Subseq g f → P g` and `Avoids P f := ∀ g, Subseq g f → ¬ P g` —
--     the two disjuncts of homogeneity; `HomogeneousFor P f := LandsIn P f ∨ Avoids P f`;
--     `Ramsey P := ∃ f, StrictMono f ∧ HomogeneousFor P f`.
--   * `Pullback f P := {p | StrictMono p ∧ f ∘ p ∈ P}` — the preimage of the slice
--     $P \cap [f]_\mathbb{N}$ under $\varphi_f$; membership in it is *definitionally*
--     `StrictMono p ∧ f ∘ p ∈ P`, which makes the slicing proofs transparent.
--   * `shift n f := fun i => n ^ (f i + 1)` — the paper's $\theta_n$; for `n > 1` it is
--     injective by `Nat.pow_right_injective`.
--   * The four domain predicates `DomFindHSIn`, `DomWFindHSIn`, `DomFindHSAvoid`,
--     `DomWFindHSAvoid` formalize the domains of Definition 4.1 (and, verbatim, the clopen
--     analogues of Definition 4.2).
--   * A problem is a relation `Prob I O := I → O → Prop`; the eight problems of
--     Definitions 4.1/4.2 are given by their solution graphs (`openRTProb`,
--     `findHSInProb`, `wfindHSInProb`, `findHSAvoidProb`, `wfindHSAvoidProb`,
--     `cloRTProb`, `findHSCloProb`, `wfindHSCloProb`).
--   * The represented-space/realizer layer is left opaque: `WeihRed` ($\leq_W$), `Star`
--     (the compositional product $\star$), and the benchmark problems `ucNN`
--     ($\mathrm{UC}_{\mathbb{N}^\mathbb{N}}$), `cNN` ($\mathrm{C}_{\mathbb{N}^\mathbb{N}}$),
--     `tcNN` ($\mathrm{TC}_{\mathbb{N}^\mathbb{N}}$), `sTCNN`
--     ($\mathrm{sTC}_{\mathbb{N}^\mathbb{N}}$, Def. 4.17). `WEquiv` is $\equiv_W$ and
--     `WStrict` is $<_W$.
-- source:
--   Alberto Marcone and Manlio Valenti, "The open and clopen Ramsey theorems in the Weihrauch lattice", Journal of Symbolic Logic 86(2) (2021) 499-522, DOI 10.1017/jsl.2021.10, Sections 3-4 (the space [N^N], homogeneous solutions, Proposition 3.1's homeomorphism phi_f, Definition 3.5 theta_n, Definitions 4.1/4.2, Section 2's UC/C/TC/sTC problems and Weihrauch reducibility)

import Mathlib

/-!
# The open and clopen Ramsey theorems in the Weihrauch lattice — core definitions

Formalization of Alberto Marcone and Manlio Valenti, "The open and clopen Ramsey
theorems in the Weihrauch lattice", Journal of Symbolic Logic 86(2) (2021),
pp. 499-522, DOI 10.1017/jsl.2021.10.

The paper studies the open Ramsey theorem (every open set `P ⊆ [ℕ^ℕ]` has a
homogeneous solution) and its clopen counterpart in the Weihrauch lattice.  The
space `[ℕ^ℕ]` is the set of strictly increasing functions `ℕ → ℕ`; a sequence
`g` is a subsequence of `f` (written `g ⊑ f`) iff `g = f ∘ h` for some strictly
increasing `h`.

This bundle formalizes:
* the subsequence relation `Subseq` and the notions of homogeneous solution
  (`LandsIn`, `Avoids`, `HomogeneousFor`), and of Ramsey set (`Ramsey`);
* the `φ_f`-pullback slice used in Proposition 3.1 (`Pullback`);
* the shift/`θ_n` map of Definition 3.5 (`shift`);
* the domain predicates of the strong and weak versions of the open/clopen
  Ramsey theorem (Definitions 4.1 and 4.2);
* the eight multivalued functions corresponding to the various versions of the
  two Ramsey theorems, modeled as relations (`Prob`);
* opaque markers for the Weihrauch-lattice machinery that is beyond the scope
  of this formalization (Weihrauch reducibility `WeihRed`, the compositional
  product `Star`, and the problems `UC_ℕ^ℕ`, `C_ℕ^ℕ`, `TC_ℕ^ℕ`, `sTC_ℕ^ℕ`).

Modeling conventions (documented in the mission description): multivalued
functions on represented spaces are modeled as *relations* between the
underlying sets; Weihrauch reducibility and the compositional product, which
require the full represented-space/realizer machinery, are declared opaque.
-/

set_option autoImplicit false

namespace MarconeValenti2021

universe u

/-! ## The Ramsey space [ℕ^ℕ] and homogeneous solutions -/

/-- The subsequence relation of the paper: `Subseq g f` is the paper's `g ⊑ f`,
i.e. `g` is a subsequence of `f`.

Paper (§3): the space `[ℕ^ℕ]` is "the space of total functions f : ℕ → ℕ that
are strictly increasing (i.e. n < m → f(n) < f(m)) … If f, g ∈ [ℕ^ℕ] we denote
the composition f ∘ g by fg. Moreover, we write f ⊑ g if f is a subsequence of
g, i.e. if there exists h ∈ [ℕ^ℕ] s.t. f = gh. In particular for every
h ∈ [ℕ^ℕ] we have gh ⊑ g." -/
def Subseq (g f : ℕ → ℕ) : Prop := ∃ h : ℕ → ℕ, StrictMono h ∧ g = f ∘ h

/-- `f` *lands in* `P` iff every subsequence of `f` belongs to `P`.

Paper (§3): "If f is homogeneous for P we say that f lands in P if the first
disjunct holds, i.e. if (∀g ∈ [ℕ^ℕ])(fg ∈ P)" (here `fg` denotes the
composition `f ∘ g`, i.e. an arbitrary subsequence of `f`). -/
def LandsIn (P : Set (ℕ → ℕ)) (f : ℕ → ℕ) : Prop := ∀ g, Subseq g f → P g

/-- `f` *avoids* `P` iff no subsequence of `f` belongs to `P`.

Paper (§3): "Vice versa, if (∀g ∈ [ℕ^ℕ])(fg ∉ P) then we say that f avoids
P." -/
def Avoids (P : Set (ℕ → ℕ)) (f : ℕ → ℕ) : Prop := ∀ g, Subseq g f → ¬ P g

/-- Being a *homogeneous solution* for `P`.

Paper (§3): "Let P ⊆ [ℕ^ℕ]. We say that f is a homogeneous solution for P iff
(∀g ∈ [ℕ^ℕ])(fg ∈ P) ∨ (∀g ∈ [ℕ^ℕ])(fg ∉ P)" (juxtaposition `fg` = composition
`f ∘ g`, i.e. `fg` ranges over the subsequences of `f`; this is exactly
`LandsIn P f ∨ Avoids P f`). -/
def HomogeneousFor (P : Set (ℕ → ℕ)) (f : ℕ → ℕ) : Prop := LandsIn P f ∨ Avoids P f

/-- The *Ramsey property*.

Paper (§3): "A set P ⊆ [ℕ^ℕ] is called Ramsey (or we say that it has the
Ramsey property) iff it has a homogeneous solution." -/
def Ramsey (P : Set (ℕ → ℕ)) : Prop := ∃ f, StrictMono f ∧ HomogeneousFor P f

/-- The `φ_f`-pullback of `P`, i.e. the slice `[f]_ℕ ∩ P` pulled back along the
homeomorphism `φ_f : [ℕ^ℕ] → [f]_ℕ, φ_f(p) := n ↦ f(p(n))` of Proposition 3.1.
A point `p` belongs to `Pullback f P` iff `p` is strictly increasing and
`φ_f(p) = f ∘ p ∈ P`.

Paper (Prop. 3.1): "It is easy to see that every f ∈ [ℕ^ℕ] induces a
f-computable homeomorphism φ_f : [ℕ^ℕ] → [f]_ℕ defined as φ_f(p) := n ↦ f(p(n))
… In particular this homeomorphism preserves subsequences, i.e. for every
q ⊑ p we have φ_f(q) ⊑ φ_f(p)." -/
def Pullback (f : ℕ → ℕ) (P : Set (ℕ → ℕ)) : Set (ℕ → ℕ) :=
  {p | StrictMono p ∧ f ∘ p ∈ P}

/-! ## The shift of Definition 3.5 -/

/-- The map `θ_n` of Definition 3.5 (with `pow_n(i) = n^(i+1)`):
`shift n f = θ_n(f) = pow_n ∘ f = i ↦ n^(f(i)+1)`.

Paper (Def. 3.5): "For every n > 1 let pow_n := i ↦ n^(i+1). We can define the
θ_n(f) := pow_n ∘ f = i ↦ n^(f(i)+1)."  For `n > 1` the map `θ_n` is injective
(by `Nat.pow_right_injective`), which is all the formalization of Lemma 3.6
needs. -/
def shift (n : ℕ) (f : ℕ → ℕ) : ℕ → ℕ := fun i => n ^ (f i + 1)

/-! ## Domains of the versions of the open Ramsey theorem (Definition 4.1) -/

/-- Domain of `FindHS_Σ⁰₁`: `P` has a homogeneous solution landing in `P`,
i.e. `HS(P) ∩ P ≠ ∅`.

Paper (Def. 4.1): "dom(FindHS_Σ⁰₁) := {P ∈ Σ⁰₁([ℕ^ℕ]) : HS(P) ∩ P ≠ ∅}". -/
def DomFindHSIn (P : Set (ℕ → ℕ)) : Prop := ∃ f, StrictMono f ∧ LandsIn P f

/-- Domain of `wFindHS_Σ⁰₁`: every homogeneous solution for `P` lands in `P`,
i.e. `HS(P) ⊆ P`.

Paper (Def. 4.1): "dom(wFindHS_Σ⁰₁) := {P ∈ Σ⁰₁([ℕ^ℕ]) : HS(P) ⊆ P}". -/
def DomWFindHSIn (P : Set (ℕ → ℕ)) : Prop :=
  ∀ f, StrictMono f → HomogeneousFor P f → LandsIn P f

/-- Domain of `FindHS_Π⁰₁`: `P` has a homogeneous solution avoiding `P`, i.e.
`HS(P) \ P ≠ ∅`.

Paper (Def. 4.1): "dom(FindHS_Π⁰₁) := {P ∈ Σ⁰₁([ℕ^ℕ]) : HS(P) \ P ≠ ∅}". -/
def DomFindHSAvoid (P : Set (ℕ → ℕ)) : Prop :=
  ∃ f, StrictMono f ∧ HomogeneousFor P f ∧ ¬ P f

/-- Domain of `wFindHS_Π⁰₁`: every homogeneous solution for `P` avoids `P`,
i.e. `HS(P) ∩ P = ∅`.  (Strictly increasing `f` is required in the ∀ because
the slicing proof of Proposition 4.10 applies the open Ramsey theorem to
slices `[f]_ℕ`, whose elements are strictly increasing.)

Paper (Def. 4.1): "dom(wFindHS_Π⁰₁) := {P ∈ Σ⁰₁([ℕ^ℕ]) : HS(P) ∩ P = ∅}". -/
def DomWFindHSAvoid (P : Set (ℕ → ℕ)) : Prop :=
  ∀ f, StrictMono f → HomogeneousFor P f → Avoids P f

/-! ## The eight problems as relations

A (multi-valued) problem is modeled as a relation between input and output
sets: `Prob I O := I → O → Prop`, i.e. `f x y` reads "`y` is a valid output for
input `x`".  The graph of each version of the Ramsey theorems is the relation
below; the *domain* restrictions of Definitions 4.1/4.2 are carried by the
`Dom*` predicates (the platform statement files take them as explicit
hypotheses when needed). -/

/-- A multivalued function (problem) from inputs `I` to outputs `O`, modeled as
a relation. -/
def Prob (I O : Type u) : Type u := I → O → Prop

/-- The full open Ramsey theorem `Σ⁰₁-RT : P ↦ HS(P)`. -/
def openRT (P : Set (ℕ → ℕ)) (f : ℕ → ℕ) : Prop := StrictMono f ∧ HomogeneousFor P f

/-- `FindHS_Σ⁰₁ : P ↦ HS(P) ∩ P` (strong version, lands-in side). -/
def findHSIn (P : Set (ℕ → ℕ)) (f : ℕ → ℕ) : Prop := StrictMono f ∧ LandsIn P f

/-- `wFindHS_Σ⁰₁` (weak version, lands-in side; same graph as `findHSIn`, the
domain restriction `DomWFindHSIn` is part of the problem statement). -/
def wfindHSIn (P : Set (ℕ → ℕ)) (f : ℕ → ℕ) : Prop := StrictMono f ∧ LandsIn P f

/-- `FindHS_Π⁰₁ : P ↦ HS(P) \ P` (strong version, avoids side). -/
def findHSAvoid (P : Set (ℕ → ℕ)) (f : ℕ → ℕ) : Prop :=
  StrictMono f ∧ HomogeneousFor P f ∧ ¬ P f

/-- `wFindHS_Π⁰₁` (weak version, avoids side; domain restriction
`DomWFindHSAvoid`). -/
def wfindHSAvoid (P : Set (ℕ → ℕ)) (f : ℕ → ℕ) : Prop := StrictMono f ∧ HomogeneousFor P f

/-- The full clopen Ramsey theorem `Δ⁰₁-RT : D ↦ HS(D)`. -/
def cloRT (D : Set (ℕ → ℕ)) (f : ℕ → ℕ) : Prop := StrictMono f ∧ HomogeneousFor D f

/-- `FindHS_Δ⁰₁ : D ↦ HS(D) ∩ D` (strong clopen version). -/
def findHSClo (D : Set (ℕ → ℕ)) (f : ℕ → ℕ) : Prop := StrictMono f ∧ LandsIn D f

/-- `wFindHS_Δ⁰₁` (weak clopen version; domain restriction as in Def. 4.2). -/
def wfindHSClo (D : Set (ℕ → ℕ)) (f : ℕ → ℕ) : Prop := StrictMono f ∧ LandsIn D f

/-- The full open Ramsey theorem as a problem (Definition 4.1). -/
def openRTProb : Prob (Set (ℕ → ℕ)) (ℕ → ℕ) := openRT

/-- `FindHS_Σ⁰₁` as a problem (Definition 4.1). -/
def findHSInProb : Prob (Set (ℕ → ℕ)) (ℕ → ℕ) := findHSIn

/-- `wFindHS_Σ⁰₁` as a problem (Definition 4.1). -/
def wfindHSInProb : Prob (Set (ℕ → ℕ)) (ℕ → ℕ) := wfindHSIn

/-- `FindHS_Π⁰₁` as a problem (Definition 4.1). -/
def findHSAvoidProb : Prob (Set (ℕ → ℕ)) (ℕ → ℕ) := findHSAvoid

/-- `wFindHS_Π⁰₁` as a problem (Definition 4.1). -/
def wfindHSAvoidProb : Prob (Set (ℕ → ℕ)) (ℕ → ℕ) := wfindHSAvoid

/-- The full clopen Ramsey theorem as a problem (Definition 4.2). -/
def cloRTProb : Prob (Set (ℕ → ℕ)) (ℕ → ℕ) := cloRT

/-- `FindHS_Δ⁰₁` as a problem (Definition 4.2). -/
def findHSCloProb : Prob (Set (ℕ → ℕ)) (ℕ → ℕ) := findHSClo

/-- `wFindHS_Δ⁰₁` as a problem (Definition 4.2). -/
def wfindHSCloProb : Prob (Set (ℕ → ℕ)) (ℕ → ℕ) := wfindHSClo

/-! ## Opaque Weihrauch-lattice machinery

Weihrauch reducibility `≤_W` is defined via represented spaces, names, and
realizers; that layer is outside the scope of this formalization, so `WeihRed`
and the compositional product `⋆` (with respect to which `TC⋆_{ℕ^ℕ}` in
Corollary 4.27 is defined) are declared opaque.  Likewise the benchmark
problems `UC_ℕ^ℕ`, `C_ℕ^ℕ`, `TC_ℕ^ℕ`, `sTC_ℕ^ℕ` of §2 are opaque constants:
their exact definitions are never unfolded in the formalized statements
(Proposition 3.1, Proposition 3.2, Lemma 3.6, Proposition 4.10, Theorems 4.5,
4.6, Corollary 4.27), which only refer to them through `WeihRed`/`Star`. -/

/-- Weihrauch reducibility `f ≤_W g` (opaque marker; the realizer-based
definition on represented spaces is not part of this formalization). -/
opaque WeihRed {I O I' O' : Type u} (f : Prob I O) (g : Prob I' O') : Prop := True

/-- Weihrauch equivalence `f ≡_W g`. -/
def WEquiv {I O I' O' : Type u} (f : Prob I O) (g : Prob I' O') : Prop :=
  WeihRed f g ∧ WeihRed g f

/-- Strict Weihrauch reduction `f <_W g`. -/
def WStrict {I O I' O' : Type u} (f : Prob I O) (g : Prob I' O') : Prop :=
  WeihRed f g ∧ ¬ WeihRed g f

/-- The compositional product `f ⋆ g` (opaque marker). -/
opaque Star {I O I' O' : Type u} (f : Prob I O) (g : Prob I' O') :
    Prob (I × I') (O × O') := fun _ _ => True

/-- `UC_ℕ^ℕ`: given a sequence of nonempty closed sets, find a point in the
product (opaque marker). -/
opaque ucNN : Prob (Set (ℕ → ℕ)) (ℕ → ℕ) := fun _ _ => True

/-- `C_ℕ^ℕ`: choose a member of a nonempty closed set (opaque marker). -/
opaque cNN : Prob (Set (ℕ → ℕ)) (ℕ → ℕ) := fun _ _ => True

/-- `TC_ℕ^ℕ`: total continuation — decide whether a tree is well-founded and,
if not, return a path (opaque marker). -/
opaque tcNN : Prob (Set (ℕ → ℕ)) (ℕ → ℕ) := fun _ _ => True

/-- `sTC_ℕ^ℕ`: strong total continuation `TC_ℕ^ℕ` (Definition 4.17; opaque
marker). -/
opaque sTCNN : Prob (Set (ℕ → ℕ)) (Bool × (ℕ → ℕ)) := fun _ _ => True

end MarconeValenti2021


