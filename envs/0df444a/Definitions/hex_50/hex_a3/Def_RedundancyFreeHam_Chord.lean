-- Prove2me | Definitions.hex_50.hex_a3.Def_RedundancyFreeHam_Chord
-- name    : RedundancyFreeHam_Chord
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:24:27.364485+00:00
-- url     : https://prove2.me/theorems/50a3e36d-33dc-5e8d-8ff8-9032c5061cb0
-- title:
--   The positive chord model $F_G(b,K)$, the block function $F_b$, phases $\mu^\sigma_b$ and $\phi$
-- statement:
--   A chord joins two independent uniform points of a circle of circumference one; two chords cross if exactly one endpoint of one lies strictly between the endpoints of the other. A **species** is a vertex with a family ($X$ or $Z$), of intensity $b^2/2$, or an oriented edge $e=(u,v)$ with an interaction type, $(X,Z)$ or $(Z,X)$, of intensity $K$; an edge chord carries the first family at $u$ and the second at $v$ and uses the same two coordinates at both blocks. A species of intensity $a$ assigns to $k$ chords the weight
--
--   $$\frac{a^k}{k!}\prod_{j=1}^k ds_j\,dt_j\qquad(42),$$
--
--   and $\nu$ is the product over all species. For a diagram $D$, $I_v(D)=1$ if no two crossing chords present at $v$ carry opposite family labels at $v$, and
--
--   $$F_G(b,K)=\int\prod_{v}I_v(D)\,d\nu(D)\qquad(43).$$
--
--   The isolated block (one vertex, no edges) gives $F_b$. Its **phase** is the family of a largest connected component of the chord-intersection graph; ties are broken by the cyclic endpoint order rooted at a uniformly chosen endpoint, and the empty diagram receives a fair auxiliary phase. $\mu^\sigma_b$ is the conditional law of the block diagram given phase $\sigma$, and $\phi$ is the probability that a fresh uniform chord crosses none of the chords of family $\sigma$.
--
--   **Formalization Note** $\nu$ is written as the sum over the number of chords of each species of the Poisson weight times the Lebesgue measure of the compatible endpoint configurations in the unit cube; masses are in $[0,\infty]$ and are finite. The tie rule selects the component of the first endpoint, in increasing coordinate order modulo one starting at the root, that belongs to a largest component; it depends only on the rooted pairing, as Appendix B requires.
-- source:
--   Hastings, Schmidhuber, On The Complexity of Redundancy-Free Quantum Hamiltonians, arXiv:2610.03697v1, Section IV F 3, Eqs. (42)-(43), pp. 14-15; Appendix B, Eq. (B1) and the tie rule, pp. 33-34

import Mathlib
import Definitions.hex_27.hex_db.Def_RedundancyFreeHam_Glass

open MeasureTheory
open scoped ENNReal

namespace RedundancyFreeHam

/-!
# The positive chord model `F_G(b, K)`, the isolated block `F_b`, phases and `ϕ`

arXiv:2610.03697v1, Section IV F 3, Eqs. (42)–(43), pp. 14–15; Appendix B, (B1), p. 33 and the
tie rule, p. 34.

* A chord joins two points `s, t` of the circle of circumference one, coordinatized by `[0, 1]`.
  Two chords cross iff exactly one endpoint of the second lies strictly between the endpoints of
  the first (`Crosses`).
* **Species**: an onsite species `(v, f)` (vertex `v`, family `f ∈ {X = 0, Z = 1}`) of intensity
  `b²/2`, and an edge species `(e, τ)` (oriented edge `e = (u, v)`, type `τ = 0` for `(X, Z)`,
  `τ = 1` for `(Z, X)`) of intensity `K`. An edge chord carries family `τ` at `u` and `1 − τ` at `v`
  and uses the same two circle coordinates at both endpoint blocks.
* A species of intensity `a` with `k` chords has weight `a^k/k! ∏ ds_j dt_j` (Eq. (42)); `ν` is the
  product over species. `I_v(D) = 1` iff no two crossing chords present at `v` have opposite family
  labels at `v`, and `F_G(b, K) = ∫ ∏_v I_v dν` (Eq. (43)). It is computed as the sum over the
  numbers of chords of each species of the weight times the Lebesgue measure of the compatible
  endpoint configurations in the unit cube.
* The isolated block (one vertex, no edges) gives `F_b`. Its **phase** is the family of a largest
  connected component of the chord-intersection graph; ties are broken by the cyclic endpoint order
  rooted at a uniformly chosen endpoint (the first endpoint, going around the circle from the root,
  that belongs to a largest component selects it), and the empty diagram gets a fair auxiliary
  phase (`phaseWeight`, the probability of phase `σ` given the diagram). `μ^σ_b` is the conditional
  law of the onsite diagram given phase `σ`, and `ϕ` is the probability that a fresh uniform chord
  crosses no chord of family `σ`.

**Formalization Note** Masses are in `ℝ≥0∞`; they are finite (bounded by the total mass
`exp(Σ intensities)`). Coincident endpoints form a null set; the conventions there are immaterial.
-/

/-- `z` lies strictly between the endpoints of the chord `p`. -/
def ChordBtw (p : ℝ × ℝ) (z : ℝ) : Prop := min p.1 p.2 < z ∧ z < max p.1 p.2

/-- Two chords cross: exactly one endpoint of `q` lies strictly between the endpoints of `p`. -/
def Crosses (p q : ℝ × ℝ) : Prop := Xor (ChordBtw p q.1) (ChordBtw p q.2)

/-- Endpoint space of one chord. -/
def unitSquare : Set (ℝ × ℝ) := Set.Icc 0 1 ×ˢ Set.Icc 0 1

/-- Species of the chord model of `G`: onsite `(v, family)` and edge `(e, type)`. -/
abbrev ChordSpecies {N : ℕ} (G : SimpleGraph (Fin N)) (ori : Fin N → Fin N → Bool) :=
  (Fin N × Fin 2) ⊕ (GEdge G ori × Fin 2)

/-- Intensities: `b²/2` onsite, `K` on edges. -/
noncomputable def speciesIntensity {N : ℕ} {G : SimpleGraph (Fin N)}
    {ori : Fin N → Fin N → Bool} (b K : ℝ) : ChordSpecies G ori → ℝ
  | Sum.inl _ => b ^ 2 / 2
  | Sum.inr _ => K

/-- The family label at vertex `w` of a chord of the given species (`none` if the chord is not
present at `w`). Type `(X, Z)` (`τ = 0`) on `e = (u, v)` is `X` at `u` and `Z` at `v`. -/
def speciesLabel {N : ℕ} {G : SimpleGraph (Fin N)} {ori : Fin N → Fin N → Bool} (w : Fin N) :
    ChordSpecies G ori → Option (Fin 2)
  | Sum.inl (v, f) => if v = w then some f else none
  | Sum.inr (e, τ) => if e.1.1 = w then some τ else if e.1.2 = w then some (1 - τ) else none

/-- Unnormalized Poisson weight `∏_sp a_sp^{k_sp}/k_sp!` of the chord numbers `k`. -/
noncomputable def poissonWeight {S : Type*} [Fintype S] (a : S → ℝ) (k : S → ℕ) : ℝ≥0∞ :=
  ∏ sp, ENNReal.ofReal (a sp ^ k sp / (k sp).factorial)

/-- `I_w(D) = 1`: no two crossing chords present at `w` carry opposite family labels at `w`. -/
def CompatibleAt {N : ℕ} {G : SimpleGraph (Fin N)} {ori : Fin N → Fin N → Bool}
    {k : ChordSpecies G ori → ℕ} (w : Fin N) (c : (Σ sp, Fin (k sp)) → ℝ × ℝ) : Prop :=
  ∀ x y : Σ sp, Fin (k sp), ∀ f g : Fin 2, speciesLabel w x.1 = some f →
    speciesLabel w y.1 = some g → f ≠ g → ¬ Crosses (c x) (c y)

/-- The positive chord model `F_G(b, K) = ∫ ∏_v I_v dν` (Eq. (43)). -/
noncomputable def chordF {N : ℕ} (G : SimpleGraph (Fin N)) (ori : Fin N → Fin N → Bool)
    (b K : ℝ) : ℝ≥0∞ :=
  ∑' k : ChordSpecies G ori → ℕ, poissonWeight (speciesIntensity b K) k *
    volume {c : (Σ sp, Fin (k sp)) → ℝ × ℝ | (∀ x, c x ∈ unitSquare) ∧ ∀ w, CompatibleAt w c}

/-- Compatibility of an isolated block (two onsite species `X = 0`, `Z = 1`): crossing chords
have the same family. -/
def BlockCompatible {k : Fin 2 → ℕ} (c : (Σ f, Fin (k f)) → ℝ × ℝ) : Prop :=
  ∀ x y : Σ f, Fin (k f), x.1 ≠ y.1 → ¬ Crosses (c x) (c y)

/-- Compatible endpoint configurations of an isolated block with chord numbers `k`. -/
def blockConfigs (k : Fin 2 → ℕ) : Set ((Σ f, Fin (k f)) → ℝ × ℝ) :=
  {c | (∀ x, c x ∈ unitSquare) ∧ BlockCompatible c}

/-- The isolated-block partition function `F_b` (each onsite species of intensity `b²/2`). -/
noncomputable def blockF (b : ℝ) : ℝ≥0∞ :=
  ∑' k : Fin 2 → ℕ, poissonWeight (fun _ => b ^ 2 / 2) k * volume (blockConfigs k)

/-- The chord-intersection graph of a block diagram. -/
def crossGraph {k : Fin 2 → ℕ} (c : (Σ f, Fin (k f)) → ℝ × ℝ) : SimpleGraph (Σ f, Fin (k f)) :=
  SimpleGraph.fromRel (fun x y => Crosses (c x) (c y))

open Classical in
/-- Number of chords in the connected component of chord `x`. -/
noncomputable def compSize {k : Fin 2 → ℕ} (c : (Σ f, Fin (k f)) → ℝ × ℝ)
    (x : Σ f, Fin (k f)) : ℕ :=
  (Finset.univ.filter (fun y => (crossGraph c).Reachable x y)).card

/-- Size of a largest component. -/
noncomputable def maxCompSize {k : Fin 2 → ℕ} (c : (Σ f, Fin (k f)) → ℝ × ℝ) : ℕ :=
  Finset.univ.sup (compSize c)

/-- Circle coordinate of an endpoint (`false`: first endpoint, `true`: second endpoint). -/
def endpointPos {k : Fin 2 → ℕ} (c : (Σ f, Fin (k f)) → ℝ × ℝ)
    (e : (Σ f, Fin (k f)) × Bool) : ℝ :=
  if e.2 then (c e.1).2 else (c e.1).1

/-- From the root endpoint `r`, the first endpoint in cyclic order belonging to a largest
component belongs to a chord of family `σ` (the tie rule). -/
def SelectsPhase {k : Fin 2 → ℕ} (c : (Σ f, Fin (k f)) → ℝ × ℝ) (σ : Fin 2)
    (r : (Σ f, Fin (k f)) × Bool) : Prop :=
  ∃ e : (Σ f, Fin (k f)) × Bool, compSize c e.1 = maxCompSize c ∧ e.1.1 = σ ∧
    ∀ e' : (Σ f, Fin (k f)) × Bool, compSize c e'.1 = maxCompSize c →
      Int.fract (endpointPos c e - endpointPos c r) ≤ Int.fract (endpointPos c e' - endpointPos c r)

open Classical in
/-- Probability that the diagram has phase `σ`: the fraction of root endpoints whose tie rule
selects a component of family `σ`; `1/2` for the empty diagram (fair auxiliary phase). -/
noncomputable def phaseWeight {k : Fin 2 → ℕ} (c : (Σ f, Fin (k f)) → ℝ × ℝ) (σ : Fin 2) : ℝ :=
  if Fintype.card (Σ f, Fin (k f)) = 0 then 1 / 2 else
    ((Finset.univ.filter (fun r => SelectsPhase c σ r)).card : ℝ) /
      (2 * Fintype.card (Σ f, Fin (k f)))

/-- `ϕ`: probability that a fresh uniform chord crosses none of the chords of family `σ`. -/
noncomputable def avoidProb {k : Fin 2 → ℕ} (c : (Σ f, Fin (k f)) → ℝ × ℝ) (σ : Fin 2) : ℝ :=
  (volume {p ∈ unitSquare | ∀ x : Σ f, Fin (k f), x.1 = σ → ¬ Crosses p (c x)}).toReal

/-- Mass of phase `σ` in the isolated block. -/
noncomputable def phaseMass (b : ℝ) (σ : Fin 2) : ℝ≥0∞ :=
  ∑' k : Fin 2 → ℕ, poissonWeight (fun _ => b ^ 2 / 2) k *
    ∫⁻ c in blockConfigs k, ENNReal.ofReal (phaseWeight c σ)

/-- `∫ ϕ` over the diagrams of phase `σ`. -/
noncomputable def phaseAvoidInt (b : ℝ) (σ : Fin 2) : ℝ≥0∞ :=
  ∑' k : Fin 2 → ℕ, poissonWeight (fun _ => b ^ 2 / 2) k *
    ∫⁻ c in blockConfigs k, ENNReal.ofReal (phaseWeight c σ * avoidProb c σ)

/-- `E_{μ^σ_b} ϕ`: the mean of `ϕ` under the conditional law of phase `σ`. -/
noncomputable def phaseMeanAvoid (b : ℝ) (σ : Fin 2) : ℝ≥0∞ :=
  phaseAvoidInt b σ / phaseMass b σ

end RedundancyFreeHam


