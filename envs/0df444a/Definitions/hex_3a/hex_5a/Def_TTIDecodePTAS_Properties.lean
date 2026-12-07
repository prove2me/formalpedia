-- Prove2me | Definitions.hex_3a.hex_5a.Def_TTIDecodePTAS_Properties
-- name    : TTIDecodePTAS_Properties
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:20:41.749856+00:00
-- url     : https://prove2.me/theorems/3a5a062c-a254-5f7e-b91d-388f1ca5c66d
-- title:
--   The Patching and Rerouting Properties of a syndrome (Properties 7 and 8)
-- statement:
--   Fix $L=s_0 2^{i_0}$, the line offsets $(c,d)$ and a buffer width $w$. For a syndrome $\sigma$, every shift $(a,b)$, every error $e_0$ with syndrome $\sigma$ and every line segment $T$, let $e$ be the restriction of $e_0$ to the interior of $T$.
--
--   **Property 7** (patching, constants $g,\beta$): there is $e'$ supported on the buffer $B_T$, equivalent to $e$ (same syndrome), with
--
--   1. $|e'|\le g s$, where $s$ is the length of $T$;
--   2. $|\operatorname{supp}e'\cap T|\le\beta$;
--   3. $\operatorname{supp}e'\cap T'\subseteq T$ for every other segment $T'$ of level at most the level of $T$.
--
--   **Property 8** (rerouting, constants $g',\beta'$, portals $m=(3m'-2)q$): for $T$ of level $i$ there is $e'$ supported on $B_T$, equivalent to $e$, with
--
--   1. $\operatorname{supp}e'\cap T\subseteq P_T$;
--   2. $|\operatorname{supp}e'\cap T|\le\beta'|e|$;
--   3. $|e'|\le\bigl(1+\tfrac{g'L}{2^i m}\bigr)|e|$.
--
--   The Structure Theorem 5 turns these two properties into an $r$-light $(1+\varepsilon)$-approximation.
--
--   **Formalization Note** Two clauses are corrected against the page (p. 12). Clause 3 of Property 7 is printed as $\operatorname{supp}e'\cap T'=\emptyset$; that forbids any support on $T$ when $T$ lies inside a longer collinear segment $T'$, contradicting clause 2, and fails for the toric code (an $X$ on a horizontal edge of $T$ must be crossed back over $T$ inside $B_T$); the proof derives clause 3 from Lemma 6, which concerns $B_T\setminus T$. Clause 3 of Property 8 is printed as $|e'|\le\frac{g'L}{2^i m}|e|$; on a segment shorter than $m/g'$ every vertex is a portal, a single-qubit $e$ forces $|e'|\ge1>\frac{g'L}{2^im}$, and the proof of Theorem 5 (Eq. (11)) uses the clause only as the weight increase. Both corrections are recorded in DISPROOF.md.
-- source:
--   Gu, Wang, Kubica, A polynomial-time approximation scheme for minimum-weight decoding of topological codes, arXiv:2606.18145, Property 7 and Property 8, p. 12 (PDF 12); buffer pp. 10–11

import Mathlib
import Definitions.hex_7c.hex_c0.Def_TTIDecodePTAS_Dissection

/-!
# The Patching and Rerouting Properties of a syndrome (Properties 7 and 8)

Gu, Wang, Kubica, arXiv:2606.18145, Property 7 and Property 8 (p. 12), buffers (pp. 10–11).

**Formalization Note.**
* Both properties are predicates of a syndrome `σ` for the fixed line offsets `(c, d)` (Sec. VI:
  "the results of this section hold for any shift `(c, d)`"); they quantify over every shift
  `(a, b)`, every error `e₀` with syndrome `σ`, and every line segment `T`; `e` is the restriction
  of `e₀` to the interior of `T`. The constants are explicit arguments, so that their uniformity
  in `L`, `σ` and the shift can be stated.
* `w` is the buffer width (`2` in general, `1` allowed for the toric code).
* Property 7, clause 3, is stated as `(supp e′ ∖ T) ∩ T′ = ∅`, i.e. `supp e′ ∩ T′ ⊆ T`. As printed
  (`supp e′ ∩ T′ = ∅`) it would forbid any support on `T` whenever `T` lies inside a longer
  collinear segment `T′`, contradicting clause 2 (which allows `β` qubits on `T`) and failing for
  the toric code; the proof derives clause 3 from Lemma 6, which is about `B_{T} ∖ T`.
* Property 8, clause 3, is stated as the weight *increase* bound
  `|e′| ≤ (1 + g′L/(2^i m))|e|`. As printed (`|e′| ≤ g′L/(2^i m)·|e|`) it fails on every segment
  shorter than `m/g′` (there all vertices are portals and `e′ = e` is forced up to equivalence),
  while the proof of Theorem 5 (Eq. (11)) uses it only as the cost `|e′| − |e|` of rerouting.
-/

namespace TTIDecodePTAS

open Finset

variable (C : TTICode) {L : ℕ} [NeZero L]

/-- **Property 7** (patching for the syndrome `σ`) with constants `g, β`, buffer width `w`, for
the line offsets `(c, d)`: for every shift `(a, b)`, every error `e₀` with syndrome `σ` and every
line segment `T` of length `s`, the restriction `e` of `e₀` to the interior of `T` is equivalent to
an error `e′` supported on the buffer `B_T` with
1. `|e′| ≤ g s`,
2. `|supp e′ ∩ T| ≤ β`,
3. `supp e′ ∩ T′ ⊆ T` for every other segment `T′` of level `≤` the level of `T`. -/
def Patching (s0 i0 c d w : ℕ) (σ : Gen C L → ZMod 2) (g β : ℝ) : Prop :=
  ∀ a b : ℕ, a < 2 ^ i0 → b < 2 ^ i0 → ∀ e₀ : Err L C.q, syndrome C e₀ = σ →
    ∀ T : Seg, T.Valid i0 →
      ∃ e' : Err L C.q,
        SupportedOn e' (buffer w s0 i0 ⟨a, b, c, d⟩ T) ∧
        syndrome C e' = syndrome C (restrictTo (segInterior s0 i0 ⟨a, b, c, d⟩ T) e₀) ∧
        (weight e' : ℝ) ≤ g * (sideLen s0 i0 T.lev : ℝ) ∧
        (weight (restrictTo (segVerts s0 i0 ⟨a, b, c, d⟩ T) e') : ℝ) ≤ β ∧
        ∀ T' : Seg, T'.Valid i0 → T' ≠ T → T'.lev ≤ T.lev →
          ∀ i : Qubit L C.q, e' i ≠ 0 → i.1 ∈ segVerts s0 i0 ⟨a, b, c, d⟩ T' →
            i.1 ∈ segVerts s0 i0 ⟨a, b, c, d⟩ T

/-- **Property 8** (rerouting for the syndrome `σ`) with constants `g′, β′`, buffer width `w`,
portal parameter `m'` (`m = (3m' − 2)q`), for the line offsets `(c, d)`: for every shift `(a, b)`,
every error `e₀` with syndrome `σ` and every level-`i` segment `T`, the restriction `e` of `e₀` to
the interior of `T` is equivalent to an error `e′` supported on `B_T` with
1. `supp e′ ∩ T ⊆ P_T`,
2. `|supp e′ ∩ T| ≤ β′|e|`,
3. `|e′| ≤ (1 + g′L/(2^i m))|e|` (weight increase at most `g′L/(2^i m)·|e|`). -/
def Rerouting (s0 i0 c d w m' : ℕ) (σ : Gen C L → ZMod 2) (g' β' : ℝ) : Prop :=
  ∀ a b : ℕ, a < 2 ^ i0 → b < 2 ^ i0 → ∀ e₀ : Err L C.q, syndrome C e₀ = σ →
    ∀ T : Seg, T.Valid i0 →
      ∃ e' : Err L C.q,
        SupportedOn e' (buffer w s0 i0 ⟨a, b, c, d⟩ T) ∧
        syndrome C e' = syndrome C (restrictTo (segInterior s0 i0 ⟨a, b, c, d⟩ T) e₀) ∧
        (∀ i : Qubit L C.q, e' i ≠ 0 → i.1 ∈ segVerts s0 i0 ⟨a, b, c, d⟩ T →
          i.1 ∈ portalVerts s0 i0 ⟨a, b, c, d⟩ m' T) ∧
        (weight (restrictTo (segVerts s0 i0 ⟨a, b, c, d⟩ T) e') : ℝ) ≤
          β' * weight (restrictTo (segInterior s0 i0 ⟨a, b, c, d⟩ T) e₀) ∧
        (weight e' : ℝ) ≤
          (1 + g' * (sideLen s0 i0 T.lev : ℝ) / (portalBound C.q m' : ℝ)) *
            weight (restrictTo (segInterior s0 i0 ⟨a, b, c, d⟩ T) e₀)

end TTIDecodePTAS


