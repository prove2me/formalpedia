-- Prove2me | Definitions.hex_f0.hex_c5.Def_TTIDecodePTAS_DynamicProgram
-- name    : TTIDecodePTAS_DynamicProgram
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:20:38.300684+00:00
-- url     : https://prove2.me/theorems/f0c5d936-5265-5189-94a7-27ce39fd7776
-- title:
--   Algorithm 1 (the dynamic program for minimum-weight $r$-light errors) and its operation count
-- statement:
--   Fix a code, $L=s_0 2^{i_0}$, a shift, the portal parameter $m'$, the lightness $r$ and a syndrome $\sigma$. For a square $S$, an error $f$ is **$r$-light on $P_S$** if it is supported on the portals of $S$ and has weight at most $r$ on the interior of each side of $S$. **Definition 3**: the decoding subproblem $(S,f)$ asks for a minimum-weight $r$-light error inside $S$ whose syndrome on the plaquettes inside $S$ is $\sigma_S+\mu_{f,S}$.
--
--   **Algorithm 1** fills a table $e_{S,f}$:
--
--   1. (base cases) for every level-$i_0$ square $S$ and every $r$-light $f$ on $P_S$, exhaustive search over the errors supported on the interior of $S$;
--   2. (recursive steps, $i=i_0-1,\dots,0$) for every level-$i$ square $S$ and $r$-light $f$ on $P_S$, and every **$r$-light lift** $f^+$ of $f$ to the portals of the four subsquares ($f^+|_{\partial S}=f$), look up $e_{S_i,f^+_i}$ and form the candidate
--   $$e^{f^+}_{S,f}=f^+|_{\bigcup_i P_{S_i}\setminus\partial S}+\sum_{i=1}^4 e_{S_i,f^+_i}\qquad(1)$$
--   keeping one of minimum weight;
--   3. output $e_{S,I}$ for the level-$0$ square.
--
--   The **operation count** is defined by the same loops: one unit per enumerated $f$; in a base case one unit plus the number of qubits of the square per error enumerated by the exhaustive search; in a recursive step one unit per lift, four table lookups, and the number of qubits of the square for the addition (1) and the comparison.
--
--   **Formalization Note** Ties ("only one is stored", p. 8) are broken by an arbitrary selector returning a minimum-weight element (`IsMinSelector`); Theorem 4 holds for every such selector.
-- source:
--   Gu, Wang, Kubica, A polynomial-time approximation scheme for minimum-weight decoding of topological codes, arXiv:2606.18145, Definition 3 and Algorithm 1, pp. 7–8 (PDF 7–8), Eq. (1) p. 8, loop counts Eqs. (2)–(4) p. 9

import Mathlib
import Definitions.hex_7c.hex_c0.Def_TTIDecodePTAS_Dissection

/-!
# Algorithm 1 (the dynamic program) and its operation count

Gu, Wang, Kubica, arXiv:2606.18145, Definition 3 and Algorithm 1 (pp. 7–8), Eq. (1), and the
loops counted in the proof of Theorem 4 (p. 9, Eqs. (2)–(4)).

**Formalization Note.**
* Data: a code `C`, `L = s₀ · 2^{i₀}`, a shift `D`, the portal parameter `m'`, the lightness `r`
  and the syndrome `σ`.
* For a square `S`, an error `f` is *`r`-light on `P_S`* if it is supported on the portals `P_S`
  and has weight `≤ r` on the interior of each side of `S` (the corner portals are unrestricted).
  An *`r`-light lift* of `f` is an error `f⁺` supported on the portals of the four subsquares with
  `f⁺|_{∂S} = f` whose restriction to the portals of each subsquare is `r`-light there.
* The table entry `e_{S,f}` solves the decoding subproblem of `S` with input `σ_S + µ_{f,S}`
  (Definition 3). Base case (lines 1–5): exhaustive search over all errors supported on the
  interior of a level-`i₀` square whose syndrome on the plaquettes inside `S` equals
  `σ + syndrome(f)` there. Recursive step (lines 7–17): for each lift `f⁺` whose four subproblems
  `(Sᵢ, f⁺|_{P_{Sᵢ}})` have solutions, the candidate of Eq. (1)
  `f⁺|_{∪P_{Sᵢ} ∖ ∂S} + Σᵢ e_{Sᵢ, f⁺ᵢ}`. Output (line 18): `e_{S,I}` for the level-`0` square.
* "With minimum weight" (lines 5, 17) keeps one minimum-weight candidate, ties broken arbitrarily
  ("only one is stored", p. 8): the algorithm is parametrized by a selector `sel` that returns
  `none` on an empty set and otherwise some minimum-weight element (`IsMinSelector`).
* Operation count, defined by the same loops (not by the bound): for each level-`i₀` square and
  each `r`-light `f` on its portals, `1` plus, for each of the errors supported on the square's
  interior enumerated by the exhaustive search, `1` plus the number of qubits of the square
  (syndrome check and weight comparison); for each square of level `i < i₀` and each such `f`,
  `1` plus, for each `r`-light lift `f⁺`, `1` (the lift) `+ 4` (table lookups) `+` the number of
  qubits of the square (the Pauli addition of Eq. (1) and the weight comparison).
-/

namespace TTIDecodePTAS

open Finset

variable (C : TTICode) {L : ℕ} [NeZero L] (s0 i0 : ℕ) (D : Shift) (m' r : ℕ)

/-- `f` is `r`-light on the portals of `S`: supported on `P_S`, weight `≤ r` on the interior of
every side of `S`. -/
def LightOn (S : Sq) (f : Err L C.q) : Prop :=
  SupportedOn f (sqPortals s0 i0 D m' S) ∧
    ∀ T ∈ S.sides, weight (restrictTo (segInterior s0 i0 D T) f) ≤ r

/-- The portals `∪ᵢ P_{Sᵢ}` of the four subsquares. -/
def subPortals (S : Sq) : Finset (Site L) :=
  (univ : Finset (Fin 2 × Fin 2)).biUnion (fun δ => sqPortals s0 i0 D m' (S.sub δ.1 δ.2))

/-- `f⁺` is an `r`-light lift of `f` from `S` to its four subsquares. -/
def IsLift (S : Sq) (f fp : Err L C.q) : Prop :=
  SupportedOn fp (subPortals s0 i0 D m' S) ∧ restrictTo (sqBoundary s0 i0 D S) fp = f ∧
    ∀ δx δy : Fin 2, LightOn C s0 i0 D m' r (S.sub δx δy)
      (restrictTo (sqPortals s0 i0 D m' (S.sub δx δy)) fp)

open Classical in
/-- The `r`-light errors on `P_S` enumerated in lines 3 and 9. -/
noncomputable def lightSet (S : Sq) : Finset (Err L C.q) :=
  univ.filter (LightOn C s0 i0 D m' r S)

open Classical in
/-- The `r`-light lifts of `f` enumerated in line 11. -/
noncomputable def liftSet (S : Sq) (f : Err L C.q) : Finset (Err L C.q) :=
  univ.filter (IsLift C s0 i0 D m' r S f)

/-- A base-case candidate (line 5): supported on the interior of `S`, with syndrome
`σ_S + µ_{f,S}` on the plaquettes inside `S`. -/
def BaseCand (σ : Gen C L → ZMod 2) (S : Sq) (f e : Err L C.q) : Prop :=
  SupportedOn e (sqInterior s0 i0 D S) ∧
    ∀ g : Gen C L, g.2 ∈ sqPlaquettes s0 i0 D S → syndrome C e g = σ g + syndrome C f g

/-- The candidate `e^{f⁺}_{S,f}` of Eq. (1) for the lift `f⁺`, given the table `tab` of the next
level (lines 12–16); `none` if one of the four subproblems has no solution. -/
def candOf (tab : Sq → Err L C.q → Option (Err L C.q)) (S : Sq) (fp : Err L C.q) :
    Option (Err L C.q) :=
  match tab (S.sub 0 0) (restrictTo (sqPortals s0 i0 D m' (S.sub 0 0)) fp),
      tab (S.sub 0 1) (restrictTo (sqPortals s0 i0 D m' (S.sub 0 1)) fp),
      tab (S.sub 1 0) (restrictTo (sqPortals s0 i0 D m' (S.sub 1 0)) fp),
      tab (S.sub 1 1) (restrictTo (sqPortals s0 i0 D m' (S.sub 1 1)) fp) with
  | some e₁, some e₂, some e₃, some e₄ =>
      some (restrictTo (subPortals s0 i0 D m' S \ sqBoundary s0 i0 D S) fp + e₁ + e₂ + e₃ + e₄)
  | _, _, _, _ => none

/-- A recursive-step candidate (lines 11–16): `e^{f⁺}_{S,f}` for some `r`-light lift `f⁺`. -/
def RecCand (tab : Sq → Err L C.q → Option (Err L C.q)) (S : Sq) (f e : Err L C.q) : Prop :=
  ∃ fp, IsLift C s0 i0 D m' r S f fp ∧ candOf C s0 i0 D m' tab S fp = some e

/-- A selector keeping one minimum-weight element of a finite set of errors, `none` on the empty
set (lines 5 and 17). -/
def IsMinSelector (sel : Finset (Err L C.q) → Option (Err L C.q)) : Prop :=
  ∀ s : Finset (Err L C.q), (sel s = none ↔ s = ∅) ∧
    ∀ e, sel s = some e → e ∈ s ∧ ∀ e' ∈ s, weight e ≤ weight e'

open Classical in
/-- The lookup table: `solve sel n S f = e_{S,f}` for a square `S` at depth `n` above the base
level (`S.lev = i₀ - n`). Depth `0` is the base case, depth `n + 1` the recursive step using the
table of depth `n`. -/
noncomputable def solve (σ : Gen C L → ZMod 2) (sel : Finset (Err L C.q) → Option (Err L C.q)) :
    ℕ → Sq → Err L C.q → Option (Err L C.q)
  | 0, S, f => sel (univ.filter (BaseCand C s0 i0 D σ S f))
  | n + 1, S, f => sel (univ.filter (RecCand C s0 i0 D m' r (solve σ sel n) S f))

/-- **Algorithm 1**, line 18: the output `e_{S,I}` for the level-`0` square `S = (0, 0, 0)`
(`none`: no solution). -/
noncomputable def algorithm1 (σ : Gen C L → ZMod 2) (sel : Finset (Err L C.q) → Option (Err L C.q)) :
    Option (Err L C.q) :=
  solve C s0 i0 D m' r σ sel i0 ⟨0, 0, 0⟩ 0

/-- Number of qubits on the closed square of level `i`: `q (L/2^i + 1)²`. -/
def sqQubits (i : ℕ) : ℕ := C.q * (sideLen s0 i0 i + 1) ^ 2

variable (L) in
open Classical in
/-- Operations of the base cases (lines 1–5). -/
noncomputable def baseCost : ℕ :=
  ∑ kx ∈ range (2 ^ i0), ∑ ky ∈ range (2 ^ i0),
    ∑ _f ∈ lightSet C (L := L) s0 i0 D m' r ⟨i0, kx, ky⟩,
      (1 + (univ.filter (fun e : Err L C.q => SupportedOn e (sqInterior s0 i0 D ⟨i0, kx, ky⟩))).card *
        (1 + sqQubits C s0 i0 i0))

variable (L) in
/-- Operations of the recursive step at level `i` (lines 8–17). -/
noncomputable def levelCost (i : ℕ) : ℕ :=
  ∑ kx ∈ range (2 ^ i), ∑ ky ∈ range (2 ^ i),
    ∑ f ∈ lightSet C (L := L) s0 i0 D m' r ⟨i, kx, ky⟩,
      (1 + (liftSet C s0 i0 D m' r ⟨i, kx, ky⟩ f).card * (5 + sqQubits C s0 i0 i))

/-- The operation count of Algorithm 1: base cases plus the recursive steps at levels
`i = i₀ − 1, …, 0`. -/
noncomputable def opCount (L : ℕ) [NeZero L] : ℕ :=
  baseCost C L s0 i0 D m' r + ∑ i ∈ range i0, levelCost C L s0 i0 D m' r i

end TTIDecodePTAS


