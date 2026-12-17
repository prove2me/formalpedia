-- Prove2me | Definitions.hex_a2.hex_fb.Def_MultidimBFM_SecondOpt
-- name    : MultidimBFM_SecondOpt
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T21:22:57.311493+00:00
-- url     : https://prove2.me/theorems/a2fbfcc7-587e-5f0e-91ec-a65a4ec9d7fa
-- title:
--   Mechanism 2ndOpt, opt_i and opt^(2)
-- statement:
--   1. $\mathrm{opt}_i=\max\{v(S):S\subseteq G_i,\ c(S)\le B\}$ (p. 24, PDF 25); $\mathrm{opt}^{(2)}$ is the second-largest $\mathrm{opt}_i$, i.e. $\max_{i\ne j}\min(\mathrm{opt}_i,\mathrm{opt}_j)$ ($0$ for $k=1$).
--   2. $S_i=\{S\subseteq G_i: v(S)\ge\mathrm{opt}_j\ \forall j<i,\ v(S)>\mathrm{opt}_j\ \forall j>i\}$.
--   3. A **selection rule** returns $(\hat\imath,\hat S)$ with $\hat S\in S_{\hat\imath}$ of minimum cost $c(\hat S)$ over $\bigcup_iS_i$, and $\hat S=\emptyset$ whenever $\emptyset\in\bigcup_iS_i$.
--   4. **Mechanism 2ndOpt**: output $\hat S$; pay $B$ to $\hat\imath$ when $\hat S\ne\emptyset$, nothing otherwise.
--
--   **Formalization Note** The printed mechanism pays $B$ to $\hat\imath$ even when $\hat S=\emptyset$ (possible only when $\emptyset\in S_k$, e.g. $v\equiv0$), violating no positive transfers; the rule above is the repair, identical to the printed one whenever $\emptyset\notin\bigcup_iS_i$ (DISPROOF.md). $\bigcup_iS_i\ne\emptyset$ by Lemma 5.1, so selection rules exist.
-- source:
--   Neogi, Pashkovich and Swamy, Multidimensional Budget-Feasible Mechanism Design, arXiv:2508.09367v3, §5.1, Mechanism 2ndOpt, p. 24, PDF 25

import Mathlib
import Definitions.hex_cb.hex_6a.Def_MultidimBFM_Mechanism

namespace MultidimBFM

/-!
# Mechanism 2ndOpt, `opt_i` and `opt^(2)`

Neogi, Pashkovich and Swamy, *Multidimensional Budget-Feasible Mechanism Design*,
arXiv:2508.09367v3, §5.1, Mechanism 2ndOpt (p. 24, PDF 25); `opt^(2)` (p. 24, PDF 25;
p. 25, PDF 26).

**Formalization Note.**
* `optI … c i = max {v(S) : S ⊆ G_i, c(S) ≤ B}`; the family contains `∅` when `B ≥ 0`. For
  `S ⊆ G_i`, `c(S) = c_i(S)` because the other players' costs are normalized.
* `optSecond` is "the second-largest `opt_i` value": `max_{i ≠ j} min(opt_i, opt_j)`, which equals
  `max_{i ≠ i*} opt_i` for any maximizer `i*`. For `k = 1` there is no second value and it is `0`.
* `S_i` uses `v(S) ≥ max_{j<i} opt_j` and `v(S) > max_{j>i} opt_j`, encoded as
  `∀ j < i, opt_j ≤ v(S)` and `∀ j > i, opt_j < v(S)` (vacuous at the ends).
* Step 2's `argmin` is left open: a selection rule `sel` returns a pair `(î, Ŝ)` with `Ŝ ∈ S_î` of
  minimum cost over `⋃_i S_i` (nonempty by Lemma 5.1 when `B ≥ 0`); every theorem quantifies over
  all such rules.
* **Boundary repair (NPT).** `∅ ∈ S_i` is possible (only for the last player, when every other
  `opt_j` is `0`, e.g. `v ≡ 0`); the paper then outputs `Ŝ = ∅` and pays `B`, which violates no
  positive transfers. Here the rule outputs `∅` whenever `∅ ∈ ⋃_i S_i` (`∅` has cost `0`, so it is
  a minimizer) and pays `B` only when `Ŝ ≠ ∅`. This is the corrected mechanism of Theorem 5.2
  (see DISPROOF.md); it is unchanged whenever `∅ ∉ ⋃_i S_i`.
-/

open Finset

/-- `opt_i = max {v(S) : S ⊆ G_i, c(S) ≤ B}` (p. 24, PDF 25). -/
noncomputable def optI {n k : ℕ} (owner : Fin n → Fin k) (v : Finset (Fin n) → ℝ) (B : ℝ)
    (c : Profile n k) (i : Fin k) : ℝ :=
  fmax ((G owner i).powerset.filter (fun S => totalCost owner c S ≤ B)) v

/-- `opt^(2)`, the second-largest `opt_i` value (`0` when `k = 1`). -/
noncomputable def optSecond {n k : ℕ} (owner : Fin n → Fin k) (v : Finset (Fin n) → ℝ) (B : ℝ)
    (c : Profile n k) : ℝ :=
  fmax (univ.offDiag : Finset (Fin k × Fin k))
    (fun p => min (optI owner v B c p.1) (optI owner v B c p.2))

/-- `S ∈ S_i = {S ⊆ G_i : v(S) ≥ max_{j<i} opt_j, v(S) > max_{j>i} opt_j}` (p. 24, PDF 25). -/
def InSecondOptFamily {n k : ℕ} (owner : Fin n → Fin k) (v : Finset (Fin n) → ℝ) (B : ℝ)
    (c : Profile n k) (i : Fin k) (S : Finset (Fin n)) : Prop :=
  S ⊆ G owner i ∧ (∀ j, j < i → optI owner v B c j ≤ v S) ∧
    ∀ j, i < j → optI owner v B c j < v S

/-- A selection rule for step 2 of Mechanism 2ndOpt: `(î, Ŝ)` with `Ŝ ∈ S_î` of minimum cost
over `⋃_i S_i`, and `Ŝ = ∅` whenever `∅ ∈ ⋃_i S_i` (boundary repair). -/
def IsSecondOptSel {n k : ℕ} (owner : Fin n → Fin k) (C : Fin k → Set (CostFn n))
    (v : Finset (Fin n) → ℝ) (B : ℝ) (sel : Profile n k → Fin k × Finset (Fin n)) : Prop :=
  ∀ c, InClass C c →
    InSecondOptFamily owner v B c (sel c).1 (sel c).2 ∧
    (∀ i S, InSecondOptFamily owner v B c i S → totalCost owner c (sel c).2 ≤ totalCost owner c S) ∧
    ((∃ i, InSecondOptFamily owner v B c i ∅) → (sel c).2 = ∅)

/-- Mechanism 2ndOpt (p. 24, PDF 25) for the selection rule `sel`: output `Ŝ` and pay `B` to `î`
(nothing when `Ŝ = ∅`, boundary repair). -/
def secondOpt {n k : ℕ} (B : ℝ) (sel : Profile n k → Fin k × Finset (Fin n)) : DetMech n k :=
  ⟨fun c => (sel c).2, fun c i => if i = (sel c).1 ∧ (sel c).2 ≠ ∅ then B else 0⟩

end MultidimBFM


