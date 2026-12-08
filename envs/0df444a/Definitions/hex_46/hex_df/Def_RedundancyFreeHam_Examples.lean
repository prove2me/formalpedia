-- Prove2me | Definitions.hex_46.hex_df.Def_RedundancyFreeHam_Examples
-- name    : RedundancyFreeHam_Examples
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:23:42.940488+00:00
-- url     : https://prove2.me/theorems/46dfde00-bfa5-5a71-92af-001fc0d5428a
-- title:
--   The Heisenberg example $H_r$, $Q_r(\beta)$, its flagged version $\tilde H_r$, and the canonical $K_{d,d}$
-- statement:
--   Take two sets $A,B$ of $r$ qubits and
--
--   $$H_r=\sum_{a\in A,b\in B}(X_aX_b+Y_aY_b+Z_aZ_b),\qquad Q_r(\beta)=\sum_{\ell=0}^{r}(2\ell+1)e^{-2\beta\ell(\ell+1)}$$
--
--   (Eqs. (58)-(59)). The flagged Hamiltonian attaches a fresh ancilla to each term,
--
--   $$\tilde H_r=\sum_{a,b}\bigl(X_aX_bZ_{c_{ab,x}}+Y_aY_bZ_{c_{ab,y}}+Z_aZ_bZ_{c_{ab,z}}\bigr)\qquad(61).$$
--
--   For even $d$, the canonical realization (Eq. (2)) of the complete bipartite graph $K_{d,d}$, with all $d$ vertices of $L$ ordered before those of $R$, is $O_i=X_i$ ($i\in L$) and $O_j=X_j\prod_{i\in L}Z_i$ ($j\in R$), with unit couplings (Eq. (62)); $L_1$ denotes the first $d/2$ qubits of $L$.
--
--   **Formalization Note** The sum in Eq. (59) is printed without an upper limit; the sector $S_A=S_B=r/2$ has total spin $\ell=0,\dots,r$, so the upper limit is $r$.
-- source:
--   Hastings, Schmidhuber, On The Complexity of Redundancy-Free Quantum Hamiltonians, arXiv:2610.03697v1, Section V B, Eqs. (58)-(62), pp. 18-19

import Mathlib
import Definitions.hex_04.hex_8e.Def_RedundancyFreeHam_Basic

open Matrix

namespace RedundancyFreeHam

/-!
# Entanglement examples of Section V B

arXiv:2610.03697v1, Section V B, Eqs. (58)–(65), pp. 18–19.

* `H_r = Σ_{a ∈ A, b ∈ B} (X_aX_b + Y_aY_b + Z_aZ_b)` on two sets `A`, `B` of `r` qubits
  (`Fin r ⊕ Fin r`, `A = inl`, `B = inr`) (Eq. (58)).
* `Q_r(β) = Σ_{ℓ=0}^{r} (2ℓ + 1) e^{−2βℓ(ℓ+1)}` (Eq. (59); the printed sum has no upper limit, the
  sector `S_A = S_B = r/2` has total spin `ℓ = 0, …, r`).
* The flagged Hamiltonian `H̃_r = Σ_{a,b} (X_aX_bZ_{c_{ab,x}} + Y_aY_bZ_{c_{ab,y}} +
  Z_aZ_bZ_{c_{ab,z}})` with one ancilla `c_{ab,µ}` per term (Eq. (61)); qubits
  `(Fin r ⊕ Fin r) ⊕ (Fin r × Fin r × Fin 3)`.
* The canonical realization (Eq. (62)) of the complete bipartite graph `K_{d,d}` on `Fin (2d)`,
  `L = {0, …, d−1}` ordered before `R = {d, …, 2d−1}`: `O_i = X_i` (`i ∈ L`),
  `O_j = X_j ∏_{i ∈ L} Z_i` (`j ∈ R`), all couplings one.
* The conditional Hamiltonian `G_d = Σ_i Z_i + d X_1⋯X_d` on the `d` qubits of `L` (Eq. (63)),
  its `L_1` (first `d/2` qubits) and the two strings `1^{d/2}0^{d/2}`, `0^{d/2}1^{d/2}` of Eq. (64).
-/

/-- Terms `σ^µ_a σ^µ_b` of `H_r`, indexed by `(a, b, µ)` (`µ = 0, 1, 2` for `X, Y, Z`). -/
def heisString (r : ℕ) (T : Fin r × Fin r × Fin 3) : Fin r ⊕ Fin r → Fin 4
  | Sum.inl a => if a = T.1 then T.2.2.succ else 0
  | Sum.inr b => if b = T.2.1 then T.2.2.succ else 0

/-- `H_r` (Eq. (58)). -/
def heisHam (r : ℕ) : Matrix (QBasis (Fin r ⊕ Fin r)) (QBasis (Fin r ⊕ Fin r)) ℂ :=
  ∑ T, pauliString (heisString r T)

/-- The `B` side `{inr b}` of `A | B`. -/
def heisSideB (r : ℕ) : Finset (Fin r ⊕ Fin r) := Finset.univ.image Sum.inr

/-- `Q_r(β) = Σ_{ℓ=0}^{r} (2ℓ+1) e^{−2βℓ(ℓ+1)}` (Eq. (59), upper limit `ℓ = r`). -/
noncomputable def heisQ (r : ℕ) (β : ℝ) : ℝ :=
  ∑ ℓ ∈ Finset.range (r + 1), (2 * (ℓ : ℝ) + 1) * Real.exp (-2 * β * ℓ * (ℓ + 1))

/-- Qubits of `H̃_r`: the `2r` physical qubits and one ancilla per term. -/
abbrev FlagQubit (r : ℕ) := (Fin r ⊕ Fin r) ⊕ (Fin r × Fin r × Fin 3)

/-- Terms `σ^µ_a σ^µ_b Z_{c_{ab,µ}}` of `H̃_r` (Eq. (61)). -/
def flagString (r : ℕ) (T : Fin r × Fin r × Fin 3) : FlagQubit r → Fin 4
  | Sum.inl q => heisString r T q
  | Sum.inr c => if c = T then 3 else 0

/-- `H̃_r` (Eq. (61)). -/
def flagHam (r : ℕ) : Matrix (QBasis (FlagQubit r)) (QBasis (FlagQubit r)) ℂ :=
  ∑ T, pauliString (flagString r T)

/-- The `B` side of a cut of `H̃_r`: the qubits of `B` together with the ancillas in `T`. -/
def flagSideB (r : ℕ) (T : Finset (Fin r × Fin r × Fin 3)) : Finset (FlagQubit r) :=
  (heisSideB r).image Sum.inl ∪ T.image Sum.inr

/-- The complete bipartite graph `K_{d,d}` on `Fin (2d)` with sides `{i < d}` and `{i ≥ d}`. -/
def bipGraph (d : ℕ) : SimpleGraph (Fin (2 * d)) :=
  SimpleGraph.fromRel (fun i j => i.val < d ∧ d ≤ j.val)

instance bipGraphDecidable (d : ℕ) : DecidableRel (bipGraph d).Adj := fun i j =>
  inferInstanceAs (Decidable (i ≠ j ∧ ((i.val < d ∧ d ≤ j.val) ∨ (j.val < d ∧ d ≤ i.val))))

/-- The canonical realization of `K_{d,d}` with unit couplings, `H = Σ_i O_i` (Eq. (62)). -/
def bipHam (d : ℕ) : Matrix (QBasis (Fin (2 * d))) (QBasis (Fin (2 * d))) ℂ :=
  ∑ i, pauliString (canonicalString (bipGraph d) i)

/-- `L_1`: the first `d/2` qubits of `L`. -/
def bipL1 (d : ℕ) : Finset (Fin (2 * d)) := Finset.univ.filter (fun i => i.val < d / 2)

/-- The conditional Hamiltonian `G_d = Σ_{i=1}^d Z_i + d X_1 ⋯ X_d` on the `d` qubits of `L`
(Eq. (63)): `H` restricted to the sector `X_j = +1` (`j ∈ R`), after a Hadamard on every qubit
of `L`. -/
def condHam (d : ℕ) : Matrix (QBasis (Fin d)) (QBasis (Fin d)) ℂ :=
  ∑ i : Fin d, pauliString (fun q => if q = i then 3 else 0) +
    (d : ℂ) • pauliString (fun _ : Fin d => 1)

/-- `L_1` inside the `d` qubits of `L`: the first `d/2` of them. -/
def condL1 (d : ℕ) : Finset (Fin d) := Finset.univ.filter (fun i => i.val < d / 2)

/-- The strings `1^{d/2} 0^{d/2}` (`true`) and `0^{d/2} 1^{d/2}` (`false`) of Eq. (64). -/
def condStr (d : ℕ) (first : Bool) : QBasis (Fin d) :=
  fun q => if decide (q.val < d / 2) = first then 1 else 0

end RedundancyFreeHam


