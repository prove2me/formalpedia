-- Prove2me | Definitions.hex_87.hex_62.Def_AntiSymCheap_SchurSampling
-- name    : AntiSymCheap_SchurSampling
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:19:33.752727+00:00
-- url     : https://prove2.me/theorems/87629594-c498-5085-812c-d806b1f64ad6
-- title:
--   Algorithms 4, 5, 6 (weak and unitary Schur sampling, purity amplification), $\rho[\lambda]$, $\rho_{\rm opt}$ and the controlled-SWAP count
-- statement:
--   **Outer loop** (Algorithms 4-6, step 2): while the unsampled qudits $U$ are non-empty, run Algorithm 3 with $\epsilon=\delta/2n$ on $U$ (its own size as its $n$). Record the returned block and return the candidates to $U$. The recursion sums over all histories of blocks.
--
--   - Algorithm 4: $p_L$ is the probability that the column-length list $L=[\lambda'_1,\lambda'_2,\dots]$ is returned.
--   - Algorithm 5 (input $\rho^{\otimes n}$): $\sigma_L$ is the state of the sampled register (blocks in production order) jointly with label $L$. The stray weight is the total weight of labels that are not partitions $\lambda\vdash_d n$.
--   - Algorithm 6: the last qudit of the last block.
--   - $\rho[\lambda]=\dim V_\lambda\cdot\Pi_A\Pi_\lambda\rho^{\otimes n}\Pi_\lambda\Pi_A$, the paper's Eq. (80) written through Eq. (101).
--   - $\rho_{\rm opt}$ is qudit $n$ of the state of Eq. (95), $\sum_\lambda\operatorname{Tr}[\Pi_\lambda\rho^{\otimes n}]\,\Pi_A\Pi_\lambda\rho^{\otimes n}\Pi_\lambda\Pi_A/\operatorname{Tr}[\Pi_A\Pi_\lambda\rho^{\otimes n}\Pi_\lambda\Pi_A]$.
--   - Controlled-SWAP count: the worst case over all runs. A call of Algorithm 1 with $k$ register qudits applies $k$ controlled $-P_{(i,k+1)}$ in step 2, and $k$ more on failure in step 6.
--
--   **Formalization Note** *Eq. (80).* By Eq. (101) and Lemma 21, $U_{\rm schur}\Pi_A\Pi_\lambda U_{\rm schur}^\dagger=|0_\lambda\rangle\langle0_\lambda|\otimes I_{W_\lambda}$. Since $\rho^{\otimes n}$ commutes with permutations, $\Pi_\lambda\rho^{\otimes n}\Pi_\lambda=U^\dagger(I_{V_\lambda}\otimes\omega)U$ and $\operatorname{Tr}_{V_\lambda}$ gives $\dim V_\lambda\cdot\omega$. So Lean's $\rho[\lambda]$ equals the paper's for every choice of $U_{\rm schur}$, with no transform fixed.
--
--   *Eq. (95).* A term of Eq. (95) whose denominator vanishes has $\operatorname{Tr}[\Pi_\lambda\rho^{\otimes n}]=0$ (Lemma 21) and is $0$, which is Lean's $x/0=0$.
--
--   *Fuel.* The recursion runs $n$ times. Every call of Algorithm 3 returns at least one qudit, so $n$ calls empty $U$.
-- source:
--   arXiv:2610.06737v1, Algorithm 4, p. 21, Eq. (73); Eq. (77), p. 22; Algorithm 5, pp. 22-23, Eqs. (79)-(80); Algorithm 6, p. 25, Eq. (94); Eq. (95), p. 26; Eq. (101), p. 34

import Mathlib
import Definitions.hex_1b.hex_c4.Def_AntiSymCheap_Algorithms
import Definitions.hex_75.hex_6e.Def_AntiSymCheap_SchurWeyl

/-!
# Algorithms 4-6: weak and unitary Schur sampling, purity amplification

arXiv:2610.06737v1, Algorithm 4 (p. 21, Eq. (73)), Theorem 14's proof (p. 22, Eq. (77)),
Algorithm 5 (pp. 22-23, Eqs. (79)-(80)), Algorithm 6 (p. 25, Eq. (94)), Theorem 16's proof
(p. 26, Eq. (95)), Eq. (101) (p. 34).

**Encoding.** As for Algorithm 3, the registers are sets of qudits of the fixed `n`-qudit space.
A run of the outer loop is recorded by its *history*, the list `[S_1, S_2, …]` of the
anti-symmetric registers returned by the successive calls of Algorithm 3 (so `λ'_j = |S_j|`).
`schurRec` sums, over all histories, a `leaf` function of the history and of the unnormalized
operator of that branch. Every call of Algorithm 3 returns at least one qudit, so `n` outer
iterations exhaust the unsampled register.
-/

noncomputable section

open scoped Matrix BigOperators

namespace AntiSymCheap

open QAlgorithms QAlgorithms.Schur

/-- The qudits already returned in the history `h`. -/
def sampledSet {n : ℕ} (h : List (Finset (Fin n))) : Finset (Fin n) :=
  h.foldr (· ∪ ·) ∅

/-- Algorithms 4-6, step 2: the outer loop. While the unsampled register `U` (the qudits not in
the history) is non-empty, apply Algorithm 3 with `ϵ = δ/(2n)` to `U` (its own number of qudits
`|U|` is Algorithm 3's `n`), append the returned anti-symmetric register to the history, and put
the candidates back into `U`. `fuel` bounds the number of iterations; the sum of `leaf` over all
final histories is returned. -/
def schurRec (d : ℕ) {n : ℕ} (W : PrepFamily) (δ : ℝ) {β : Type*} [AddCommMonoid β]
    (leaf : List (Finset (Fin n)) → Op d n → β) :
    ℕ → List (Finset (Fin n)) → Op d n → β
  | 0, h, X => leaf h X
  | fuel + 1, h, X =>
      if Finset.univ \ sampledSet h = ∅ then leaf h X
      else ∑ S, schurRec d W δ leaf fuel (h ++ [S])
        (alg3RunOn d W (Finset.univ \ sampledSet h) (δ / (2 * n)) X S)

/-- The column-length list `[λ'_1, λ'_2, …]` read off a history. -/
def histLabel {n : ℕ} (h : List (Finset (Fin n))) : List ℕ := h.map Finset.card

/-- Algorithm 4, step 3: the probability `p_λ` that weak Schur sampling with accuracy `δ`,
run on the `n`-qudit state `ρ`, returns the partition with column lengths `L`. -/
def alg4Prob (d : ℕ) {n : ℕ} (W : PrepFamily) (δ : ℝ) (ρ : Op d n) (L : List ℕ) : ℝ :=
  (schurRec d W δ (β := ℂ) (fun h X => if histLabel h = L then X.trace else 0) n [] ρ).re

/-- The order in which Algorithm 5 appends the qudits to the sampled register: block after block,
each block in increasing order (the blocks are anti-symmetric, so the order inside a block does
not change the state). -/
def sampledOrder {n : ℕ} (h : List (Finset (Fin n))) : List (Fin n) :=
  h.flatMap fun S => S.sort (· ≤ ·)

/-- The relabelling that moves qudit `l[p]` to position `p` (the sampled register in production
order): `|y⟩ ↦ |x⟩` with `x p = y (l[p])`. For a complete history it is the permutation
operator of the reordering. -/
def reorderOp {d n : ℕ} (l : List (Fin n)) : Op d n :=
  Matrix.of fun x y => if ∀ p : Fin n, x p = y (l.getD p.val p) then 1 else 0

/-- Algorithm 5 on input `ρ^{⊗n}`: the classical-quantum output `σ`, as the unnormalized state
`σ_L` of the sampled register (`n` qudits, production order) jointly with the label
`L = [λ'_1, λ'_2, …]`. -/
def alg5Out (d : ℕ) {n : ℕ} (W : PrepFamily) (δ : ℝ) (ρ : Matrix (Fin d) (Fin d) ℂ) :
    List ℕ → Op d n :=
  schurRec d W δ (β := List ℕ → Op d n)
    (fun h X L => if histLabel h = L then
      reorderOp (sampledOrder h) * X * (reorderOp (sampledOrder h))ᴴ else 0)
    n [] (tensorPow ρ n)

/-- The label `L` is the column-length list of a partition `λ ⊢_d n`. -/
def IsShapeLabel (d n : ℕ) (L : List ℕ) : Prop := ∃ μ : Partition d n, colList μ.val = L

open Classical in
/-- The total weight of the outputs of Algorithm 5 whose label is not the column-length list of
a partition `λ ⊢_d n` (in `‖σ − Σ_λ ρ[λ] ⊗ |λ⟩⟨λ|‖₁` these blocks are compared with `0`; they are
positive semidefinite, so their trace norm is their trace). -/
def alg5Stray (d : ℕ) {n : ℕ} (W : PrepFamily) (δ : ℝ) (ρ : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  (schurRec d W δ (β := ℂ)
    (fun h X => if IsShapeLabel d n (histLabel h) then 0 else X.trace) n [] (tensorPow ρ n)).re

/-- The last qudit of the purified register of Algorithm 6 (the purified register holds the last
block of the history; its qudits are listed in increasing order, and its single-qudit marginals
coincide because it is anti-symmetric). -/
def lastQudit {n : ℕ} (h : List (Finset (Fin n))) : Option (Fin n) :=
  h.getLast?.bind fun S => (S.sort (· ≤ ·)).getLast?

/-- Algorithm 6 on input `ρ^{⊗n}`, step 3: the returned one-qudit state `ρ'`. -/
def alg6Out (d : ℕ) {n : ℕ} (W : PrepFamily) (δ : ℝ) (ρ : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  schurRec d W δ (β := Matrix (Fin d) (Fin d) ℂ)
    (fun h X => match lastQudit h with
      | some q => keepQudit q X
      | none => 0)
    n [] (tensorPow ρ n)

/-- Eq. (80), p. 23: `ρ[λ]`, defined by `U_schur ρ[λ] U_schur† = |0_λ⟩⟨0_λ| ⊗
Tr_{V_λ}[U_schur Π_λ ρ^{⊗n} Π_λ U_schur†]`, written without a Schur transform: by Eq. (101),
`U_schur Π_A Π_λ U_schur† = D_λ(A(λ')) ⊗ I_{W_λ} = |0_λ⟩⟨0_λ| ⊗ I_{W_λ}` (Lemma 21), and
`Π_λ ρ^{⊗n} Π_λ = U_schur†(I_{V_λ} ⊗ ω)U_schur` with `Tr_{V_λ}` giving `dim V_λ · ω`, so
`ρ[λ] = dim V_λ · Π_A Π_λ ρ^{⊗n} Π_λ Π_A` with `Π_A = Π^{λ'_1}_anti ⊗ ⋯ ⊗ Π^{λ'_{λ_1}}_anti`. -/
def rhoBracket {d n : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) (μ : Partition d n) : Op d n :=
  (Module.finrank ℂ (spechtSpace μ) : ℂ) •
    (blockAntiProj d μ.val * isotypicProjector μ * tensorPow ρ n * isotypicProjector μ *
      blockAntiProj d μ.val)

/-- Eq. (95), p. 26: the state after steps (i)-(ii) of the optimal purity amplification protocol
of [Li+25], with the label `λ` traced out:
`Σ_λ Tr[Π_λ ρ^{⊗n}] · Π_A Π_λ ρ^{⊗n} Π_λ Π_A / Tr[Π_A Π_λ ρ^{⊗n} Π_λ Π_A]`. -/
def li25State {d n : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) : Op d n :=
  ∑ μ : Partition d n,
    let M := blockAntiProj d μ.val * isotypicProjector μ * tensorPow ρ n * isotypicProjector μ *
      blockAntiProj d μ.val
    ((isotypicProjector μ * tensorPow ρ n).trace / M.trace) • M

/-- Algorithm 6 (p. 25) and its proof (p. 26): `ρ_opt`, the state returned by the optimal
purity amplification protocol of [Li+25]: step (iii) returns the register of the bottom box of
the rightmost column of `λ⋄`, i.e. the last qudit `n` of the state of Eq. (95). -/
def rhoOpt {d n : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  if h : 0 < n then keepQudit (⟨n - 1, by omega⟩ : Fin n) (li25State (n := n) ρ) else 0

/-! ## Controlled-SWAP count (Eq. (77)) -/

/-- The runs of Algorithm 3 on the qudit set `U` with `r` repetitions left, from register `S`:
the set of pairs (final register, number of controlled-SWAPs used), over all random choices and
measurement outcomes. A call of Algorithm 1 on a register of `k` qudits applies the `k`
controlled `−P_{(i,k+1)}` of `U_A` (step 2), and on failure `k` more in the correction
`U_A (W ⊗ I)` (step 6). -/
def alg3Runs (d : ℕ) {n : ℕ} (U : Finset (Fin n)) :
    ℕ → Finset (Fin n) → Finset (Finset (Fin n) × ℕ)
  | 0, S => {(S, 0)}
  | r + 1, S =>
      if (U \ S).Nonempty ∧ (S.card < d ∨ S.card = 1) then
        (U \ S).biUnion fun j =>
          ((alg3Runs d U r (insert j S)).image fun p => (p.1, p.2 + S.card)) ∪
            ((alg3Runs d U r S).image fun p => (p.1, p.2 + 2 * S.card))
      else {(S, 0)}

/-- The worst case, over all runs, of the number of controlled-SWAPs applied by the outer loop
of Algorithms 4-6 (accuracy `δ`) when the qudits of `B` are already sampled. -/
def schurCswapMax (d n : ℕ) (δ : ℝ) : ℕ → Finset (Fin n) → ℕ
  | 0, _ => 0
  | fuel + 1, B =>
      if Finset.univ \ B = ∅ then 0
      else (alg3Runs d (Finset.univ \ B) (alg3Rounds d (Finset.univ \ B).card (δ / (2 * n)))
          (firstOf (Finset.univ \ B))).sup fun p => p.2 + schurCswapMax d n δ fuel (B ∪ p.1)

/-- The worst-case number of controlled-SWAP operations of Algorithms 4, 5 and 6 (they share
the same sequence of Algorithm 1 calls) on `n` qudits of dimension `d` with accuracy `δ`. -/
def schurCswapCount (d n : ℕ) (δ : ℝ) : ℕ := schurCswapMax d n δ n ∅

end AntiSymCheap


