-- Prove2me | Definitions.hex_e7.hex_b3.Def_BHPRindler_SymRep
-- name    : BHPRindler_SymRep
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T08:52:15.490549+00:00
-- url     : https://prove2.me/theorems/e7b34a51-d797-55fc-b433-d744a1f0efa0
-- title:
--   $\mathrm{Sym}^k(\mathbb C^d)$, the bosonic representation $X^{(k)}$, the generators $H_{ij},E_{ij}$, $\mathrm{Sym}^k(U)$, and the output blocks $\sigma_A^{(k)},\sigma_C^{(k)}$ of (74)
-- statement:
--   * $\mathrm{Sym}^k(\mathbb C^d)$ has basis the occupation tuples with $|l|=k$.
--   * $X^{(k)}$ is the $k$-photon restriction of the bosonic bilinear $\hat X=\sum_{ij}a_i^\dagger X_{ij}a_j$ (p. 20, (55), (57)): $\langle m|a_i^\dagger a_j|m'\rangle=\sqrt{m_i}\sqrt{m'_j}\,[m+e_j=m'+e_i]$. This is the $k$-th completely symmetric representation of the Lie algebra element $X$; $I^{(k)}=kI$.
--   * The generators of $\mathfrak{sl}(d,\mathbb C)$ (Appendix A): $H_{ij}=e_{ii}-e_{jj}$ and $E_{ij}=e_{ij}$ for ordered pairs $i\ne j$, $L=2d(d-1)$ in total (an overcomplete family containing the Chevalley–Serre basis $j=i+1$).
--   * $\mathrm{Sym}^k(U)$, the $k$-th symmetric power of $U$ in the occupation basis ($|m\rangle$ the normalized symmetrization of a word of type $m$), and $R(U)=\bigoplus_{k\ge1}\mathrm{Sym}^k(U)$ on $A$; the $k$-photon block of an operator on $A$.
--   * For the input $\sum_i\beta_ie_i$: $\sigma_{AC}^{(k)}=\sum_I\sum_i\beta_i\sqrt{l_{I,i}+1}\,|I(i)\rangle_A|I\rangle_C$ (74) ($I$ over $(k-1)$-photon tuples), $\sigma_A^{(k)}=\operatorname{Tr}_C\sigma_{AC}^{(k)}$ (the block (52)) and $\sigma_C^{(k)}=\operatorname{Tr}_A\sigma_{AC}^{(k)}$. In Lean, `sigmaA d β k` is $\sigma_A^{(k+1)}$ and `sigmaC d β k` is $\sigma_C^{(k+1)}$, which avoids $k-1$.
--   * The diagonal part of a matrix.
--
--   **Formalization Note** The blocks are defined from the same amplitude function as the Unruh isometry, so $\mathcal E(\beta\beta^\dagger)$ restricted to A-block $k$ is $(1-z)^{d+1}z^{k-1}\sigma_A^{(k)}$ by construction.
-- source:
--   Brádler, Hayden, Panangaden, Quantum Communication in Rindler Spacetime, arXiv:1007.0997v3, Theorem 12, p. 19; Theorem 13 and Eq. (57), p. 21; Corollary 17, p. 27; Eq. (74), p. 28; Appendix A, p. 37

import Mathlib
import Definitions.hex_b2.hex_67.Def_BHPRindler_Unruh

open Matrix
open scoped Kronecker ComplexOrder ComplexConjugate

noncomputable section

namespace BHPRindler

/-!
# Completely symmetric representations, `sl(d, ℂ)` generators and the output blocks

Brádler, Hayden, Panangaden, *Quantum Communication in Rindler Spacetime*, arXiv:1007.0997v3,
Theorem 12 (p. 19), Theorem 13 and Eq. (57) (p. 21), Corollary 17 (p. 27), Eq. (74) and
Lemmas 20–21 (pp. 28–29), Appendix A (p. 37).

* `Sym d k`: the occupation tuples of `k` photons in `d` modes, the basis `|l⟩` of `Sym^k(ℂ^d)`.
* `dGamma d k X = X^{(k)}`: the bosonic bilinear `X̂ = ∑_{ij} a_i† X_{ij} a_j` (p. 20, (55), (57))
  restricted to `k` photons, i.e. the `k`-th completely symmetric representation of the Lie
  algebra element `X` (the derived action; `I^{(k)} = k I`). Matrix entries:
  `⟨m| a_i† a_j |m'⟩ = √(m_i) √(m'_j) [m + e_j = m' + e_i]`.
* The generators (Appendix A, p. 37): `H_ij = e_ii − e_jj` and `E_ij = e_ij` for ordered pairs
  `i ≠ j`, an overcomplete family of `L = 2d(d−1)` elements of `sl(d, ℂ)`, containing the
  Chevalley–Serre basis (`j = i + 1`, with `E_ij† = E_ji`).
* `symPow d k U = Sym^k(U)`: the `k`-th symmetric power of `U ∈ U(d)` in the occupation basis,
  `⟨m|Sym^k U|m'⟩ = c_m c_{m'} ∑_{w ∈ type m} ∑_{w' ∈ type m'} ∏_t U_{w_t w'_t}`, where `w` ranges
  over words `Fin k → Fin d` with occupation type `m` and `c_m = (∏ᵢ mᵢ! / k!)^{1/2}` (the state
  `|m⟩` is the normalized symmetrization of any word of type `m`).
* Eq. (74): `σ_{AC}^{(k)}` is the `k`-th term of the pure output; with `I` the `(k−1)`-photon
  tuple, `σ_{AC}^{(k)} = ∑_I ∑ᵢ βᵢ √(l_{I,i}+1) |I(i)⟩_A|I⟩_C ∈ Sym^k ⊗ Sym^{k−1}`,
  `σ_A^{(k)} = Tr_C σ_{AC}^{(k)}` (the block (52)) and `σ_C^{(k)} = Tr_A σ_{AC}^{(k)}`.
  To avoid `k − 1` the Lean blocks are indexed by `k = k' + 1`:
  `sigmaA d β k' = σ_A^{(k'+1)}` on `Sym^{k'+1}` and `sigmaC d β k' = σ_C^{(k'+1)}` on `Sym^{k'}`.
-/

/-- The basis of `Sym^k(ℂ^d)`: occupation tuples `l : Fin d → ℕ` with `∑ᵢ lᵢ = k`. -/
abbrev Sym (d k : ℕ) := ↥(Finset.Nat.antidiagonalTuple d k)

/-- `X^{(k)}`: the `k`-photon restriction of the bosonic bilinear `∑_{ij} a_i† X_{ij} a_j`
(the `k`-th completely symmetric representation of the Lie algebra element `X`, Eq. (57)). -/
def dGamma (d k : ℕ) (X : Matrix (Fin d) (Fin d) ℂ) : Matrix (Sym d k) (Sym d k) ℂ :=
  fun m m' => ∑ i, ∑ j, X i j *
    (if (m : Occ d) + Pi.single j 1 = (m' : Occ d) + Pi.single i 1 then
      ((Real.sqrt ((m : Occ d) i : ℝ) * Real.sqrt ((m' : Occ d) j : ℝ) : ℝ) : ℂ) else 0)

/-- Index set of the generators: `H_ij` (left summand) and `E_ij` (right summand) for ordered
pairs `i ≠ j`; it has `L = 2d(d−1)` elements. -/
abbrev GenIdx (d : ℕ) := {p : Fin d × Fin d // p.1 ≠ p.2} ⊕ {p : Fin d × Fin d // p.1 ≠ p.2}

/-- The diagonal generator `H_ij = e_ii − e_jj`. -/
def genH {d : ℕ} (p : {p : Fin d × Fin d // p.1 ≠ p.2}) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.single p.1.1 p.1.1 1 - Matrix.single p.1.2 p.1.2 1

/-- The step generator `E_ij = e_ij` (one in row `i`, column `j`). -/
def genE {d : ℕ} (p : {p : Fin d × Fin d // p.1 ≠ p.2}) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.single p.1.1 p.1.2 1

/-- The generators `λ_α`, `α ∈ GenIdx d`, in the fundamental representation (Appendix A). -/
def gen {d : ℕ} : GenIdx d → Matrix (Fin d) (Fin d) ℂ
  | Sum.inl p => genH p
  | Sum.inr p => genE p

/-- Occupation type of a word `w : Fin k → Fin d`: `i ↦ #{t | w t = i}`. -/
def occType {d k : ℕ} (w : Fin k → Fin d) : Occ d :=
  fun i => (Finset.univ.filter fun t => w t = i).card

/-- Matrix entry `⟨m|Sym^k U|m'⟩` of the symmetric power of `U` in the occupation basis
(`k = |m|`; zero unless `|m| = |m'|`, so the operator `⊕_k Sym^k U` is block diagonal). -/
def symPowEntry {d : ℕ} (U : Matrix (Fin d) (Fin d) ℂ) (m m' : Occ d) : ℂ :=
  if photons m = photons m' then
    ((Real.sqrt ((∏ i, ((m i).factorial : ℝ)) / ((photons m).factorial : ℝ)) *
        Real.sqrt ((∏ i, ((m' i).factorial : ℝ)) / ((photons m).factorial : ℝ)) : ℝ) : ℂ) *
      ∑ w : Fin (photons m) → Fin d, ∑ w' : Fin (photons m) → Fin d,
        if occType w = m ∧ occType w' = m' then ∏ t, U (w t) (w' t) else 0
  else 0

/-- `Sym^k(U)`: the `k`-th completely symmetric representation of `U` on `Sym^k(ℂ^d)`. -/
def symPow (d k : ℕ) (U : Matrix (Fin d) (Fin d) ℂ) : Matrix (Sym d k) (Sym d k) ℂ :=
  fun m m' => symPowEntry U m m'

/-- `R(U) = ⊕_{k≥1} Sym^k(U)` on the output space `⊕_{k≥1} Sym^k(ℂ^d)`. -/
def symRep (d : ℕ) (U : Matrix (Fin d) (Fin d) ℂ) : Matrix (OutA d) (OutA d) ℂ :=
  fun m m' => symPowEntry U m.1 m'.1

lemma sym_succ_pos {d k : ℕ} (m : Sym d (k + 1)) : 0 < photons (m : Occ d) := by
  have h := (Finset.Nat.mem_antidiagonalTuple).mp m.2
  show 0 < ∑ i, (m : Occ d) i
  rw [h]; omega

/-- The `(k+1)`-photon block (A-block `k + 1`) of an operator on `⊕_{k≥1} Sym^k(ℂ^d)`. -/
def blockA {d : ℕ} (X : Matrix (OutA d) (OutA d) ℂ) (k : ℕ) :
    Matrix (Sym d (k + 1)) (Sym d (k + 1)) ℂ :=
  fun m m' => X ⟨m.1, sym_succ_pos m⟩ ⟨m'.1, sym_succ_pos m'⟩

/-- The `(k+1)`-th term `σ_{AC}^{(k+1)}` of the pure output (74) of the input `∑ᵢ βᵢ e_i`, as a
vector on `Sym^{k+1} ⊗ Sym^k`: `∑_I ∑ᵢ βᵢ √(l_{I,i}+1) |I(i)⟩_A |I⟩_C`. -/
def sigmaACvec (d : ℕ) (β : Fin d → ℂ) (k : ℕ) : Sym d (k + 1) × Sym d k → ℂ :=
  fun p => amp β p.1.1 p.2.1

/-- `σ_A^{(k+1)} = Tr_C σ_{AC}^{(k+1)}` — the `(k+1)`-th block (52) of the output (51). -/
def sigmaA (d : ℕ) (β : Fin d → ℂ) (k : ℕ) : Matrix (Sym d (k + 1)) (Sym d (k + 1)) ℂ :=
  ZeroCapacityChannels.ptraceRight (DepolGaussian.pureState (sigmaACvec d β k))

/-- `σ_C^{(k+1)} = Tr_A σ_{AC}^{(k+1)}` — the `(k+1)`-th block (82) of the complementary output,
on `Sym^k(ℂ^d)`. -/
def sigmaC (d : ℕ) (β : Fin d → ℂ) (k : ℕ) : Matrix (Sym d k) (Sym d k) ℂ :=
  ZeroCapacityChannels.ptraceLeft (DepolGaussian.pureState (sigmaACvec d β k))

/-- The diagonal part `diag(X)` of a matrix. -/
def diagPart {n : Type} [DecidableEq n] (X : Matrix n n ℂ) : Matrix n n ℂ :=
  Matrix.diagonal fun i => X i i

end BHPRindler


