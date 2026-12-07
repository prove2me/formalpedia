-- Prove2me | Definitions.hex_62.hex_c4.Def_BosonAntiConc_Irreps
-- name    : BosonAntiConc_Irreps
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:37:35.742658+00:00
-- url     : https://prove2.me/theorems/62c48a20-3488-575f-a96e-f5fee5a6cd10
-- title:
--   Irreducible components $\lambda_k^{(n)}$, projections $P_k^{(n)}$, dimensions $d_k^{(n)}$, iterated ladder maps, $g_k(O)$, $\alpha_{r,j+1,n}$, and the Howe components $\mathcal W_k$
-- statement:
--   Let $m\ge2$.
--
--   1. **Dimensions** (Eq. (12), (E38)): $d_k^{(n)}=\dfrac{2k+m-1}{m-1}\dbinom{k+m-2}{k}^2$.
--   2. **Irreducible components** (Eq. (11), quoted from [23]). Under the adjoint action $\omega_n$ of $U(m)$, $W_n\simeq\bigoplus_{k=0}^n\lambda_k^{(n)}$ is a multiplicity-free sum of $n+1$ pairwise inequivalent irreducible components, $\lambda_k^{(n)}$ of dimension $d_k^{(n)}$, and these dimensions are strictly increasing in $k$. Accordingly $\lambda_k^{(n)}$ is defined as the sum of all irreducible $\omega_n(U(m))$-invariant subspaces of $W_n$ of dimension $d_k^{(n)}$; this is the unique such subspace, i.e. the paper's component.
--   3. **Projections.** $P_k^{(n)}$ is the Hilbert–Schmidt orthogonal projection of $W_n$ onto $\lambda_k^{(n)}$, and $O_k^{(n)}=P_k^{(n)}(O)$.
--   4. **Iterated maps** (Eq. (C4)): $L_{k+1\to n}=L_{k+1}\circ\dots\circ L_n:W_n\to W_k$ and $R_{n\to k+1}=R_n\circ\dots\circ R_{k+1}:W_k\to W_n$ (identities when $k=n$).
--   5. **Reduced purities** (Eq. (C33)): $g_k(O)=\mathrm{Tr}\big[(L_{k+1\to n}(O))^2\big]$ for $O\in W_n$, $0\le k\le n$.
--   6. **Coefficients** (Eq. (C7)): $\alpha_{r,j+1,n}=\dfrac{(n-r)!\,(m+n+r-1)!}{(j-r)!\,(j+m+r-1)!}$ for $r\le j\le n$.
--   7. **Howe components** (Eq. (B143)): $\mathcal W_k=\bigoplus_{n\ge k}\lambda_k^{(n)}\subseteq\mathcal W$, and the joint $U(m)\times\mathfrak{sl}_2$ action given by the operators $\omega(U)$, $L$, $R$.
--   8. The canonical basis $e=\begin{pmatrix}0&1\\0&0\end{pmatrix}$, $f=\begin{pmatrix}0&0\\1&0\end{pmatrix}$, $h=\begin{pmatrix}1&0\\0&-1\end{pmatrix}$ of $\mathfrak{sl}_2(\mathbb C)$ (Eq. (B18)).
--
--   These objects carry the representation-theoretic chain (Propositions 4–8, Theorems 3–5) that leads to the closed form of $P_2(m,n)$.
--
--   **Formalization Note** $\lambda_k^{(n)}$ is defined from the $U(m)$-action alone, never through $L$ or $R$, so that Propositions 6–8 and Theorem 3 are genuine statements. $d_k^{(n)}$ is real-valued (it is an integer for $m\ge2$). The iterated maps are computed in $\mathcal W$ as powers $L^{n-k}$, $R^{n-k}$ and read off in the target sector. $\alpha$ is written `alpha m n r j` for $\alpha_{r,j+1,n}$; at $r=j$ it equals $(n-j)!(m+n+j-1)!/(m+2j-1)!$.
-- source:
--   H. Mhiri, H. Thomas, L. Monbroussou, U. Chabaud, Z. Holmes, E. Kashefi, Boson sampling beyond the dilute regime: second moments and anti-concentration, arXiv:2604.14323v1, p. 4 (Eqs. (11)–(13), main-text Lemma 1 quoting [23]), p. 17, p. 18 (Eq. (B18)), p. 28 (Eq. (B143)), p. 30 (Eq. (C4)), p. 31 (Eq. (C7)), p. 33 (Eq. (C33)), p. 48 (Eqs. (E37)–(E38))

import Mathlib
import Definitions.hex_4f.hex_b9.Def_BosonAntiConc_RepBasics
import Definitions.hex_56.hex_17.Def_BosonAntiConc_Photonic

/-!
# Irreducible components `λ_k^(n)` of `W_n`, their projections, and the quantities of Appendix C

Mhiri, Thomas, Monbroussou, Chabaud, Holmes, Kashefi, *Boson sampling beyond the dilute regime:
second moments and anti-concentration*, arXiv:2604.14323v1:
Eqs. (11)–(13), p. 4 and Lemma 1 (main text), p. 4 (decomposition `W_n ≃ ⊕_{k=0}^n λ_k^(n)` and
dimensions `d_k^(n)`, quoted from [23]); Eq. (12), p. 4 and (E38), p. 48 (`d_k^(n)`);
Eqs. (C4), p. 30 and (C33), p. 33 (iterated maps `L_{j+1→n}`, `R_{n→j+1}` and `g_k(O)`);
Eq. (C7), p. 31 (coefficients `α_{r,j+1,n}`); Eq. (B18), p. 18 (canonical basis of `𝔰𝔩₂`).

**The components `λ_k^(n)`.** By [23] (quoted on p. 4 and p. 17), for `m ≥ 2` the representation
`ω_n` of `U(m)` on `W_n` is multiplicity free: `W_n ≃ ⊕_{k=0}^n λ_k^(n)` with `n + 1` pairwise
inequivalent irreducible components, `λ_k^(n)` of dimension
`d_k^(n) = (2k+m−1)/(m−1) · C(k+m−2, k)²`, strictly increasing in `k`. Hence `λ_k^(n)` is the
unique irreducible `ω_n`-invariant subspace of dimension `d_k^(n)`, and it is defined here as the
sum of all irreducible invariant subspaces of that dimension — from the `U(m)`-action alone,
never through the lowering or raising maps.
-/

noncomputable section

namespace BosonAntiConc

open Matrix

/-- The dimension `d_k^(n) = (2k+m−1)/(m−1) · C(k+m−2, k)²` of the irreducible component
`λ_k^(n)` (Eq. (12), p. 4; Eq. (E38), p. 48). It does not depend on `n`. Meaningful for `m ≥ 2`
(the formula divides by `m − 1`). -/
def dimIrr (m k : ℕ) : ℝ :=
  (2 * (k : ℝ) + m - 1) / ((m : ℝ) - 1) * ((Nat.choose (k + m - 2) k : ℕ) : ℝ) ^ 2

/-- The **irreducible component** `λ_k^(n) ⊆ W_n` (Eq. (11), p. 4): the sum of all irreducible
`ω_n(U(m))`-invariant subspaces of `W_n` of dimension `d_k^(n)`. For `m ≥ 2` and `0 ≤ k ≤ n`
this is the `k`-th component of the multiplicity-free decomposition of [23]. -/
def lam (m n k : ℕ) : Submodule ℂ (Op m n) :=
  sSup {V | IsIrreducibleSub (omegaU m n) V ∧ (Module.finrank ℂ V : ℝ) = dimIrr m k}

/-- The projection `P_k^(n) : W_n → W_n` onto `λ_k^(n)`, orthogonal for the Hilbert–Schmidt
inner product (Proposition 2, p. 8: "a projection map onto the isotypic component `λ_k^(n)`");
`O_k^(n) := P_k^(n)(O)` is the component of `O` on `λ_k^(n)`. -/
def proj (m n k : ℕ) : Op m n →ₗ[ℂ] Op m n :=
  hsProj m n (lam m n k)

/-- `L_{k+1→n} = L_{k+1} ∘ ⋯ ∘ L_n : W_n → W_k`, the `n − k`-fold lowering map
(Eq. (C4), p. 30; the identity when `k = n`). Computed in `𝒲` as `L^{n−k}` on the sector `W_n`
and read off in the sector `W_k`. -/
def lowerFrom (m n k : ℕ) : Op m n →ₗ[ℂ] Op m k :=
  (DirectSum.component ℂ ℕ (fun n => Op m n) k) ∘ₗ ((Lop m) ^ (n - k)) ∘ₗ
    (DirectSum.lof ℂ ℕ (fun n => Op m n) n)

/-- `R_{n→k+1} = R_n ∘ ⋯ ∘ R_{k+1} : W_k → W_n`, the `n − k`-fold raising map
(Eq. (C4), p. 30; the identity when `k = n`), computed in `𝒲` as `R^{n−k}` and read off in `W_n`. -/
def raiseFrom (m k n : ℕ) : Op m k →ₗ[ℂ] Op m n :=
  (DirectSum.component ℂ ℕ (fun n => Op m n) n) ∘ₗ ((Rop m) ^ (n - k)) ∘ₗ
    (DirectSum.lof ℂ ℕ (fun n => Op m n) k)

/-- `R_{n→j+1} ∘ L_{j+1→n}(O)` for `O ∈ W_n`: lower `O` to `W_j`, then raise back to `W_n`
(Eq. (C6), p. 31). -/
def raiseLower (m n j : ℕ) (O : Op m n) : Op m n :=
  raiseFrom m j n (lowerFrom m n j O)

/-- `g_k(O) = Tr[(L_{k+1→n}(O))²]` for `O ∈ W_n`, `0 ≤ k ≤ n` (Eq. (C33), p. 33). -/
def gk (m n k : ℕ) (O : Op m n) : ℂ :=
  ((lowerFrom m n k O) ^ 2).trace

/-- The coefficients `α_{r,j+1,n} = (n−r)!(m+n+r−1)! / ((j−r)!(j+m+r−1)!)` of Eq. (C7), p. 31,
for `r ≤ j ≤ n`. At `r = j` this is `α_{j,j+1,n} = (n−j)!(m+n+j−1)!/(m+2j−1)!`, the value used in
Theorems 4 and 5 and Eq. (E37). -/
def alpha (m n r j : ℕ) : ℝ :=
  ((n - r).factorial * (m + n + r - 1).factorial : ℕ) /
    ((j - r).factorial * (j + m + r - 1).factorial : ℕ)

/-- The rank-one Fock projector `|R⟩⟨R| ∈ W_n` of an occupation pattern `R ∈ Φ_m^n`. -/
def fockProj {m n : ℕ} (R : Cfg m n) : Op m n :=
  fun T S => if T = R ∧ S = R then 1 else 0

/-- The canonical basis element `e = [[0,1],[0,0]]` of `𝔰𝔩₂(ℂ)` (Eq. (B18), p. 18). -/
def sl2e : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ :=
  ⟨!![0, 1; 0, 0], by simp [LieAlgebra.SpecialLinear.sl, Matrix.trace_fin_two]⟩

/-- The canonical basis element `f = [[0,0],[1,0]]` of `𝔰𝔩₂(ℂ)` (Eq. (B18), p. 18). -/
def sl2f : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ :=
  ⟨!![0, 0; 1, 0], by simp [LieAlgebra.SpecialLinear.sl, Matrix.trace_fin_two]⟩

/-- The canonical basis element `h = [[1,0],[0,−1]]` of `𝔰𝔩₂(ℂ)` (Eq. (B18), p. 18). -/
def sl2h : LieAlgebra.SpecialLinear.sl (Fin 2) ℂ :=
  ⟨!![1, 0; 0, -1], by simp [LieAlgebra.SpecialLinear.sl, Matrix.trace_fin_two]⟩

/-- The `U(m) × 𝔰𝔩₂` component `𝒲_k = ⊕_{n ≥ k} λ_k^(n) ⊆ 𝒲` (Eq. (B143), p. 28): the sum over
`n ≥ k` of the copies of `λ_k^(n)` in the sectors `W_n`. -/
def howeComp (m k : ℕ) : Submodule ℂ (OpSpace m) :=
  ⨆ (n : ℕ) (_ : k ≤ n), (lam m n k).map (DirectSum.lof ℂ ℕ (fun n => Op m n) n)

/-- The joint `U(m) × 𝔰𝔩₂` action on `𝒲`, as the family of operators `ω(U)` (`U ∈ U(m)`), `L` and
`R` (the `𝔰𝔩₂` action is generated by `L` and `R`, with `H = [L, R]`; Lemma 2 (Appendix B)). A
subspace is invariant under this family iff it is invariant under `U(m)` and `𝔰𝔩₂`. -/
def jointFam (m : ℕ) : Matrix.unitaryGroup (Fin m) ℂ ⊕ Fin 2 → Module.End ℂ (OpSpace m) :=
  Sum.elim (omegaUW m) ![Lop m, Rop m]

end BosonAntiConc


