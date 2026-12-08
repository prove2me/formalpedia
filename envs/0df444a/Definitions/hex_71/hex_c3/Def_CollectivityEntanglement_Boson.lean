-- Prove2me | Definitions.hex_71.hex_c3.Def_CollectivityEntanglement_Boson
-- name    : CollectivityEntanglement_Boson
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T11:40:56.038488+00:00
-- url     : https://prove2.me/theorems/71c3a93a-c746-5a02-91cf-38dc86d9d553
-- title:
--   The auxiliary bosonic pairing model: Fock space, the embedding $J$, $E_b$ and $Q^b_k$
-- statement:
--   The finite-particle bosonic Fock space as polynomials with the Fischer inner product; the hard-core embedding $J$ (S.760); the rotated mode pairs of a singular-value decomposition $F=U\,\mathrm{diag}(s)\,V^\dagger$ (S.762); $r_k=s_k/(1+\varepsilon_k)$; the two-mode squeezed vacua $|\phi_k\rangle$ (S.767) and $\langle\psi|J^\dagger Q^b_kJ|\psi\rangle$ with $Q^b_k=1-|\phi_k\rangle\langle\phi_k|$; $E_b=\sum_k(\varepsilon_k-1)$ (S.768).
--
--   **Formalization Note** The rotation is the one that diagonalizes the pairing, $a_a^\dagger=\sum_k\overline{U_{ak}}\hat a_k^\dagger$, $b_b^\dagger=\sum_kV_{bk}\hat b_k^\dagger$ (the paper prints $(U_F)_{ak}$ in the first formula, inconsistent with its own $U_F^\dagger FV_F=\mathrm{diag}(s_k)$); the annihilation pairing of $H_b$ is read as $\overline{F_{ab}}\,b_ba_a$, as for $H_F$.
-- source:
--   D. Kim, T. Kuwahara, Collectivity limits quantum entanglement, arXiv:2609.36113v2, Supplementary Note 12 C, Eqs. (S.759)-(S.769), pp. 80-81 (PDF 95-96)

import Mathlib
import Definitions.hex_7a.hex_95.Def_CollectivityEntanglement_SpinModels

set_option autoImplicit false

open scoped BigOperators Matrix

noncomputable section

namespace CollectivityEntanglement

/-!
# The auxiliary bosonic pairing model: Fock space, the embedding `J`, `E_b` and `Q^b_k`

D. Kim and T. Kuwahara, arXiv:2609.36113v2, Supplementary Note 12 C, Eqs. (S.759)-(S.769),
pp. 80-81 (PDF 95-96).

**Formalization Note.** The finite-particle bosonic Fock space of finitely many modes `σ` is
`MvPolynomial σ ℂ` with the Fischer inner product `⟨x^μ, x^{μ'}⟩ = δ_{μμ'} Π_i μ_i!` (the vacuum is
`1`, the creation operator of mode `i` is multiplication by `x_i`, so `x^μ/√(μ!)` is the occupation
state `|μ⟩`). Every vector used here (the image of a spin state under `J`) has finitely many
particles. One mode sits at every site; `J` maps the hard-core occupation state with occupied set
`R ∪ T` to `Π_{x ∈ R ∪ T} a_x† |vac⟩` (Eq. (S.760)).

A singular-value decomposition `F = U diag(s) V†` (`U, V` unitary, `s ≥ 0`) gives the mode pairs
`k` that diagonalize the pairing of `H_b` (Eqs. (S.762)-(S.763)): `â_k† = Σ_a U_{ak} a_a†` and
`b̂_k† = Σ_b conj(V_{bk}) b_b†`, so that `Σ_{ab} F_{ab} a_a† b_b† = Σ_k s_k â_k† b̂_k†`; equivalently
`a_a† = Σ_k conj(U_{ak}) â_k†` and `b_b† = Σ_k V_{bk} b̂_k†` (Eq. (S.762) defines
`â_k := Σ_a conj((U_F)_{ak}) a_a`, `b̂_k := Σ_b (V_F)_{bk} b_b`, and p. 81 gives `a_a† = Σ_k conj((U_F)_{ak}) â_k†`,
`U_F† F V_F = diag(s_k)`).
A Fock vector is rewritten in the rotated modes by this linear substitution. With
`ε_k = (1 − s_k²)^{1/2}`, `r_k = s_k/(1 + ε_k)`, the two-mode squeezed vacuum of pair `k` is
`|ϕ_k⟩ = (1 − r_k²)^{1/2} Σ_m (−r_k)^m |m, m⟩` (Eq. (S.767)), and
`⟨Ψ|Q^b_k|Ψ⟩ = ‖Ψ‖² − ‖(⟨ϕ_k| ⊗ 1)Ψ‖²` for `Q^b_k = 1 − |ϕ_k⟩⟨ϕ_k|` (Eq. (S.769)); the partial
inner product with `|m, m⟩` extracts, with weight `m!`, the part of the rotated polynomial of
degree `m` in both `â_k` and `b̂_k`. `E_b := Σ_k (ε_k − 1)` (Eq. (S.768)) is computed from the
eigenvalues `s_k²` of `F†F`.
-/

open Classical

/-- The Fischer (bosonic Fock) inner product of finite-particle vectors. -/
def fischer {σ : Type*} (p q : MvPolynomial σ ℂ) : ℂ :=
  ∑ μ ∈ p.support ∪ q.support,
    star (MvPolynomial.coeff μ p) * MvPolynomial.coeff μ q * (μ.prod fun _ k => ((k.factorial : ℕ) : ℂ))

/-- The squared Fock norm. -/
def fockNormSq {σ : Type*} (p : MvPolynomial σ ℂ) : ℝ := (fischer p p).re

/-- The occupation numbers of a hard-core configuration. -/
def occ {D ℓ : ℕ} (x : Cfg (microDims D ℓ 2)) : Site D ℓ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun s => (x s : ℕ)

/-- The isometric embedding `J = J_A ⊗ J_B` of the spin space into Fock space (Eq. (S.760)). -/
def Jemb {D ℓ : ℕ} (ψ : Vec (microDims D ℓ 2)) : MvPolynomial (Site D ℓ) ℂ :=
  ∑ x, MvPolynomial.monomial (occ x) (ψ x)

/-- Rewriting a Fock vector in the rotated mode pairs of the SVD `F = U diag(s) V†`: the mode of
`x_A(a)` becomes `Σ_k conj(U_{ak}) â_k` and the mode of `x_B(b)` becomes `Σ_k V_{bk} b̂_k`; the rotated
modes are `Sum.inl k` (`â_k`) and `Sum.inr k` (`b̂_k`). -/
def rotate (D ℓ : ℕ) (U V : Matrix (Fin (Nh D ℓ)) (Fin (Nh D ℓ)) ℂ) :
    MvPolynomial (Site D ℓ) ℂ →ₐ[ℂ] MvPolynomial (Fin (Nh D ℓ) ⊕ Fin (Nh D ℓ)) ℂ :=
  MvPolynomial.aeval fun x =>
    if x ∈ halfA D ℓ then
      ∑ a : Fin (Nh D ℓ), if lexRank x = a then
        ∑ k, MvPolynomial.C (star (U a k)) * MvPolynomial.X (Sum.inl k) else 0
    else
      ∑ b : Fin (Nh D ℓ), if lexRank x = Nh D ℓ + b then
        ∑ k, MvPolynomial.C (V b k) * MvPolynomial.X (Sum.inr k) else 0

/-- The part of a rotated Fock vector with `p` quanta in `â_k` and `q` quanta in `b̂_k`, as a
polynomial in the other rotated modes (coefficients of `â_k^p b̂_k^q`). -/
def slice {N : ℕ} (k : Fin N) (p q : ℕ) (P : MvPolynomial (Fin N ⊕ Fin N) ℂ) :
    MvPolynomial (Fin N ⊕ Fin N) ℂ :=
  ∑ μ ∈ P.support, if μ (Sum.inl k) = p ∧ μ (Sum.inr k) = q then
    MvPolynomial.monomial ((μ.erase (Sum.inl k)).erase (Sum.inr k)) (MvPolynomial.coeff μ P) else 0

/-- `r_k = s_k/(1 + (1 − s_k²)^{1/2})` (before Eq. (S.764)). -/
def rSq (s : ℝ) : ℝ := s / (1 + Real.sqrt (1 - s ^ 2))

/-- `‖(⟨ϕ_k| ⊗ 1)Ψ‖²` for a rotated Fock vector `P`, with
`|ϕ_k⟩ = (1 − r²)^{1/2} Σ_m (−r)^m |m, m⟩` (Eq. (S.767)). -/
def pairVacOverlapSq {N : ℕ} (r : ℝ) (k : Fin N) (P : MvPolynomial (Fin N ⊕ Fin N) ℂ) : ℝ :=
  fockNormSq (∑ m ∈ Finset.range (P.totalDegree + 1),
    MvPolynomial.C (((Real.sqrt (1 - r ^ 2) * (-r) ^ m * (m.factorial : ℝ) : ℝ) : ℂ)) *
      slice k m m P)

/-- `⟨ψ|J† Q^b_k J|ψ⟩` for the mode pair `k` of the SVD `(U, V, s)` (Eq. (S.771)). -/
def QbExpect (D ℓ : ℕ) (U V : Matrix (Fin (Nh D ℓ)) (Fin (Nh D ℓ)) ℂ) (s : Fin (Nh D ℓ) → ℝ)
    (k : Fin (Nh D ℓ)) (ψ : Vec (microDims D ℓ 2)) : ℝ :=
  fockNormSq (rotate D ℓ U V (Jemb ψ)) - pairVacOverlapSq (rSq (s k)) k (rotate D ℓ U V (Jemb ψ))

/-- `(U, V, s)` is a singular-value decomposition `F = U diag(s) V†`. -/
def IsSVD {N : ℕ} (F U V : Matrix (Fin N) (Fin N) ℂ) (s : Fin N → ℝ) : Prop :=
  Uᴴ * U = 1 ∧ Vᴴ * V = 1 ∧ (∀ k, 0 ≤ s k) ∧ F = U * Matrix.diagonal (fun k => (s k : ℂ)) * Vᴴ

/-- `E_b := Σ_k ((1 − s_k²)^{1/2} − 1)` (Eq. (S.768)), `s_k²` the eigenvalues of `F†F`. -/
def Eb (D ℓ : ℕ) (α : ℝ) : ℝ :=
  ((specAsc ((Fmat D ℓ α)ᴴ * Fmat D ℓ α)).map fun lam2 => Real.sqrt (1 - lam2) - 1).sum

end CollectivityEntanglement


