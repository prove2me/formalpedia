-- Prove2me | Definitions.hex_97.hex_8d.Def_SchmidtNonAdd_Entanglement
-- name    : SchmidtNonAdd_Entanglement
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T07:27:04.729767+00:00
-- url     : https://prove2.me/theorems/978da198-37e3-5b91-bcf4-05b538cc17e7
-- title:
--   Schmidt rank and Schmidt number $r_S$, $E_c^{(0,\infty)}$, $\hat\omega_\alpha$, the twirl $\tau$, $\hat\Delta$ and MCDC operations
-- statement:
--   A bipartite system is $\mathbb C^A\otimes\mathbb C^B$ with the product basis $|ab\rangle$. The $n$-copy state $\rho^{\otimes n}$ of a bipartite $\rho$ is regarded as a bipartite state of $(\mathbb C^A)^{\otimes n}\otimes(\mathbb C^B)^{\otimes n}$ (all $A$ factors against all $B$ factors).
--
--   - **Schmidt rank** of $\psi\in\mathbb C^A\otimes\mathbb C^B$: the least number of product vectors summing to $\psi$, i.e. the rank of the coefficient matrix $(\psi_{ab})$.
--   - **Schmidt number** (Terhal–Horodecki, Eq. (2)): $r_S(\rho)$ is the least $k$ with $\rho=\sum_a|v_a\rangle\langle v_a|$ for finitely many vectors of Schmidt rank $\le k$; equivalently $\min_{\{p_a,\psi_a\}}\max_a r_S(\psi_a)$.
--   - **Regularized zero-error entanglement cost** (Eq. (4)): $E_c^{(0,\infty)}(\rho)=\lim_n\frac1n\log_2 r_S(\rho^{\otimes n})$.
--   - **The two-qubit states** (Eq. (38)): $\hat\omega_\alpha=\frac{1-\alpha}2(|00\rangle\langle00|+|11\rangle\langle11|)+\alpha\Phi_2$, $\Phi_2=|\Phi_2\rangle\langle\Phi_2|$, $|\Phi_2\rangle=(|00\rangle+|11\rangle)/\sqrt2$.
--   - **MCDC operations** on $\mathbb C^D\otimes\mathbb C^D$ (p. 6, [22]): the local-unitary channels $X\mapsto(U\otimes V)X(U\otimes V)^\dagger$, together with every map $\tau\circ E\circ\tau$, where $\tau(X)=\int_G dg\,(U_g\otimes U_g^*)X(U_g\otimes U_g^*)^\dagger$ is the twirl over the group $G$ of unitaries diagonal in the incoherent basis, and $E$ is a CPTP map with $E\circ\hat\Delta=\hat\Delta\circ E$, $\hat\Delta(X)=\sum_i|ii\rangle\langle ii|X|ii\rangle\langle ii|$, and $E(|ij\rangle\langle ij|)=|ij\rangle\langle ij|$ for all $i\neq j$.
--
--   **Formalization Note** The twirl is written by its value: averaging the phase $e^{i(\theta_i-\theta_j-\theta_k+\theta_l)}$ that conjugation by $U_g\otimes U_g^*$ puts on $\langle ij|X|kl\rangle$ gives $1$ when $\{i,l\}=\{j,k\}$ and $0$ otherwise, so $\tau$ keeps the entries $\langle ii|X|kk\rangle$ and $\langle ij|X|ij\rangle$ and zeroes the rest. MCDC is the union of the two kinds of maps, as printed; it is not closed under composition here. The paper's "$\hat E$ is any CPTP map that commutes with $\hat\Delta$…" is read as a condition on the inner map $E$. The Schmidt number is $0$ on matrices that are not positive semidefinite, a value no statement uses; the cost is defined with `limUnder` and every theorem bounding it asserts convergence.
-- source:
--   Q. Yue and E. Chitambar, The Zero-error Entanglement Cost is Highly Non-Additive, arXiv:1808.10516v1, pp. 1-2 and 6 (PDF pp. 1-2, 6): Eq. (2), Eq. (4), Eq. (38), MCDC operations (p. 6)

import Mathlib
import Definitions.hex_a3.hex_ad.Def_SchmidtNonAdd_Coherence
import Definitions.hex_cc.hex_30.Def_QAlgorithms_Papers_Independent_Information100_P80

open Filter
open scoped Matrix ComplexOrder Kronecker

noncomputable section

namespace SchmidtNonAdd

/-!
# Entanglement objects of Yue–Chitambar, arXiv:1808.10516v1 (pp. 1–2, 6)

A bipartite system `ℂ^A ⊗ ℂ^B` is indexed by `A × B` (`A` first) with the product incoherent
basis `|ab⟩`. The `n`-copy state `ρ^{⊗n}` of a bipartite state is regarded as a bipartite state on
`(ℂ^A)^{⊗n} ⊗ (ℂ^B)^{⊗n}` (all `A` factors against all `B` factors): this is the published
`QAlgorithms.Papers.Independent.Information100.P80.groupedPower ρ n`, with entries
`Π_k ρ_{(a_k, b_k), (a'_k, b'_k)}` on `(Fin n → A) × (Fin n → B)`.
-/

/-- p. 2: the Schmidt rank `r_S(ψ)` of a vector `ψ ∈ ℂ^A ⊗ ℂ^B`, the least number of product
vectors summing to `ψ`, i.e. the rank of its `A × B` coefficient matrix `(ψ_{ab})`. -/
def schmidtRank {A B : Type*} [Fintype B] (v : A × B → ℂ) : ℕ :=
  (Matrix.of fun a b => v (a, b)).rank

/-- p. 2, Eq. (2) (Terhal–Horodecki): the Schmidt number of a bipartite operator `ρ`, the least
`k` such that `ρ = Σ_a |v_a⟩⟨v_a|` for finitely many (unnormalized) vectors `v_a` each of
Schmidt rank at most `k`. For a state this is `min over pure-state ensembles {p_a, ψ_a} of
max_a r_S(ψ_a)`. The set is nonempty for every positive semidefinite `ρ`; for other `ρ` the
value is `0` and is never used. -/
def schmidtNumber {A B : Type*} [Fintype A] [Fintype B] (ρ : Matrix (A × B) (A × B) ℂ) : ℕ :=
  sInf {k : ℕ | ∃ (m : ℕ) (v : Fin m → A × B → ℂ),
    (∀ a, schmidtRank (v a) ≤ k) ∧ ρ = ∑ a, proj (v a)}

/-- p. 2, Eq. (4): the sequence `n ↦ (1/n) log₂ r_S(ρ^{⊗n})`, `ρ^{⊗n}` on `A^n : B^n`. -/
def entCostSeq {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (ρ : Matrix (A × B) (A × B) ℂ) (n : ℕ) : ℝ :=
  Real.logb 2
    (schmidtNumber (QAlgorithms.Papers.Independent.Information100.P80.groupedPower ρ n)) / n

/-- p. 2, Eq. (4): the regularized zero-error entanglement cost
`E_c^(0,∞)(ρ) = lim_n (1/n) log₂ r_S(ρ^{⊗n})` (`limUnder`; the theorems that use it also assert
that the limit exists). -/
def regEntCost {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (ρ : Matrix (A × B) (A × B) ℂ) : ℝ :=
  limUnder atTop (entCostSeq ρ)

/-- p. 1: the two-qubit maximally entangled vector `|Φ_2⟩ = (|00⟩ + |11⟩)/√2`. -/
def maxEntVec2 : Fin 2 × Fin 2 → ℂ :=
  fun p => if p.1 = p.2 then ((1 / Real.sqrt 2 : ℝ) : ℂ) else 0

/-- p. 6, Eq. (38): `ω̂_α = ((1 − α)/2)(|00⟩⟨00| + |11⟩⟨11|) + α Φ_2` on `ℂ^2 ⊗ ℂ^2`,
`Φ_2 = |Φ_2⟩⟨Φ_2|`. -/
def omegaHat (α : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  (((1 - α) / 2 : ℝ) : ℂ) •
      (proj (Pi.single ((0 : Fin 2), (0 : Fin 2)) 1) +
        proj (Pi.single ((1 : Fin 2), (1 : Fin 2)) 1)) +
    (α : ℂ) • proj maxEntVec2

/-- p. 6: a local-unitary channel `X ↦ (U ⊗ V) X (U ⊗ V)†` on `ℂ^D ⊗ ℂ^D`. -/
def IsLocalUnitaryChannel {D : ℕ}
    (Λ : QAlgorithms.Superop (Fin D × Fin D) (Fin D × Fin D)) : Prop :=
  ∃ U ∈ Matrix.unitaryGroup (Fin D) ℂ, ∃ V ∈ Matrix.unitaryGroup (Fin D) ℂ,
    ∀ X, Λ X = (U ⊗ₖ V) * X * (U ⊗ₖ V)ᴴ

/-- p. 6: the twirl `τ(X) = ∫_G dg (U_g ⊗ U_g^*) X (U_g ⊗ U_g^*)†` over the torus `G` of
unitaries diagonal in the incoherent basis, written by its value: conjugation by
`U_g ⊗ U_g^*`, `U_g = diag(e^{iθ_i})`, multiplies the entry `⟨ij|X|kl⟩` by
`e^{i(θ_i − θ_j − θ_k + θ_l)}`, whose Haar average is `1` if `{i, l} = {j, k}` as multisets and
`0` otherwise. So `τ` keeps `⟨ii|X|kk⟩` (the maximally correlated block) and `⟨ij|X|ij⟩`, and
zeroes every other entry. -/
def twirl {D : ℕ} (X : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ) :
    Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ :=
  Matrix.of fun p q =>
    if (p.1 = p.2 ∧ q.1 = q.2) ∨ (p.1 = q.1 ∧ p.2 = q.2) then X p q else 0

/-- p. 6: the maximally correlated dephasing `Δ̂(X) = Σ_i |ii⟩⟨ii| X |ii⟩⟨ii|`. -/
def mcDephase {D : ℕ} (X : Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ) :
    Matrix (Fin D × Fin D) (Fin D × Fin D) ℂ :=
  Matrix.of fun p q => if p = q ∧ p.1 = p.2 then X p q else 0

/-- p. 6: the inner map `E` of an MCDC map `τ ∘ E ∘ τ`: CPTP, `E ∘ Δ̂ = Δ̂ ∘ E`, and
`E(|ij⟩⟨ij|) = |ij⟩⟨ij|` for every `i ≠ j`. -/
def IsMCDCCore {D : ℕ} (E : QAlgorithms.Superop (Fin D × Fin D) (Fin D × Fin D)) : Prop :=
  QAlgorithms.IsChannel E ∧ (∀ X, E (mcDephase X) = mcDephase (E X)) ∧
    ∀ i j : Fin D, i ≠ j →
      E (Matrix.single (i, j) (i, j) 1) = Matrix.single (i, j) (i, j) 1

/-- p. 6 ([22]): the maximally-correlated dephasing-covariant (MCDC) operations on
`ℂ^D ⊗ ℂ^D`: the local-unitary channels together with every map `τ ∘ E ∘ τ` with `E` as in
`IsMCDCCore` (the union of the two kinds, as printed). -/
def IsMCDC {D : ℕ} (Λ : QAlgorithms.Superop (Fin D × Fin D) (Fin D × Fin D)) : Prop :=
  IsLocalUnitaryChannel Λ ∨
    ∃ E : QAlgorithms.Superop (Fin D × Fin D) (Fin D × Fin D),
      IsMCDCCore E ∧ ∀ X, Λ X = twirl (E (twirl X))

end SchmidtNonAdd


