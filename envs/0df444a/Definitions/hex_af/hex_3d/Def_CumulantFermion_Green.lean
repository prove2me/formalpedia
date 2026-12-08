-- Prove2me | Definitions.hex_af.hex_3d.Def_CumulantFermion_Green
-- name    : CumulantFermion_Green
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T10:40:38.59964+00:00
-- url     : https://prove2.me/theorems/af3d762e-f20d-58bc-bc37-286e0b11dee1
-- title:
--   Green's function $g_\tau$ (Definition 2), $g_{0^-}$, the matrices $G$ (11) and $\hat G$ (corrected diagonal), summability (Definitions 4, 5), decay, and $M_{\tau,\tau^*}$
-- statement:
--   $g_\tau(a,b)=-\langle\psi_b^\dagger\psi_a(\tau)\rangle_0$ for $\tau<0$ and $\langle\psi_a(\tau)\psi_b^\dagger\rangle_0$ for $\tau\ge0$ (Definition 2), for every real $\tau$; $g_{0^-}(a,b)=-\langle\psi_b^\dagger\psi_a\rangle_0$; `greenMat` is the matrix formula $-1_{\tau<0}e^{-\tau h}(1+e^{\beta h})^{-1}+1_{\tau\ge0}e^{-\tau h}(1+e^{-\beta h})^{-1}$. For terms $P_1..P_s$, the rows of $G$ are the annihilation slots $(i,k)$ and its columns the creation slots $(j,l)$: $G_{(i,k),(j,l)}=g_{\tau_i-\tau_j}(P_i^-(k),P_j^+(l))$ (Eq. (11)–(12), diagonal blocks $G_0$); $\hat G$ equals $G$ off the diagonal blocks and has the diagonal blocks $g_{0^-}(P_i^-(k),P_i^+(l))$. $L_g$-summable: $\sum_b|g_\tau(a,b)|\le L_g$ for all $a$ and $\tau\in[-\beta,\beta]$. $L_V$-summable: $\sum_{P:\,x\in P^-}|v_P|\le L_V/2$ and $\sum_{P:\,y\in P^+}|v_P|\le L_V/2$ for all modes. $(K,\xi)$-decaying for a distance `dist`: $|g_\tau(a,b)|\le Ke^{-\mathrm{dist}(a,b)/\xi}$ for $\tau\in[-\beta,\beta]$. $M_{\tau,\tau^*}(P,P^*)=\sum_{k,l}\big(|g_{\tau-\tau^*}(P^-(k),P^{*+}(l))|+|g_{\tau^*-\tau}(P^{*-}(l),P^+(k))|\big)$.
--
--   **Formalization Note** $\hat G$ is the corrected matrix of Lemma 4.11 and Theorem 4.4 (see the declared corrections there). Determinants of matrices indexed by slots equal those of the block matrix (11), since rows and columns carry the same index set.
-- source:
--   Chen, Rouzé, Chen, Jiang, Scalet, Zhan, Chan, Ying, Tong, Convergence of the Cumulant Expansion and Polynomial-Time Algorithm for Weakly Interacting Fermions, arXiv:2512.12010v2, Definition 2, Eq. (11)–(12), Definition 4, Definition 5, pp. 12–14; p. 21

import Definitions.hex_4f.hex_a1.Def_CumulantFermion_Fock

set_option autoImplicit false

noncomputable section

open Matrix

namespace CumulantFermion

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω]

/-- The non-interacting (anti-symmetric) time-ordered Green's function of Definition 2:
`g_τ(a, b) = −⟨ψ_b† ψ_a(τ)⟩₀` for `τ < 0` and `g_τ(a, b) = ⟨ψ_a(τ) ψ_b†⟩₀` for `τ ≥ 0`, with
`ψ_a(τ) = e^{τH₀} ψ_a e^{−τH₀}` (arXiv:2512.12010v2, Definition 2, p. 12). Defined for every real `τ`. -/
def green (β : ℝ) (h : Matrix Ω Ω ℂ) (τ : ℝ) (a b : Ω) : ℂ :=
  if τ < 0 then -expect0 β h (cre b * heis h τ (ann a))
  else expect0 β h (heis h τ (ann a) * cre b)

/-- The equal-time limit from below `g_{0⁻}(a, b) = −⟨ψ_b† ψ_a⟩₀` of the Green's function (the `τ ↑ 0`
value of the `τ < 0` branch of Definition 2, arXiv:2512.12010v2, p. 12; by Eq. (77), p. 50, it equals
`−((1 + e^{βh})^{−1})_{ab}`). It is the entry of the diagonal blocks of the corrected Wick matrix
`Ĝ`. -/
def greenDiag (β : ℝ) (h : Matrix Ω Ω ℂ) (a b : Ω) : ℂ :=
  -expect0 β h (cre b * ann a)

/-- The matrix formula of Definition 2 / Lemma 4.10:
`g_τ = −1_{τ<0} e^{−τh} (1 + e^{βh})^{−1} + 1_{τ≥0} e^{−τh} (1 + e^{−βh})^{−1}`
(arXiv:2512.12010v2, Definition 2, p. 12; Lemma 4.10, p. 49). -/
def greenMat (β : ℝ) (h : Matrix Ω Ω ℂ) (τ : ℝ) : Matrix Ω Ω ℂ :=
  if τ < 0 then -(NormedSpace.exp (-(τ : ℂ) • h) * (1 + NormedSpace.exp ((β : ℂ) • h))⁻¹)
  else NormedSpace.exp (-(τ : ℂ) • h) * (1 + NormedSpace.exp (-(β : ℂ) • h))⁻¹

/-- The operator slots of a list of terms `P_1, …, P_s`: a slot `⟨i, k⟩` is the `k`-th annihilation
operator `P_i⁻(k)` (as a row index) or the `k`-th creation operator `P_i⁺(k)` (as a column index) of
the `i`-th term. These index the rows and columns of the block matrix (11). -/
abbrev Slot {s : ℕ} (Q : Fin s → Term Ω) := Σ i : Fin s, Fin (Q i).m

/-- The Green's function matrix `G({P_i, τ_i}_{i∈[s]})` of Eq. (11)–(12), as printed: block `(i, j)` has
entries `(G_{τ_i−τ_j}(P_i⁻, P_j⁺))_{kl} = g_{τ_i−τ_j}(P_i⁻(k), P_j⁺(l))`; the diagonal blocks are `G_0`
(arXiv:2512.12010v2, Eq. (11)–(12), p. 12). Rows and columns are indexed by slots, so its determinant
is the determinant of the block matrix (11) (a simultaneous permutation of rows and columns does not
change it). -/
def bigG (β : ℝ) (h : Matrix Ω Ω ℂ) {s : ℕ} (Q : Fin s → Term Ω) (τ : Fin s → ℝ) :
    Matrix (Slot Q) (Slot Q) ℂ :=
  fun x y => green β h (τ x.1 - τ y.1) ((Q x.1).minus x.2) ((Q y.1).plus y.2)

/-- The corrected Wick matrix `Ĝ({P_i, τ_i})`: the matrix (11) with each diagonal block `G_0(P_i⁻, P_i⁺)`
replaced by `G_{0⁻}(P_i⁻, P_i⁺)`, entries `g_{0⁻}(P_i⁻(k), P_i⁺(l)) = −⟨ψ†_{P_i⁺(l)} ψ_{P_i⁻(k)}⟩₀`.
Off-diagonal blocks are those of (11). (Correction of arXiv:2512.12010v2, Eq. (11), p. 12: inside the
normal-ordered `Ψ_{P_i}` every creation operator stands left of every annihilation operator, so the
same-time contraction is `−⟨ψ†ψ⟩₀`, not `g_0`.) -/
def bigGhat (β : ℝ) (h : Matrix Ω Ω ℂ) {s : ℕ} (Q : Fin s → Term Ω) (τ : Fin s → ℝ) :
    Matrix (Slot Q) (Slot Q) ℂ :=
  fun x y =>
    if x.1 = y.1 then greenDiag β h ((Q x.1).minus x.2) ((Q y.1).plus y.2)
    else green β h (τ x.1 - τ y.1) ((Q x.1).minus x.2) ((Q y.1).plus y.2)

/-- The Green's function is `L_g`-summable: `max_{τ∈[−β,β]} max_{a∈Ω} Σ_{b∈Ω} |g_τ(a, b)| ≤ L_g`
(arXiv:2512.12010v2, Definition 5, p. 14). -/
def IsLgSummable (β : ℝ) (h : Matrix Ω Ω ℂ) (Lg : ℝ) : Prop :=
  ∀ τ ∈ Set.Icc (-β) β, ∀ a : Ω, ∑ b, ‖green β h τ a b‖ ≤ Lg

/-- The potential `V = Σ_p v_p Ψ_{P_p}` is `L_V`-summable:
`max_{x∈Ω} Σ_{P ∈ 𝒫, P⁻ ∋ x} |v_P| ≤ L_V/2` and `max_{y∈Ω} Σ_{P ∈ 𝒫, P⁺ ∋ y} |v_P| ≤ L_V/2`
(arXiv:2512.12010v2, Definition 4.2, p. 13). -/
def IsLVSummable {ι : Type} [Fintype ι] (P : ι → Term Ω) (v : ι → ℂ) (LV : ℝ) : Prop :=
  (∀ x : Ω, ∑ p ∈ Finset.univ.filter (fun p => ∃ k, (P p).minus k = x), ‖v p‖ ≤ LV / 2) ∧
    (∀ y : Ω, ∑ p ∈ Finset.univ.filter (fun p => ∃ k, (P p).plus k = y), ‖v p‖ ≤ LV / 2)

/-- The Green's function is `(K, ξ)`-exponentially decaying with respect to a distance `dist` on the
modes: `max_{τ∈[−β,β]} |g_τ(a, b)| ≤ K e^{−dist(a,b)/ξ}` for all `a, b`
(arXiv:2512.12010v2, Definition 5, p. 14). -/
def IsDecaying (β : ℝ) (h : Matrix Ω Ω ℂ) (dist : Ω → Ω → ℝ) (K ξ : ℝ) : Prop :=
  ∀ τ ∈ Set.Icc (-β) β, ∀ a b : Ω, ‖green β h τ a b‖ ≤ K * Real.exp (-dist a b / ξ)

/-- The total edge amplitude
`M_{τ,τ*}(P, P*) = Σ_{k ≤ m_P} Σ_{l ≤ m_{P*}} (|g_{τ−τ*}(P⁻(k), P*⁺(l))| + |g_{τ*−τ}(P*⁻(l), P⁺(k))|)`
(arXiv:2512.12010v2, p. 21). -/
def Mamp (β : ℝ) (h : Matrix Ω Ω ℂ) (τ τs : ℝ) (P Ps : Term Ω) : ℝ :=
  ∑ k : Fin P.m, ∑ l : Fin Ps.m,
    (‖green β h (τ - τs) (P.minus k) (Ps.plus l)‖ + ‖green β h (τs - τ) (Ps.minus l) (P.plus k)‖)

end CumulantFermion


