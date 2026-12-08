-- Prove2me | Definitions.hex_80.hex_88.Def_StreamDQI_Hermite
-- name    : StreamDQI_Hermite
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:37:10.599593+00:00
-- url     : https://prove2.me/theorems/808896e7-7671-5dc2-a14c-e92242d4c5f9
-- title:
--   Hermite OPI: Hasse jets, scores, α-approximate maximizers, the Hermite code, syndromes, block weight, list recovery, µ, ρ, κ(α), α⋆ and the Lemma D.1 score law
-- statement:
--   Let $q\ge3$ be prime, $\ell\ge1$, $n=q-1$, $\Sigma=\mathbb F_q^\ell$ and $K=\ell n/2$.
--
--   - **Hasse derivatives and jets** (p. 4): $f(X+T)=\sum_j f^{(j)}(X)T^j$; the length-$\ell$ jet is $J_\ell f(a)=(f^{(0)}(a),\dots,f^{(\ell-1)}(a))$ (Mathlib's `Polynomial.hasseDeriv`).
--   - **Polynomials of degree $<K$** are coefficient vectors $u\in\mathbb F_q^K$, $f_u=\sum_{r<K}u_rX^r$ (Definition 3.2).
--   - **Evaluation points** $a_i=i\in\mathbb F_q^\times$, $i\in[n]$; the Lean index $i\in\{0,\dots,n-1\}$ stands for the field element $i+1$.
--   - **Hermite code** $C_H=\{(J_\ell f(a_1),\dots,J_\ell f(a_n)):\deg f<K\}$; the syndrome $(G_He)_r=\sum_i\langle J_\ell(X^r)(a_i),e_i\rangle$ (rows $r=0,\dots,K-1$, $\langle x,y\rangle=\sum_jx_jy_j$); block weight $\mathrm{wt}(x)=|\{i:x_i\ne0\}|$.
--   - **List recovery** (p. 14): $L_\zeta(F)=\{c\in C:|\{i:c_i\in F_i\}|\ge\lceil\zeta n\rceil\}$; $C$ is $(\zeta,T,L)$-list-recoverable if $|L_\zeta(F)|\le L$ whenever $\sum_i|F_i|\le T$.
--   - **Instances** (Problems 1.3, 3.3): lists $S_i\subseteq\Sigma$ with $|S_i|=(q^\ell-1)/2$; $\mathrm{score}(u)=|\{i:J_\ell f_u(a_i)\in S_i\}|$, $\mathrm{OPT}=\max_u\mathrm{score}(u)$; $u$ is an **$\alpha$-approximate maximizer** if $\mathrm{score}(u)\ge\alpha\,\mathrm{score}(v)$ for every $v$.
--   - **The hard distribution $\mu$** (p. 25, p. 36): independent uniform lists of size $(|\Sigma|-1)/2$, i.e. the uniform distribution on instances; `muProb` is the probability of an event under $\mu$.
--   - $\rho=(1-q^{-\ell})/2$, $\kappa(\alpha)=(4\alpha-3)/(4\alpha-2)$, $\alpha_\star=(2+\sqrt3)/4$.
--   - **Lemma D.1 objects** (p. 44): for rows $J_0$ with prescribed jets $y$, `consistentPolys` are the $u$ whose jets match; $\pi(w)$ is the probability that a uniform such $u$ has score $w$ on the rows outside $J_0$; $\mu_N(w)=\binom Nw\rho^w(1-\rho)^{N-w}$.
--
--   **Formalization Note** $K$ is `ℓ * (q - 1) / 2`, exact for odd $q$. Instances are functions `Fin (q - 1) → Finset Σ` with the predicate `IsInstance`; the $\alpha$-approximation is stated against every $v$, so no maximum is needed.
-- source:
--   arXiv:2610.01902v2, Section 1.1 and Problem 1.3, p. 4; α⋆ and κ(α), p. 5; Section 3, Definition 3.2 and Problem 3.3, pp. 14-15; Section 6.1, p. 25; Lemma D.1, p. 44

import Mathlib

set_option autoImplicit false

open Polynomial

namespace StreamDQI

/-! Hermite OPI, Hasse jets, the Hermite code and list recovery
(arXiv:2610.01902v2, Section 1.1 pp. 4-5, Section 3 pp. 14-16, Appendix D p. 44). -/

/-- The jet alphabet `Σ = 𝔽_q^ℓ` (p. 4). -/
abbrev Sym (q ℓ : ℕ) : Type := Fin ℓ → ZMod q

/-- The degree bound `K = ℓ n / 2` with `n = q − 1` (Problem 1.3, p. 4). For an odd prime `q`
the division is exact. -/
def Kdim (q ℓ : ℕ) : ℕ := ℓ * (q - 1) / 2

/-- The evaluation points `a_i = i ∈ 𝔽_q^×` (Problem 1.3 identifies `𝔽_q^×` with `[n]`): the Lean
index `i : Fin (q - 1)` stands for the field element `i + 1`. -/
def evalPt (q : ℕ) (i : Fin (q - 1)) : ZMod q := ((i.val + 1 : ℕ) : ZMod q)

/-- The length-`ℓ` jet `J_ℓ f(a) = (f^{(0)}(a), …, f^{(ℓ−1)}(a))` with Hasse derivatives
`f(X + T) = ∑_j f^{(j)}(X) T^j` (p. 4); Mathlib's `Polynomial.hasseDeriv j f` is the coefficient of
`T^j` in `f(X + T)`. -/
noncomputable def jet {q : ℕ} (ℓ : ℕ) (f : (ZMod q)[X]) (a : ZMod q) : Sym q ℓ :=
  fun j => (hasseDeriv (j : ℕ) f).eval a

/-- The polynomial `f_u(X) = ∑_{r<K} u_r X^r` of a coefficient vector `u ∈ 𝔽_q^K`
(Definition 3.2, p. 15). -/
noncomputable def polyOf {q K : ℕ} (u : Fin K → ZMod q) : (ZMod q)[X] :=
  ∑ r : Fin K, C (u r) * X ^ (r : ℕ)

/-- The Hermite codeword `G_H^⊤ u = (J_ℓ f_u(a_1), …, J_ℓ f_u(a_n))` (Definition 3.2, p. 15),
for arbitrary evaluation points `a`. -/
noncomputable def codeword {q ℓ n K : ℕ} (a : Fin n → ZMod q) (u : Fin K → ZMod q) :
    Fin n → Sym q ℓ :=
  fun i => jet ℓ (polyOf u) (a i)

/-- The Hermite code `C_H = {(J_ℓ f(a_1), …, J_ℓ f(a_n)) : f ∈ P_K}` (Definition 3.2, p. 15). -/
noncomputable def hermiteCode {q ℓ n : ℕ} [Fact q.Prime] (K : ℕ) (a : Fin n → ZMod q) :
    Finset (Fin n → Sym q ℓ) := by
  classical
  exact Finset.univ.image (fun u : Fin K → ZMod q => (codeword (ℓ := ℓ) a u : Fin n → Sym q ℓ))

/-- The syndrome `G_H e ∈ 𝔽_q^K` (Section 3, p. 14, and Definition 3.2, p. 15): the `r`-th row of
`G_H` is the list of jets of `X^r` at `a_1, …, a_n` (rows indexed `r = 0, …, K − 1`), and
`(G_H e)_r = ∑_i ⟨J_ℓ(X^r)(a_i), e_i⟩` with `⟨x, y⟩ = ∑_j x_j y_j`. -/
noncomputable def GH {q ℓ n : ℕ} (K : ℕ) (a : Fin n → ZMod q) (e : Fin n → Sym q ℓ) :
    Fin K → ZMod q :=
  fun r => ∑ i : Fin n, ∑ j : Fin ℓ, (hasseDeriv (j : ℕ) (X ^ (r : ℕ) : (ZMod q)[X])).eval (a i) * e i j

/-- The block weight `wt(x) = |{i : x_i ≠ 0}|` (Section 3, p. 14). -/
noncomputable def blockWt {q ℓ n : ℕ} (x : Fin n → Sym q ℓ) : ℕ := by
  classical
  exact (Finset.univ.filter fun i => x i ≠ 0).card

/-- `L_ζ(F) = {c ∈ C : |{i : c_i ∈ F_i}| ≥ ⌈ζ n⌉}` (Section 3, p. 14). -/
noncomputable def Lzeta {q ℓ n : ℕ} [Fact q.Prime] (C : Finset (Fin n → Sym q ℓ)) (ζ : ℝ)
    (F : Fin n → Finset (Sym q ℓ)) : Finset (Fin n → Sym q ℓ) := by
  classical
  exact C.filter fun c => ⌈ζ * n⌉ ≤ (((Finset.univ.filter fun i => c i ∈ F i).card : ℕ) : ℤ)

/-- `C` is `(ζ, T, L)`-list-recoverable: `|L_ζ(F)| ≤ L` for every family `F_1, …, F_n ⊆ Σ` with
`∑_i |F_i| ≤ T` (Section 3, p. 14). -/
def IsListRecoverable {q ℓ n : ℕ} [Fact q.Prime] (C : Finset (Fin n → Sym q ℓ)) (ζ T : ℝ)
    (L : ℕ) : Prop :=
  ∀ F : Fin n → Finset (Sym q ℓ), (((∑ i, (F i).card : ℕ)) : ℝ) ≤ T → (Lzeta C ζ F).card ≤ L

/-- A Hermite OPI instance (Problems 1.3 and 3.3, pp. 4 and 15): lists `S_i ⊆ Σ`, one per
`i ∈ [n]`, each of size exactly `(|Σ| − 1)/2 = (q^ℓ − 1)/2`. -/
def IsInstance {q ℓ : ℕ} (S : Fin (q - 1) → Finset (Sym q ℓ)) : Prop :=
  ∀ i, (S i).card = (q ^ ℓ - 1) / 2

/-- `score(u) = |{i ∈ [n] : J_ℓ f_u(i) ∈ S_i}|` (Problems 1.3, 3.3), for a coefficient vector
`u ∈ 𝔽_q^K` (the polynomial `f_u` of degree `< K`). -/
noncomputable def score {q ℓ : ℕ} (S : Fin (q - 1) → Finset (Sym q ℓ))
    (u : Fin (Kdim q ℓ) → ZMod q) : ℕ := by
  classical
  exact (Finset.univ.filter fun i => codeword (ℓ := ℓ) (evalPt q) u i ∈ S i).card

/-- `OPT = max_u score(u)` (Problem 3.3, p. 15). -/
noncomputable def OPT {q ℓ : ℕ} [Fact q.Prime] (S : Fin (q - 1) → Finset (Sym q ℓ)) : ℕ :=
  Finset.univ.sup (score S)

/-- `u` is an `α`-approximate maximizer: `score(u) ≥ α · score(g)` for every `g` of degree less
than `K` (Problem 1.3, p. 4). -/
def IsApproxMax {q ℓ : ℕ} (α : ℝ) (S : Fin (q - 1) → Finset (Sym q ℓ))
    (u : Fin (Kdim q ℓ) → ZMod q) : Prop :=
  ∀ v : Fin (Kdim q ℓ) → ZMod q, α * (score S v : ℝ) ≤ (score S u : ℝ)

/-- The finite set of all HOPI instances (lists of size `(q^ℓ − 1)/2`). -/
noncomputable def instances (q ℓ : ℕ) [Fact q.Prime] : Finset (Fin (q - 1) → Finset (Sym q ℓ)) := by
  classical
  exact Finset.univ.filter fun S => IsInstance S

/-- Probability of an event under the hard input distribution `µ` (Section 6.1, p. 25;
Appendix B, p. 36): the lists `S_i` are independent and uniform among subsets of `Σ` of size
`(|Σ| − 1)/2`, i.e. `S` is uniform on `instances q ℓ`. -/
noncomputable def muProb (q ℓ : ℕ) [Fact q.Prime] (E : (Fin (q - 1) → Finset (Sym q ℓ)) → Prop) :
    ℝ := by
  classical
  exact (((instances q ℓ).filter E).card : ℝ) / ((instances q ℓ).card : ℝ)

/-- `ρ = |S_i|/|Σ| = (q^ℓ − 1)/(2 q^ℓ) = (1 − q^{−ℓ})/2` ((4.3), p. 17). -/
noncomputable def rhoL (q ℓ : ℕ) : ℝ := ((q : ℝ) ^ ℓ - 1) / (2 * (q : ℝ) ^ ℓ)

/-- `κ(α) = (4α − 3)/(4α − 2)` (p. 5). -/
noncomputable def kappa (α : ℝ) : ℝ := (4 * α - 3) / (4 * α - 2)

/-- `α⋆ = (2 + √3)/4` (p. 5). -/
noncomputable def alphaStar : ℝ := (2 + Real.sqrt 3) / 4

/-! Score distribution under prescribed jets (Appendix D, Lemma D.1, p. 44). -/

/-- Coefficient vectors `u ∈ 𝔽_q^K` whose polynomial has the prescribed jets `y_i` at the rows
`i ∈ J`. -/
noncomputable def consistentPolys {q ℓ : ℕ} [Fact q.Prime] (J : Finset (Fin (q - 1)))
    (y : Fin (q - 1) → Sym q ℓ) : Finset (Fin (Kdim q ℓ) → ZMod q) := by
  classical
  exact Finset.univ.filter fun u => ∀ i ∈ J, codeword (ℓ := ℓ) (evalPt q) u i = y i

/-- The score on the rows outside `J`. -/
noncomputable def restScore {q ℓ : ℕ} (S : Fin (q - 1) → Finset (Sym q ℓ)) (J : Finset (Fin (q - 1)))
    (u : Fin (Kdim q ℓ) → ZMod q) : ℕ := by
  classical
  exact (Finset.univ.filter fun i => i ∉ J ∧ codeword (ℓ := ℓ) (evalPt q) u i ∈ S i).card

/-- `π(w)`: the probability that a uniformly random polynomial of `P_K` with the prescribed jets
on `J` has score `w` on the remaining `N = n − |J|` rows (Lemma D.1, p. 44). -/
noncomputable def piDist {q ℓ : ℕ} [Fact q.Prime] (S : Fin (q - 1) → Finset (Sym q ℓ))
    (J : Finset (Fin (q - 1))) (y : Fin (q - 1) → Sym q ℓ) (w : ℕ) : ℝ := by
  classical
  exact (((consistentPolys J y).filter fun u => restScore S J u = w).card : ℝ) /
    ((consistentPolys J y).card : ℝ)

/-- The binomial probability `µ_N(w) = Pr[Bin(N, ρ) = w]`. -/
noncomputable def binomPMF (N : ℕ) (ρ : ℝ) (w : ℕ) : ℝ :=
  (N.choose w : ℝ) * ρ ^ w * (1 - ρ) ^ (N - w)

end StreamDQI


