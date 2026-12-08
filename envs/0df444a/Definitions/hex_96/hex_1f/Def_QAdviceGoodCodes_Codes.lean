-- Prove2me | Definitions.hex_96.hex_1f.Def_QAdviceGoodCodes_Codes
-- name    : QAdviceGoodCodes_Codes
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T04:56:23.808704+00:00
-- url     : https://prove2.me/theorems/961fc4e3-1901-5a70-90a7-48fbc73cfaa3
-- title:
--   Codes over $\Sigma=\mathbb F^s$: dual, Hamming distance, multiplicity, GM and formal-derivative codes, list recoverability, Hermite polynomials, the code family $C_\lambda$
-- statement:
--   Let $\mathbb F$ be a field and $\Sigma=\mathbb F^s$. Words of length $n$ are $c=(c_1,\dots,c_n)\in\Sigma^n$ with $c_i=((c_i)_1,\dots,(c_i)_s)$ (coordinates may be indexed by any finite set $\iota$).
--
--   - **Dual code** (Definition 4.11): $C^\perp=\{c'\in\Sigma^n:\sum_{i=1}^n\sum_{j=1}^s(c'_i)_j(c_i)_j=0\ \forall c\in C\}$.
--   - **Hamming weight** $\mathrm{hw}(x)$: the number of nonzero symbols of $x$; $C$ **has distance** $d$ if $\mathrm{hw}(c_1-c_2)\ge d$ for all distinct $c_1,c_2\in C$ ($d$ real).
--   - **Multiplicity code** (Definitions 4.12-4.13): for $\alpha_1,\dots,\alpha_n\in\mathbb F$ and $k$, $\mathrm{Mult}_{s,\mathbb F}(\alpha_1,\dots,\alpha_n;k)=\{((f^{(0)}(\alpha_i),\dots,f^{(s-1)}(\alpha_i)))_{i\in[n]}:\deg f<k\}$ with $f^{(j)}$ the $j$-th Hasse derivative; $\mathrm{Mult}_{s,\mathbb F,k}$ evaluates at every point of a finite field $\mathbb F$ (coordinates indexed by $\mathbb F$).
--   - **GM code** (Definition A.4): $\mathrm{GM}_{s,\mathbb F}(U_1,\dots,U_n;\alpha;k)=\{(U_1c_1,\dots,U_nc_n):c\in\mathrm{Mult}_{s,\mathbb F}(\alpha;k)\}$.
--   - **Formal-derivative code** (Corollary 4.17): $C'=\{((f^{[0]}(y),\dots,f^{[s-1]}(y)))_{y\in\mathbb F}:\deg f<k\}$, $f^{[j]}$ the $j$-th formal derivative.
--   - **List recoverability** (Definition 4.14): $C\subseteq A^\iota$ is $(\ell,L)$-list recoverable ($\ell,L\in\mathbb R$) if for all finite $S_i\subseteq A$ with $\frac1{|\iota|}\sum_i|S_i|\le\ell$, at most $L$ codewords have $c_i\in S_i$ for all $i$.
--   - **Hermite polynomials** (Lemma A.3): $\mu_i(X)=\prod_{i'\ne i}(X-\alpha_{i'})^s$ and $A_{i,j}(X)=\mu_i(X)(X-\alpha_i)^j\sum_{t=0}^{s-1-j}\eta_i^{(t)}(\alpha_i)(X-\alpha_i)^t$ for given $\eta_i$.
--   - **The code family** (Section 6): $q(\lambda)$ is the smallest prime larger than $\lambda^5$ (footnote 7); for a prime $q$, $\mathrm{Mult}_{\lambda,\mathbb F_q,\lambda^3}=\mathrm{Mult}_{\lambda,\mathbb F_q}(1,\dots,q;\lambda^3)\subseteq(\mathbb F_q^\lambda)^q$, coordinate $i\in\{0,\dots,q-1\}$ evaluating at $i+1\in\mathbb F_q$; $C_\lambda$ is this code for $q=q(\lambda)$.
--
--   **Formalization Note** Codes are sets of words; linearity, distinctness of the points and $0<k<sn$ are hypotheses of the theorems. Lists are finite sets, so the counted set is finite and `Set.ncard` is its size.
-- source:
--   arXiv:2602.09385v2, Definitions 4.11-4.14, pp. 10-11; Corollary 4.17, p. 11; Lemma A.3, p. 29; Definition A.4, p. 30; Section 6 and footnote 7, p. 20

import Mathlib

set_option autoImplicit false

open Polynomial

/-!
Codes over `Σ = F^s`, the dual code, Hamming weight and distance, Hasse and formal derivatives,
univariate multiplicity codes `Mult_{s,F}(α_1, …, α_n; k)`, the formal-derivative code `C′_λ`,
generalized multiplicity (GM) codes, list recoverability, the Hermite-interpolation polynomials
`μ_i`, `A_{i,j}` of Lemma A.3 and the code family `C_λ = Mult_{λ, F_q, λ³}` of Section 6
(Bostanci, Huang, Vaikuntanathan, *Separating Quantum and Classical Advice with Good Codes*,
arXiv:2602.09385v2, Definitions 4.11–4.14, pp. 10–11; Corollary 4.17, p. 11; Lemma A.3, p. 29;
Definition A.4, p. 30; Section 6 preamble and footnote 7, p. 20).
-/

namespace QAdviceGoodCodes

/-- A word of a code over the alphabet `Σ = F^s`, with coordinates indexed by `ι` (the paper's
`Σ^n` is `ι = Fin n`; `Mult_{s,F_q,k}` is indexed by the field itself or by `[q]`). The symbol at
coordinate `i` is `c i : Fin s → F`, so `(c_i)_j` is `c i j`. -/
abbrev Word (ι : Type) (s : ℕ) (F : Type) : Type := ι → Fin s → F

/-- The bilinear form `∑_i ∑_j (c′_i)_j · (c_i)_j` of Definition 4.11 (p. 10). -/
def wdot {ι : Type} [Fintype ι] {s : ℕ} {F : Type} [CommRing F] (c' c : Word ι s F) : F :=
  ∑ i, ∑ j, c' i j * c i j

/-- The **dual code** `C^⊥ = {c′ : ∑_i ∑_j (c′_i)_j (c_i)_j = 0 for all c ∈ C}`
(Definition 4.11, p. 10). -/
def dual {ι : Type} [Fintype ι] {s : ℕ} {F : Type} [CommRing F] (C : Set (Word ι s F)) :
    Set (Word ι s F) :=
  {c' | ∀ c ∈ C, wdot c' c = 0}

/-- The **Hamming weight** `hw(x)`: the number of nonzero symbols of `x` (Definition 4.11). -/
def hw {ι : Type} [Fintype ι] {s : ℕ} {F : Type} [Zero F] [DecidableEq F] (x : Word ι s F) : ℕ :=
  (Finset.univ.filter fun i => x i ≠ 0).card

/-- `C` **has distance** `d`: any two distinct codewords `c₁, c₂ ∈ C` satisfy
`hw(c₁ − c₂) ≥ d` (Definition 4.11; `d` is real since the paper uses `d = (k+1)/s`). -/
def HasDistance {ι : Type} [Fintype ι] {s : ℕ} {F : Type} [AddCommGroup F] [DecidableEq F]
    (C : Set (Word ι s F)) (d : ℝ) : Prop :=
  ∀ c₁ ∈ C, ∀ c₂ ∈ C, c₁ ≠ c₂ → d ≤ (hw (c₁ - c₂) : ℝ)

/-- The **multiplicity encoding** of a polynomial `f`: the codeword whose `i`-th symbol is
`(f^{(0)}(α_i), …, f^{(s−1)}(α_i))`, with `f^{(j)}` the `j`-th Hasse derivative
(Definitions 4.12–4.13, pp. 10–11; Mathlib's `Polynomial.hasseDeriv`). -/
noncomputable def multEnc {ι : Type} (s : ℕ) {F : Type} [Field F] (α : ι → F) (f : F[X]) :
    Word ι s F :=
  fun i j => (hasseDeriv (j : ℕ) f).eval (α i)

/-- The **univariate multiplicity code** `Mult_{s,F}(α_1, …, α_n; k)`: the multiplicity
encodings of all polynomials of degree `< k` (Definition 4.13, p. 11). The definition makes sense
for all `α`, `k`; the paper's standing hypotheses (`α` injective, `0 < k < sn`) are stated in the
theorems that use it. -/
def multCode {ι : Type} (s : ℕ) {F : Type} [Field F] (α : ι → F) (k : ℕ) : Set (Word ι s F) :=
  multEnc s α '' (degreeLT F k : Set F[X])

/-- `Mult_{s,F,k}`: the multiplicity code evaluated at every point of the finite field `F`
(Definition 4.13: `Mult_{s,F_q,k} := Mult_{s,F_q}(1, …, q; k)`; for prime `q` the points
`1, …, q` are all of `F_q`), with coordinates indexed by `F`. -/
def multCodeAll (s : ℕ) (F : Type) [Field F] (k : ℕ) : Set (Word F s F) :=
  multCode s (fun y : F => y) k

/-- The **generalized multiplicity code** `GM_{s,F}(U_1, …, U_n; α_1, …, α_n; k)
= {(U_1 c_1, …, U_n c_n) : c ∈ Mult_{s,F}(α_1, …, α_n; k)}` (Definition A.4, p. 30). -/
def gmCode {ι : Type} (s : ℕ) {F : Type} [Field F] (U : ι → Matrix (Fin s) (Fin s) F)
    (α : ι → F) (k : ℕ) : Set (Word ι s F) :=
  {c | ∃ c' ∈ multCode s α k, c = fun i => (U i).mulVec (c' i)}

/-- The encoding map of the **formal-derivative code** `C′_λ` of Corollary 4.17 (p. 11):
`Enc(f) = ((f^{[0]}(y), …, f^{[s−1]}(y)))_{y ∈ F}` with `f^{[j]}` the `j`-th formal derivative
(Definition 4.12; Mathlib's `Polynomial.derivative` iterated `j` times). -/
noncomputable def formalEnc (s : ℕ) {F : Type} [Field F] (f : F[X]) : Word F s F :=
  fun y j => (derivative^[(j : ℕ)] f).eval y

/-- The formal-derivative code `C′ = {Enc(f) : deg f < k}` over all points `y ∈ F`
(Corollary 4.17, p. 11). -/
def formalCode (s : ℕ) (F : Type) [Field F] (k : ℕ) : Set (Word F s F) :=
  formalEnc s '' (degreeLT F k : Set F[X])

/-- **List recoverability** (Definition 4.14, p. 11): `C ⊆ A^ι` is `(ℓ, L)`-list recoverable if for
all lists `S_i ⊆ A` with `(1/|ι|) ∑_i |S_i| ≤ ℓ`, at most `L` codewords `c ∈ C` have `c_i ∈ S_i`
for every `i`. The parameters `ℓ`, `L` are real numbers (the definition bounds an average).

**Formalization Note** The lists are finite sets; the counted set is finite because each
coordinate ranges over a finite list, so `Set.ncard` is its cardinality. -/
def IsListRecoverable {ι A : Type} [Fintype ι] (C : Set (ι → A)) (ℓ L : ℝ) : Prop :=
  ∀ S : ι → Finset A, (∑ i, ((S i).card : ℝ)) / (Fintype.card ι : ℝ) ≤ ℓ →
    (({c | c ∈ C ∧ ∀ i, c i ∈ S i} : Set (ι → A)).ncard : ℝ) ≤ L

/-- `μ_i(X) = ∏_{i′ ≠ i} (X − α_{i′})^s` (Lemma A.3, p. 29). -/
noncomputable def hermMu {n : ℕ} (s : ℕ) {F : Type} [Field F] (α : Fin n → F) (i : Fin n) : F[X] :=
  ∏ i' ∈ Finset.univ.erase i, (X - C (α i')) ^ s

/-- `A_{i,j}(X) = μ_i(X) (X − α_i)^j ∑_{t=0}^{s−1−j} η_i^{(t)}(α_i) (X − α_i)^t`
(Lemma A.3, p. 29), for given polynomials `η_i`. -/
noncomputable def hermA {n : ℕ} (s : ℕ) {F : Type} [Field F] (α : Fin n → F) (η : Fin n → F[X])
    (i : Fin n) (j : ℕ) : F[X] :=
  hermMu s α i * (X - C (α i)) ^ j *
    ∑ t ∈ Finset.range (s - j), C ((hasseDeriv t (η i)).eval (α i)) * (X - C (α i)) ^ t

/-- The prime `q(λ)` of Section 6: the smallest prime larger than `λ^5` (footnote 7, p. 20:
"To be concrete, we can take `q` to be the smallest prime larger than `λ^5`"). -/
def qOf (lam : ℕ) : ℕ := Nat.find (Nat.exists_infinite_primes (lam ^ 5 + 1))

theorem qOf_prime (lam : ℕ) : (qOf lam).Prime :=
  (Nat.find_spec (Nat.exists_infinite_primes (lam ^ 5 + 1))).2

instance qOf_fact (lam : ℕ) : Fact (qOf lam).Prime := ⟨qOf_prime lam⟩

/-- The evaluation points `1, …, q` of `Mult_{s,F_q,k} = Mult_{s,F_q}(1, …, q; k)` for a prime `q`:
coordinate `i ∈ Fin q` (the paper's `i + 1 ∈ [q]`) evaluates at `i + 1 ∈ F_q` (so the last
coordinate evaluates at `q = 0`). -/
def evalPts (q : ℕ) : Fin q → ZMod q := fun i => ((i : ℕ) + 1 : ℕ)

/-- The code `Mult_{λ, F_q, λ³} ⊆ Σ^q`, `Σ = F_q^λ`, for a prime `q` (Corollary 4.18, p. 12;
Section 6, p. 20: `C_λ := Mult_{s,F_q,k}` with `k = λ³`, `s = λ`), coordinates in the paper's
order `[q]`. -/
def multCodeQ (q lam : ℕ) [Fact q.Prime] : Set (Word (Fin q) lam (ZMod q)) :=
  multCode lam (evalPts q) (lam ^ 3)

/-- The code family `C_λ` fixed in Section 6 (p. 20) with `q = q(λ)` the smallest prime above
`λ^5` (footnote 7). -/
abbrev codeFam (lam : ℕ) : Set (Word (Fin (qOf lam)) lam (ZMod (qOf lam))) :=
  multCodeQ (qOf lam) lam

end QAdviceGoodCodes


