-- Prove2me | Definitions.hex_26.hex_3e.Def_KeychainProblem_OrderSelection
-- name    : KeychainProblem_OrderSelection
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T21:44:02.500247+00:00
-- url     : https://prove2.me/theorems/263e48ae-3c6d-5bc2-a544-124aa3863b90
-- title:
--   Keychain Order Selection, DFBP, full upper triangles and the decision languages
-- statement:
--   **Keychain Order Selection**: keys $[n]$, nonempty keychains $C_1,\dots,C_m$, prior $p\in\Delta[n]$. At each round the locksmith picks an unused keychain and a key on it.
--
--   1. A (adaptive, randomized) policy maps histories to distributions over (keychain, key). It is valid if, while rounds remain, it picks an unused keychain and a key on it. $r(\pi)$ is the expected number of rounds with $k_t=k^*$, and $\mathrm{OPT}$ is the supremum over valid policies.
--   2. A non-adaptive policy $(\kappa,\sigma)$ consists of an order of the keychains and a partial key selection $\kappa$. `orderExec` executes it: play the identified correct key when it is on the keychain, otherwise $\kappa(C)$ if it lies on $C$, otherwise some key of $C$.
--   3. The adjacency matrix is $A_{i,j}=\mathbf 1\{i\in C_j\}$. $A$ is **permute-equivalent to a matrix with a full upper triangle** if $A_{\rho(i),\gamma(j)}=1$ for all $i\le j$, for some permutations $\rho,\gamma$.
--   4. **DFBP** (Definition 6): an $n\times n$ edge matrix is YES iff permutations $\sigma_L,\sigma_R$ exist with $\sigma_L(l)\le\sigma_R(r)$ on every edge.
--   5. Languages: `dfbpLang`, `futLang` (permute-equivalent to a full upper triangle), and `kosUniformLang`: instances with $N$ keys, $N$ nonempty keychains and uniform prior that admit a policy of reward $\ge(N+1)/2$.
-- source:
--   Deo-Campo Vuong, Kleinberg, Prasad, Xiao and Xu, The Keychain Problem, arXiv:2509.06187v2, Section 4 (pp. 16–17), Definition 6 (p. 17), Appendix F.1.1 (pp. 41–42), Appendix F.2 (p. 44)

import Mathlib
import Definitions.hex_74.hex_09.Def_KeychainProblem_Complexity

namespace KeychainProblem

/-!
# Keychain Order Selection, Downwards-Facing Bipartite Permutation, full upper triangles

Deo-Campo Vuong, Kleinberg, Prasad, Xiao and Xu, *The Keychain Problem*, arXiv:2509.06187v2,
Section 4 (pp. 16–17), Definition 6 (p. 17), Appendix F.1.1 (pp. 41–42), Appendix F.2 (p. 44).

Keychain Order Selection (KOS): keys `[n]`, keychains `C_1, …, C_m ∈ 2^[n] \ {∅}`, a prior
`p ∈ Δ[n]` of the single correct key. At each of the `m` rounds the locksmith chooses a
keychain not chosen before and a key `k_t` on it, observes whether `k_t` is correct and earns
`1{k_t = k*}`. The order may be chosen adaptively.

**Formalization Note.**
* Keys `Fin n`, keychains `Fin m → Finset (Fin n)`. A (possibly randomized, adaptive) policy
  maps the history (keychain index, key, feedback) to a distribution over `Option (Fin m ×
  Fin n)`; it is valid if, while rounds remain (history shorter than `m`), it chooses only an
  unused keychain and a key on it (`none` is never chosen then). `kosReward C p π` is the
  expected number of rounds with `k_t = k*`, `kosOPT` its supremum over valid policies (bounded by
  `m`; nonempty when every keychain is nonempty).
* A non-adaptive policy `(κ, σ)` of Appendix F.2: an order `ord : Equiv.Perm (Fin m)` (round
  `r` plays keychain `ord r`; the paper's `σ = ord⁻¹`) and a partial key selection
  `κ : Fin m → Option (Fin n)` (keys never played earn nothing, footnote 9). `orderExec`
  executes it: the identified correct key is played when it is on the keychain; otherwise
  `κ(C)` if it is a key of `C`, otherwise some key of `C` (its least element).
* The adjacency matrix of a KOS instance with `n = m` is `A_{i,j} = 1{key i ∈ C_j}`; `A` is
  permute-equivalent to `B` when `B_{i,j} = A_{ρ(i), γ(j)}` for permutations `ρ, γ`
  (`B = Π_R A Π_C`); `B` has a full upper triangle when `B_{i,j} = 1` for all `i ≤ j`.
* DFBP (Definition 6): a balanced bipartite graph with left and right nodes `Fin n` and edges
  `L → R` given by a Boolean matrix; YES iff orderings `σ_L, σ_R` (permutations of `Fin n`)
  exist with `σ_L(l) ≤ σ_R(r)` for every edge `(l, r)` (no edge points upwards).
* Languages over `{0,1}` (codes as in `Code.enc`, sizes in unary): `dfbpLang` (YES instances
  of DFBP), `kosUniformLang` (KOS instances with `N` keys, `N` nonempty keychains and the
  uniform prior `1/N` that admit a valid policy of reward at least `(N + 1)/2`; the decision
  version of the subclass in Theorem 3), `futLang` (square Boolean matrices permute-equivalent
  to a matrix with a full upper triangle).
-/

/-- A KOS history: (keychain index, key tested, feedback) per round. -/
abbrev OHist (n m : ℕ) : Type := List (Fin m × Fin n × Bool)

/-- A (possibly randomized, adaptive) KOS policy. -/
abbrev OPolicy (n m : ℕ) : Type := OHist n m → PMF (Option (Fin m × Fin n))

/-- Validity: while rounds remain, choose an unused keychain and a key on it. -/
def OPolicy.Valid {n m : ℕ} (C : Fin m → Finset (Fin n)) (π : OPolicy n m) : Prop :=
  ∀ h : OHist n m, h.length < m → ∀ a, π h a ≠ 0 →
    ∃ j k, a = some (j, k) ∧ j ∉ h.map (fun e => e.1) ∧ k ∈ C j

/-- Expected number of successes in the next `r` rounds from history `h` when the correct key is
`ks`. -/
noncomputable def kosRun {n m : ℕ} (π : OPolicy n m) (ks : Fin n) : ℕ → OHist n m → ℝ
  | 0, _ => 0
  | r + 1, h =>
      ∑ a : Option (Fin m × Fin n), (π h a).toReal *
        (match a with
          | some jk => (if jk.2 = ks then 1 else 0) +
              kosRun π ks r (h ++ [(jk.1, jk.2, decide (jk.2 = ks))])
          | none => 0)

/-- Expected reward `r(π) = E_{k* ∼ p, π}[Σ_{t=1}^m 1{k_t = k*}]`. -/
noncomputable def kosReward {n m : ℕ} (p : Fin n → ℝ) (π : OPolicy n m) : ℝ :=
  ∑ k, p k * kosRun π k m []

/-- The Bayes optimal reward over all valid (adaptive, randomized) policies. -/
noncomputable def kosOPT {n m : ℕ} (C : Fin m → Finset (Fin n)) (p : Fin n → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ π : OPolicy n m, π.Valid C ∧ kosReward p π = r}

/-- The uniform prior on `Fin n`. -/
noncomputable def uniformPrior (n : ℕ) : Fin n → ℝ :=
  fun _ => 1 / (n : ℝ)

/-- The adjacency matrix `A_{i,j} = 1{key i ∈ C_j}`. -/
def adjMatrix {n m : ℕ} (C : Fin m → Finset (Fin n)) : Fin n → Fin m → Bool :=
  fun i j => decide (i ∈ C j)

/-- `A` is permute-equivalent to a matrix with a full upper triangle. -/
def PermEquivFullUpper {n : ℕ} (A : Fin n → Fin n → Bool) : Prop :=
  ∃ ρ γ : Equiv.Perm (Fin n), ∀ i j : Fin n, i ≤ j → A (ρ i) (γ j) = true

/-- Execution of a non-adaptive policy `(κ, σ)` given by the order `ord` and the partial key
selection `κ`. -/
noncomputable def orderExec {n m : ℕ} (C : Fin m → Finset (Fin n)) (ord : Equiv.Perm (Fin m))
    (κ : Fin m → Option (Fin n)) : OPolicy n m :=
  fun h =>
    if hr : h.length < m then
      let j := ord ⟨h.length, hr⟩
      if hf : ∃ e ∈ h, e.2.2 = true ∧ e.2.1 ∈ C j then
        PMF.pure (some (j, (Classical.choose hf).2.1))
      else
        match κ j with
        | some k => if k ∈ C j then PMF.pure (some (j, k))
            else if hne : (C j).Nonempty then PMF.pure (some (j, (C j).min' hne))
            else PMF.pure none
        | none => if hne : (C j).Nonempty then PMF.pure (some (j, (C j).min' hne))
            else PMF.pure none
    else PMF.pure none

/-- An explicitly given KOS instance (rational prior). -/
structure KOSInstQ where
  n : ℕ
  m : ℕ
  C : Fin m → Finset (Fin n)
  p : Fin n → ℚ

namespace KOSInstQ

/-- The prior as a real vector. -/
def prior (I : KOSInstQ) : Fin I.n → ℝ :=
  fun k => (I.p k : ℝ)

/-- Validity: nonempty keychains, `p ∈ Δ[n]`. -/
def Valid (I : KOSInstQ) : Prop :=
  (∀ j, (I.C j).Nonempty) ∧ (∀ k, 0 ≤ I.p k) ∧ ∑ k, I.p k = 1

/-- Code of the instance. -/
def code (I : KOSInstQ) : Code :=
  .list [unary I.n, unary I.m, .list (List.ofFn (fun j => setCode (I.C j))), ratVecCode I.p]

end KOSInstQ

/-- Code of a non-adaptive policy `(ord, κ)`. -/
def orderPolicyCode {n m : ℕ} (ord : Equiv.Perm (Fin m)) (κ : Fin m → Option (Fin n)) : Code :=
  .list [.list (List.ofFn (fun r => Code.nat (ord r).val)),
    .list (List.ofFn (fun j => optCode (κ j)))]

/-- Definition 6 (DFBP), YES instances: orderings with no edge pointing upwards. -/
def DFBPYes {n : ℕ} (M : Fin n → Fin n → Bool) : Prop :=
  ∃ σL σR : Equiv.Perm (Fin n), ∀ l r, M l r = true → σL l ≤ σR r

/-- Code of a square Boolean matrix (`n` in unary). -/
def sqMatCode {n : ℕ} (M : Fin n → Fin n → Bool) : Code :=
  .list [unary n, boolMatCode M]

/-- The language DFBP. -/
def dfbpLang : Set (List Bool) :=
  {x | ∃ (n : ℕ) (M : Fin n → Fin n → Bool), x = (sqMatCode M).enc ∧ DFBPYes M}

/-- The language of square Boolean matrices permute-equivalent to a full-upper-triangle
matrix. -/
def futLang : Set (List Bool) :=
  {x | ∃ (n : ℕ) (A : Fin n → Fin n → Bool), x = (sqMatCode A).enc ∧ PermEquivFullUpper A}

/-- The decision version of KOS with `N` keys, `N` nonempty keychains and the uniform prior:
some valid policy earns at least `(N + 1)/2`. -/
def kosUniformLang : Set (List Bool) :=
  {x | ∃ (N : ℕ) (C : Fin N → Finset (Fin N)),
    x = (KOSInstQ.code ⟨N, N, C, fun _ => 1 / (N : ℚ)⟩).enc ∧ 0 < N ∧ (∀ j, (C j).Nonempty) ∧
      ∃ π : OPolicy N N, π.Valid C ∧ ((N : ℝ) + 1) / 2 ≤ kosReward (uniformPrior N) π}

end KeychainProblem


