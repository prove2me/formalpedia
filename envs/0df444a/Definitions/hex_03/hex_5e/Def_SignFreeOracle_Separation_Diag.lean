-- Prove2me | Definitions.hex_03.hex_5e.Def_SignFreeOracle_Separation_Diag
-- name    : SignFreeOracle_Separation_Diag
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T01:57:22.295119+00:00
-- url     : https://prove2.me/theorems/035edf95-858c-46de-9ad7-aed453f4039e
-- title:
--   Joined walk-step/simulation oracle and the separating graph language
-- statement:
--   This module fixes the oracle used to prove the relativized separation $\mathrm{MA}^O\subsetneq\mathrm{StoqMA}^O$ (Theorem 1.1 of the source), together with the separating promise problem.
--
--   1. **Enumeration.** OTMs, polynomials over $\mathbb N$ and hence MA verifiers form a countable set; $\mathtt{maEnum}:\mathbb N\to\mathrm{MAVerifier}$ is a fixed surjection.
--
--   2. **Graph blocks.** For a graph $G$ on $2^m$ labels with labelling $\pi$, let $N(x)_i$ be the $i$-th neighbour of the vertex labelled $x$ in increasing label order ($x$ itself if there is none). The walk step is
--   $$U(x,i)=\begin{cases}(y,\ i_{y\to x},\ \text{no flag}) & y=N(x)_i\ne x,\\ (x,\ i,\ \text{flag}) & N(x)_i=x,\end{cases}$$
--   where $i_{y\to x}$ is the position of $x$ in the sorted neighbour list of $y$. A graph-block address is $1^m0\,1^e0\,\langle x\rangle_m\langle i\rangle_e\,1^j0$ (label in $m$ bits and position in $e$ bits, least significant bit first); it returns bit $j$ of the concatenation $\langle y\rangle_m\langle i'\rangle_e\,\mathrm{flag}$ of the walk step. Each such query is answered with at most $1+\deg(y)$ adjacency-list queries.
--
--   3. **Simulation block.** An address $0\,1^i0\,1^k0\,x\,w\,r\,\mathrm{pad}$ with $|x|=k$, $|w|$ and $|r|$ the witness and random lengths of $V=\mathtt{maEnum}(i)$ at $k$, and $|\mathrm{pad}|\ge T^2$ for the clock $T$ of $V$ at $k$, returns whether $V$'s machine accepts $\mathrm{tup}[x,w,r]$ within $T$ steps relative to the oracle itself. Since a $T$-step run only queries strings of length at most $T+1$, this is a well-founded recursion on the query length; the padding makes every nested simulation polynomially cheap.
--
--   4. **The joined oracle** $\mathtt{joinedOracle}(G_\bullet,\pi_\bullet)$ dispatches on the leading unary tag: tag $0$ is the simulation block and tag $m\ge1$ is the graph block of $(G_m,\pi_m)$.
--
--   5. **The promise problem** $\mathtt{graphLang}(G_\bullet)$: an input of length $n\ge1024$ with $m=15n^3\lfloor\log_2 n\rfloor^2$, $e=\lfloor\log_2n\rfloor+1$ and $\Delta(G_m)\le 2^e$ is a YES instance if $\lambda_{\max}(G_m)\ge n$ and a NO instance if $\lambda_{\max}(G_m)\le4\sqrt n$. For $n=4^j$ these parameters are $m=\mathrm{bits}(n)=15n^3\log_2^2n$ and $2^e=2n$.
--
--   **Formalization Note** The simulation block replaces a generic reversible simulation of Turing machines in the proof of $\mathrm{MA}^O\subseteq\mathrm{StoqMA}^O$; the graph blocks give the Hadamard-test verifier a reversible walk step.
-- source:
--   Hamoudi-Le Borgne-Teganahally Sridhara, Quantum Advantage with Sign-Free Proofs (arXiv 2601), Sec. 3.1-3.2 (graph oracle, Hadamard test) and Sec. 5 (diagonalization over MA verifiers, proof of Theorem 1.1)

import Definitions.hex_94.hex_2d.Def_SignFreeOracle_Separation_MA
import Definitions.hex_71.hex_0e.Def_SignFreeOracle_Separation_Encoding

set_option autoImplicit false

namespace SignFreeOracle.Separation.Diag

open QAlgorithms.Complexity QAdvFew.PoQOracle SignFreeOracle.Separation

instance : Countable OTM := by
  have : Function.Injective (fun M : OTM => (⟨(M.k, M.g), M.δ⟩ :
      Σ p : ℕ × ℕ, Fin (p.1 + 6) → Fin (p.2 + 3) → Fin (p.2 + 3) →
        Fin (p.1 + 6) × Fin (p.2 + 3) × Fin 3 × Fin (p.2 + 3) × Fin 3)) := by
    intro M N h
    cases M; cases N
    simp only [Sigma.mk.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, rfl⟩, h⟩ := h
    simp only [heq_eq_eq] at h
    subst h; rfl
  exact this.countable

instance : Countable (Polynomial ℕ) := by
  have : Function.Injective (fun p : Polynomial ℕ =>
      (List.range (p.natDegree + 1)).map p.coeff) := by
    intro p q h
    have hl := congrArg List.length h
    simp only [List.length_map, List.length_range, Nat.add_right_cancel_iff] at hl
    ext i
    by_cases hi : i ≤ p.natDegree
    · have := congrArg (fun l => l.getD i 0) h
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega : i < p.natDegree + 1),
        List.getElem?_range (by omega : i < q.natDegree + 1), Option.map_some, Option.getD_some] at this
      exact this
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
  exact this.countable

instance : Countable MAVerifier := by
  have : Function.Injective (fun V : MAVerifier =>
      (V.machine, V.witnessLength, V.randomLength, V.clock)) := by
    intro V W h
    cases V; cases W
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h; rfl
  exact this.countable

instance : Nonempty MAVerifier := ⟨⟨⟨0, 0, fun _ _ _ => (0, 0, 0, 0, 0)⟩, 0, 0, 0⟩⟩

/-- A fixed enumeration of all MA verifiers. -/
noncomputable def maEnum : ℕ → MAVerifier := Classical.choose (exists_surjective_nat MAVerifier)

theorem maEnum_surjective : Function.Surjective maEnum :=
  Classical.choose_spec (exists_surjective_nat MAVerifier)

/-- The sorted adjacency list of the vertex labelled `y`. -/
noncomputable def neighborList {m : ℕ} (G : SimpleGraph (Fin (2 ^ m)))
    (π : Equiv.Perm (Fin (2 ^ m))) (y : Fin (2 ^ m)) : List (Fin (2 ^ m)) := by
  classical
  exact (Finset.univ.filter fun z => G.Adj (π.symm y) (π.symm z)).sort (· ≤ ·)

/-- The involution `U(x,i) = (y, i_{y→x})` of the Hadamard-test walk on labelled positions.
A missing neighbour fixes the position and raises the flag. -/
noncomputable def walkStep {m : ℕ} (G : SimpleGraph (Fin (2 ^ m)))
    (π : Equiv.Perm (Fin (2 ^ m))) (x : Fin (2 ^ m)) (i : ℕ) : Fin (2 ^ m) × ℕ × Bool :=
  let y := graphQuery G π x i
  if y = x then (x, i, true) else (y, (neighborList G π y).idxOf x, false)

/-- A graph block with label length `m`. Address after the `codeNat m` tag:
`codeNat e`, an `m`-bit label, an `e`-bit position (least significant bit first),
and `codeNat j` selecting the output bit `j` of `walkStep`. -/
noncomputable def graphAnswer (m : ℕ) (G : SimpleGraph (Fin (2 ^ m)))
    (π : Equiv.Perm (Fin (2 ^ m))) (rest : Str) : Bool :=
  match parseNat rest with
  | none => false
  | some (e, rest1) =>
    if m + e ≤ rest1.length then
      match parseNat (rest1.drop (m + e)) with
      | none => false
      | some (j, tail) =>
        if tail = [] then
          let r := walkStep G π (labelOfBits m (rest1.take m)) (labelValue ((rest1.drop m).take e))
          if j < m then r.1.val.testBit j
          else if j < m + e then r.2.1.testBit (j - m)
          else if j = m + e then r.2.2 else false
        else false
    else false

/-- A simulation block (after the `codeNat 0` tag): `codeNat i`, `codeNat k`, then an input
of length `k`, a witness and a random string of the lengths prescribed by verifier `maEnum i`,
and a padding of length at least the square of its clock. The answer is the verifier's
decision, computed with the oracle `O'`. -/
noncomputable def simAnswer (O' : Oracle) (rest : Str) : Bool :=
  match parseNat rest with
  | none => false
  | some (i, rest1) =>
    match parseNat rest1 with
    | none => false
    | some (k, rest2) =>
      let V := maEnum i
      let wl := V.witnessLength.eval k
      let rl := V.randomLength.eval k
      let T := V.clock.eval k
      if k + wl + rl + T ^ 2 ≤ rest2.length then
        decide (V.machine.result O'
          (tup [rest2.take k, (rest2.drop k).take wl, (rest2.drop (k + wl)).take rl]) T = some true)
      else false

/-- The joined oracle: label length `0` is the simulation block (defined by well-founded
recursion on the query length), and label length `m+1` is the graph block `(Gs (m+1), πs (m+1))`. -/
noncomputable def joinedOracle (Gs : (m : ℕ) → SimpleGraph (Fin (2 ^ m)))
    (πs : (m : ℕ) → Equiv.Perm (Fin (2 ^ m))) : Oracle :=
  (measure List.length).wf.fix (fun s rec =>
    match parseNat s with
    | none => false
    | some (0, rest) => simAnswer (fun s' => if h : s'.length < s.length then rec s' h else false) rest
    | some (m + 1, rest) => graphAnswer (m + 1) (Gs (m + 1)) (πs (m + 1)) rest)

/-- Label length used by the verifier for input length `k`; equals `bits k` at `k = 4^j`. -/
def mOf (k : ℕ) : ℕ := 15 * k ^ 3 * (Nat.log 2 k) ^ 2

/-- Number of position bits used by the verifier for input length `k`; `2^(eOf k) ∈ (k, 2k]`. -/
def eOf (k : ℕ) : ℕ := Nat.log 2 k + 1

/-- The separating promise problem: inputs of length `n ≥ 1024`, whose graph block has degree at
most `2^(eOf n)` and Perron eigenvalue at least `n` (YES) or at most `4√n` (NO). -/
noncomputable def graphLang (Gs : (m : ℕ) → SimpleGraph (Fin (2 ^ m))) : PromiseProblem where
  yes := {x | 1024 ≤ x.length ∧ maxDegree (Gs (mOf x.length)) ≤ 2 ^ eOf x.length ∧
    (x.length : ℝ) ≤ perron (Gs (mOf x.length))}
  no := {x | 1024 ≤ x.length ∧ maxDegree (Gs (mOf x.length)) ≤ 2 ^ eOf x.length ∧
    perron (Gs (mOf x.length)) ≤ 4 * Real.sqrt x.length}
  disjoint := by
    rw [Set.disjoint_left]
    rintro x ⟨h1, -, h2⟩ ⟨-, -, h3⟩
    have hn : (1024 : ℝ) ≤ x.length := by exact_mod_cast h1
    have hs : Real.sqrt x.length ≤ (x.length : ℝ) / 32 := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith
    linarith

end SignFreeOracle.Separation.Diag


