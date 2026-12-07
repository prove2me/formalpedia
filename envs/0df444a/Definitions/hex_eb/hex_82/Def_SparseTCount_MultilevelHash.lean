-- Prove2me | Definitions.hex_eb.hex_82.Def_SparseTCount_MultilevelHash
-- name    : SparseTCount_MultilevelHash
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:30:15.730488+00:00
-- url     : https://prove2.me/theorems/eb825b2a-d0f9-54ce-8370-1a54ebda7f70
-- title:
--   Multilevel hashing: Algorithms 3.1–3.2 on basis states and the randomized selection of the hashes
-- statement:
--   Let $S\subseteq\{0,1\}^n$ and let $h_0,\dots,h_{L-1}$ be linear maps $h_i:\mathbb F_2^n\to\mathbb F_2^{m_i}$.
--
--   1. **Levels** (p. 17). $S_0=S$ and $S_{i+1}=\{x\in S_i:\exists y\in S_i\setminus\{x\},\ h_i(x)=h_i(y)\}$, the elements of $S_i$ in non-singleton buckets.
--   2. **Level tables** (p. 16). $D_i(u)=(c_i(u),d_i(u))$ with $c_i(u)=1$ iff the bucket $S_i\cap h_i^{-1}(u)$ has exactly one element $y$, and then $d_i(u)=d_y$; otherwise $D_i(u)=(0,0^m)$.
--   3. **Algorithm 3.1** (level $i$) acts on basis states of the registers $I,O,T,A_0,\dots,A_L,C_i,H_i$ by four XOR updates: $H_i\mathrel{\oplus}=h_i(I)$; the dense QROM for $\tilde D_i(a,u)=a\cdot D_i(u)$ with address $(A_i,H_i)$ and targets $(C_i,T)$; $A_{i+1}\mathrel{\oplus}=A_i\oplus C_i$; $H_i\mathrel{\oplus}=h_i(I)$.
--   4. **Algorithm 3.2** runs levels $0,\dots,L-1$, copies $T$ into $O$ ($O\mathrel{\oplus}=T$), and runs the levels $L-1,\dots,0$ in reverse. Its input on address $x$ is $|x\rangle_I|0^m\rangle_O|0^m\rangle_T|1\rangle_{A_0}$ with every other register zero.
--   5. **Randomized selection** (pp. 17–18, 19–21). At each level, up to $K$ independent uniformly random linear (Theorem 3.1) or full-rank (Theorem 3.2) hashes with $m_i=\lceil\log_2(2s_i)\rceil$ (resp. $\min\{n,\lceil\log_2(2s_i)\rceil\}$) output bits are sampled, and the first one with $|S_{i+1}|\le 3|S_i|/4$ is kept. Checking one sample on $S_i$ costs $|S_i|\cdot n\cdot m_i$ elementary bit operations. The run fails if some level finds no good sample or if the level budget runs out before the unresolved set is empty.
--
--   Proposition 3.3 and the preprocessing clauses of Theorems 3.1 and 3.2 are stated in these terms.
--
--   **Formalization Note** The algorithms are modelled by their exact action on classical register contents; every step is an XOR update, hence reversible, so this action determines the unitary. Each level has its own hash register as in Algorithm 3.2's register list. The $j$-th sampled hash at a level is the first $m_i$ rows of a uniformly random (full-rank) matrix, which is a uniformly random (full-rank) linear map.
-- source:
--   Li, Ou, Wang, Yao, Yuan, Zhang, Optimal T Counts under Sparsity: from QROM to State Preparation and Block Encoding, arXiv:2607.28260v2, Section 3.1 (pp. 16–18), Algorithms 3.1 and 3.2 (p. 17), Section 3.2 (pp. 19–21)

import Mathlib
import Definitions.hex_c9.hex_a2.Def_SparseTCount_QROM

namespace SparseTCount

open QAlgorithms

/-!
# Multilevel hashing (arXiv:2607.28260v2, §3.1, pp. 16–18, Algorithms 3.1 and 3.2; §3.2, pp. 19–21)

Linear hashes `h_i : 𝔽₂^n → 𝔽₂^{m_i}` split the unresolved support `S_i` into buckets; the elements
in singleton buckets are resolved at level `i` and the others form `S_{i+1}`. Algorithms 3.1–3.2
act on computational-basis states by reversible XOR updates of classical register contents; this
file models that basis-state action exactly, register by register, together with the randomized
classical selection of the hashes used in the proofs of Theorems 3.1 and 3.2.
-/

/-- A bit string as a vector over `𝔽₂`. -/
def toF2 {n : ℕ} (x : Qubits n) : Fin n → ZMod 2 := fun i => if x i then 1 else 0

/-- The linear hash `x ↦ M x` over `𝔽₂` given by a `k × n` matrix. -/
def linHash {k n : ℕ} (M : Matrix (Fin k) (Fin n) (ZMod 2)) (x : Qubits n) : Fin k → ZMod 2 :=
  M.mulVec (toF2 x)

/-- The elements of `T` lying in non-singleton buckets of `h`:
`{x ∈ T : ∃ y ∈ T \ {x}, h(x) = h(y)}` (p. 17). -/
noncomputable def nonSingleton {X β : Type} (T : Finset X) (h : X → β) : Finset X := by
  classical exact T.filter fun x => ∃ y ∈ T, y ≠ x ∧ h y = h x

/-- The hashes of a multilevel construction with `L` levels: level `i` uses the linear map
`h_i : 𝔽₂^n → 𝔽₂^{m_i}` given by the matrix `mat i` (`m_i = dim i`). -/
structure HashLevels (n L : ℕ) where
  /-- The output length `m_i` of the level-`i` hash. -/
  dim : Fin L → ℕ
  /-- The matrix of `h_i`. -/
  mat : (i : Fin L) → Matrix (Fin (dim i)) (Fin n) (ZMod 2)

namespace HashLevels

variable {n m L : ℕ}

/-- The unresolved sets: `S_0 = S`, `S_{i+1}` = the elements of `S_i` in non-singleton buckets of
`h_i` (p. 17). (Beyond the last level the value is `∅`; it is never used there.) -/
noncomputable def lev (H : HashLevels n L) (S : Finset (Qubits n)) : ℕ → Finset (Qubits n)
  | 0 => S
  | i + 1 => if h : i < L then nonSingleton (lev H S i) (linHash (H.mat ⟨i, h⟩)) else ∅

open Classical in
/-- The level-`i` table `D_i(u) = (c_i, d_i)` at the bucket `u` (p. 16): `c_i = 1` iff the bucket
`S_i ∩ h_i^{-1}(u)` has exactly one element `y`, and then `d_i = d_y`; otherwise `(0, 0^m)`. -/
noncomputable def table (H : HashLevels n L) (S : Finset (Qubits n)) (d : DataVec n m) (i : Fin L)
    (u : Fin (H.dim i) → ZMod 2) : Bool × Qubits m :=
  let B := (H.lev S i).filter fun y => linHash (H.mat i) y = u
  if h : B.card = 1 then (true, d (Classical.choose (Finset.card_eq_one.mp h))) else (false, zeros m)

end HashLevels

/-- The classical contents of the registers of Algorithm 3.2 (p. 17): input `I`, output `O`,
temporary answer `T`, active flags `A_0, …, A_L`, singleton flags `C_0, …, C_{L-1}` and hash
registers `H_0, …, H_{L-1}`. -/
structure RegState (n m L : ℕ) (dim : Fin L → ℕ) where
  /-- The address register `I`. -/
  I : Qubits n
  /-- The output register `O`. -/
  O : Qubits m
  /-- The temporary answer register `T`. -/
  T : Qubits m
  /-- The active flags `A_0, …, A_L`. -/
  A : Fin (L + 1) → Bool
  /-- The singleton flags `C_0, …, C_{L-1}`. -/
  C : Fin L → Bool
  /-- The hash registers `H_0, …, H_{L-1}`. -/
  H : (i : Fin L) → Fin (dim i) → ZMod 2

namespace HashLevels

variable {n m L : ℕ}

/-- Algorithm 3.1, lines 1 and 4: `|x⟩_I |u⟩_{H_i} ↦ |x⟩_I |u ⊕ h_i(x)⟩_{H_i}`. -/
def hashStep (H : HashLevels n L) (i : Fin L) (st : RegState n m L H.dim) : RegState n m L H.dim :=
  { st with H := Function.update st.H i (st.H i + linHash (H.mat i) st.I) }

/-- Algorithm 3.1, line 2: the dense QROM for `D̃_i(a, u) = a · D_i(u)` with address `(A_i, H_i)`
and targets `(C_i, T)`: `C_i ⊕= a_i c_i(u)`, `T ⊕= a_i d_i(u)`. -/
noncomputable def qromStep (H : HashLevels n L) (S : Finset (Qubits n)) (d : DataVec n m)
    (i : Fin L) (st : RegState n m L H.dim) : RegState n m L H.dim :=
  let a := st.A (Fin.castSucc i)
  let D := H.table S d i (st.H i)
  { st with
    C := Function.update st.C i (xor (st.C i) (a && D.1))
    T := fun k => xor (st.T k) (a && D.2 k) }

/-- Algorithm 3.1, line 3: `|a_i⟩_{A_i} |c⟩_{C_i} |b⟩_{A_{i+1}} ↦ |a_i⟩ |c⟩ |b ⊕ a_i ⊕ c⟩`. -/
def flagStep (H : HashLevels n L) (i : Fin L) (st : RegState n m L H.dim) : RegState n m L H.dim :=
  { st with
    A := Function.update st.A i.succ (xor (st.A i.succ) (xor (st.A (Fin.castSucc i)) (st.C i))) }

/-- Algorithm 3.1 for level `i` (lines 1–4, in order). -/
noncomputable def level (H : HashLevels n L) (S : Finset (Qubits n)) (d : DataVec n m) (i : Fin L)
    (st : RegState n m L H.dim) : RegState n m L H.dim :=
  H.hashStep i (H.flagStep i (H.qromStep S d i (H.hashStep i st)))

/-- Algorithm 3.1 for level `i` run in reverse (lines 4, 3, 2, 1 inverted; each line is an XOR
update, hence its own inverse). -/
noncomputable def levelRev (H : HashLevels n L) (S : Finset (Qubits n)) (d : DataVec n m)
    (i : Fin L) (st : RegState n m L H.dim) : RegState n m L H.dim :=
  H.hashStep i (H.qromStep S d i (H.flagStep i (H.hashStep i st)))

/-- Algorithm 3.2, line 3: `|t⟩_T |o⟩_O ↦ |t⟩_T |o ⊕ t⟩_O`. -/
def copyStep (H : HashLevels n L) (st : RegState n m L H.dim) : RegState n m L H.dim :=
  { st with O := fun k => xor (st.O k) (st.T k) }

/-- Algorithm 3.2 (p. 17) on a computational-basis state: levels `0, …, L-1` forward, copy `T`
into `O`, then levels `L-1, …, 0` in reverse. -/
noncomputable def alg32 (H : HashLevels n L) (S : Finset (Qubits n)) (d : DataVec n m)
    (st : RegState n m L H.dim) : RegState n m L H.dim :=
  let fwd := (List.finRange L).foldl (fun s i => H.level S d i s) st
  (List.finRange L).reverse.foldl (fun s i => H.levelRev S d i s) (H.copyStep fwd)

/-- The input of Algorithm 3.2 on address `x` (p. 17): `|x⟩_I |0^m⟩_O |0^m⟩_T |1⟩_{A_0}`, every
other register in `|0⟩`. -/
def initState (H : HashLevels n L) (x : Qubits n) : RegState n m L H.dim where
  I := x
  O := zeros m
  T := zeros m
  A := fun j => decide (j = 0)
  C := fun _ => false
  H := fun _ _ => 0

end HashLevels

/-! ### Randomized selection of the hashes (proofs of Theorems 3.1 and 3.2) -/

/-- One level of the selection (p. 18): among the sampled hashes `cand 0, …, cand (K-1)`, the index of
the first one leaving at most `3|T|/4` elements in non-singleton buckets, if any. -/
noncomputable def levelPick {X β : Type} (T : Finset X) (K : ℕ) (cand : ℕ → X → β) : Option ℕ :=
  (List.range K).find? fun j => decide (4 * (nonSingleton T (cand j)).card ≤ 3 * T.card)

/-- The level-by-level selection run with at most `fuel` levels, starting at level `i` on the
unresolved set `T`. `cand i j T` is the `j`-th sampled hash at level `i` (its output length may
depend on `|T|`), and `cost T` the number of elementary operations needed to check one sampled
hash on `T`. Returns (success, total cost): a level that tried `j + 1` samples costs
`(j + 1) · cost T`; the run fails if some level finds no good sample among its `K`, or if the
levels run out before the unresolved set is empty. -/
noncomputable def selectRun {X β : Type} [DecidableEq X] (K : ℕ)
    (cand : ℕ → ℕ → Finset X → X → β) (cost : Finset X → ℕ) :
    ℕ → ℕ → Finset X → Bool × ℕ
  | 0, _, T => (decide (T = ∅), 0)
  | fuel + 1, i, T =>
      if T = ∅ then (true, 0) else
        match levelPick T K (fun j => cand i j T) with
        | none => (false, K * cost T)
        | some j =>
            let r := selectRun K cand cost fuel (i + 1) (nonSingleton T (cand i j T))
            (r.1, (j + 1) * cost T + r.2)

/-- The hash `x ↦ (first `k` rows of `M`) x`, padded with zeros to `M`'s row count. If `M` is a
uniformly random `r × n` matrix (resp. full-rank, `k ≤ r ≤ n`), its first `k` rows are a uniformly
random linear map `𝔽₂^n → 𝔽₂^k` (resp. a uniformly random full-rank one). -/
def truncHash {r n : ℕ} (M : Matrix (Fin r) (Fin n) (ZMod 2)) (k : ℕ) (x : Qubits n) :
    Fin r → ZMod 2 :=
  fun j => if j.1 < k then linHash M x j else 0

/-- Checking one sampled hash `h : 𝔽₂^n → 𝔽₂^k` on `T` (computing `h(x)` for `x ∈ T` and the bucket
sizes) takes `|T| · n · k` elementary bit operations, i.e. `O(s_i n log(2 s_i))` (p. 18). -/
def checkCost (n : ℕ) (k : Finset (Qubits n) → ℕ) (T : Finset (Qubits n)) : ℕ := T.card * n * k T

/-- Theorem 3.1's selection (p. 17–18): at level `i` the hash has `m_i = ⌈log₂(2 s_i)⌉` output
bits; the `j`-th sample at level `i` is the truncation of the uniformly random matrix `ω i j`
(`M = ⌈log₂(2s)⌉` rows, `s = |S|`). -/
noncomputable def runThm31 {n Lmax K M : ℕ} (S : Finset (Qubits n))
    (ω : Fin Lmax → Fin K → Matrix (Fin M) (Fin n) (ZMod 2)) : Bool × ℕ :=
  selectRun K
    (fun i j T => if h : i < Lmax ∧ j < K then truncHash (ω ⟨i, h.1⟩ ⟨j, h.2⟩) (Nat.clog 2 (2 * T.card))
      else fun _ => 0)
    (checkCost n fun T => Nat.clog 2 (2 * T.card)) Lmax 0 S

/-- Theorem 3.2's selection (pp. 19–21): `m_i = min{n, ⌈log₂(2 s_i)⌉}`, the hash a uniformly random
full-rank linear map (the truncation of a uniformly random full-rank `M × n` matrix,
`M = min{n, ⌈log₂(2s)⌉}`). -/
noncomputable def runThm32 {n Lmax K M : ℕ} (S : Finset (Qubits n))
    (ω : Fin Lmax → Fin K → {A : Matrix (Fin M) (Fin n) (ZMod 2) // A.rank = M}) : Bool × ℕ :=
  selectRun K
    (fun i j T => if h : i < Lmax ∧ j < K then
        truncHash (ω ⟨i, h.1⟩ ⟨j, h.2⟩).1 (min n (Nat.clog 2 (2 * T.card)))
      else fun _ => 0)
    (checkCost n fun T => min n (Nat.clog 2 (2 * T.card))) Lmax 0 S

end SparseTCount


