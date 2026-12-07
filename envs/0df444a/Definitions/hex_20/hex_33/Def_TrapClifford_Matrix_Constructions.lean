-- Prove2me | Definitions.hex_20.hex_33.Def_TrapClifford_Matrix_Constructions
-- name    : TrapClifford_Matrix_Constructions
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:25:52.402489+00:00
-- url     : https://prove2.me/theorems/20332c2a-2503-5e25-8f74-3301985c7fba
-- title:
--   Algorithms 1–3 (recursion trees, trapdoor circuits), the Mallows weight, block-diagonal matrices and $\mathrm{Cl}(B)$
-- statement:
--   **Algorithm 1** (p. 9). The input is the initial dimension $n$, an integer $c$ and a base dimension $b$. $\mathrm{StrictUpperTriangular}(d)$ returns a uniform leaf $U\in U^\circ_d$ if $d\le b$. Otherwise it samples
--   $$M=QE\leftarrow\mathrm{DM}\bigl(\lceil d/2\rceil,\lfloor d/2\rfloor,\tfrac{2\log^c n}{d}\bigr),\qquad Q=[I\mid C]\in\mathcal Q_{\lceil d/2\rceil},\quad E\leftarrow\mathrm{Ber}^{2\lceil d/2\rceil\times\lfloor d/2\rfloor},$$
--   and two independent recursive halves, and sets $U=\begin{pmatrix}U_1&M\\0&U_2\end{pmatrix}$. The law of the recursion tree (leaves; circulant coefficients and error matrices at the nodes) is defined exactly, together with the matrix $U$ it describes. The trapdoor circuit is $C_{\mathrm{mult},U}(x_1,x_2)=(C_{U_1}(x_1)+C_M(x_2),C_{U_2}(x_2))$. Here $C_M(x)=(Ex)_{\mathrm{top}}+C(Ex)_{\mathrm{bottom}}$ uses the sparse circuit of $E$ and a **circulant-multiplication builder**. The paper uses [CK91], of size $O(a\log^2 a)$. Leaves use the dense $O(d^2)$ circuit.
--
--   **Algorithm 2** (p. 12). For $U^*=U+D$ with $D$ an invertible diagonal matrix, the inverse circuit is back-substitution at a leaf. At a node, on input $(y_1,y_2)$, it computes $z\leftarrow C_2(y_2)$ and outputs $(C_1(y_1-C_M(z)),z)$.
--
--   **Algorithm 3** (p. 13). The diagonal is $D=\mathrm{diag}(a_1,\dots,a_n)$ with independent $a_i\leftarrow\mathrm{Unif}(\mathbb F_q\setminus\{0\})$ and $U$ comes from Algorithm 1. Its circuits are $C_{\mathrm{mult},U^*}=C_{\mathrm{mult},U}+C_D$ and $C_{\mathrm{inv},U^*}$ from Algorithm 2.
--
--   **Mallows distribution** (Definition 2.19). For $\sigma\in S_n$ with $\mathrm{In}(\sigma)=\#\{i<j:\sigma(i)>\sigma(j)\}$,
--   $$\Pr_{\tau\leftarrow M_{n,q}}[\tau=\sigma]=\frac{(q-1)^n q^{\mathrm{In}(\sigma)}}{\prod_{k=1}^n(q^k-1)} .$$
--
--   **Block-diagonal matrices** (Corollary 2.22). The module defines $\mathrm{diag}(B_1,\dots,B_m)$ from a list of square blocks, the conjugacy class $\mathrm{Cl}(B)=\{PBP^{-1}:P\in\mathrm{GL}(n,\mathbb F_q)\}$, and the binary digits of an integer.
--
--   **Formalization Note** A block of dimension $\le1$ is always a leaf, which matters only for $b=0$. The tree is written as words with dense leaf blocks, the circulant coefficients and the **sparse** list of nonzero entries of each $E$, as in the proof of Lemma 2.6 ("we store only the $n$ defining coefficients of $C$ and the nonzero entries of $E$"). Matrices described by trees are indexed by natural numbers, with zeros outside. Mallows weights use the closed form of Definition 2.19; the paper asserts its equality with $|U^*_n\sigma U^*_n|/|\mathrm{GL}(n,\mathbb F_q)|$.
-- source:
--   Hhan, Lee, Trapdoored Clifford Operators and Applications, arXiv:2610.01848v1, Algorithms 1–3 (pp. 9, 12, 13); Lemma 2.6 proof (p. 8); Definition 2.19 (p. 14); Corollary 2.22 (p. 15)

import Mathlib
import Definitions.hex_cc.hex_37.Def_TrapClifford_Model_RAM
import Definitions.hex_9a.hex_c5.Def_TrapClifford_Model_LinCircuit
import Definitions.hex_c4.hex_aa.Def_TrapClifford_Model_LPN

set_option autoImplicit false

open Matrix

namespace TrapClifford

/-!
# Algorithms 1–3, the Mallows distribution, block-diagonal matrices

Hhan–Lee, arXiv:2610.01848v1: Algorithm 1 (p. 9), Algorithm 2 (p. 12), Algorithm 3 (p. 13), the
base construction `DM` of Lemma 2.6 (p. 8), Definition 2.19 (p. 14), Corollary 2.22 (p. 15).

Algorithm 1 samples a recursion tree: a leaf is a uniform strictly upper-triangular block, an
internal node of dimension `d` carries the defining coefficients `c` of `Q = [I | C] ∈ Q_{⌈d/2⌉}`
and the sparse error matrix `E ← Ber(2 log^c n / d)^{2⌈d/2⌉ × ⌊d/2⌋}` of
`M = QE ← DM(⌈d/2⌉, ⌊d/2⌋, 2 log^c n / d)`, and its two children. The tree is the succinct
description of `U = [[U₁, M], [0, U₂]]`. The circuits are built from the tree; multiplication by
a circulant matrix is delegated to a circuit builder `circMul` (the paper uses the fast
polynomial multiplication of [CK91], of size `O(a log² a)`).
-/

variable {F : Type} [Field F]

/-! ## Building linear circuits -/

/-- Rename the wires a gate reads. -/
def LGate.remap (f : ℕ → ℕ) : LGate F → LGate F
  | .add i j => .add (f i) (f j)
  | .smul c i => .smul c (f i)

/-- A circuit under construction: its inputs and the gates emitted so far. -/
structure Bld (F : Type) where
  nIn : ℕ
  gates : List (LGate F)

/-- The index of the next wire. -/
def Bld.next (b : Bld F) : ℕ := b.nIn + b.gates.length

/-- Emit one gate; returns its wire. -/
def Bld.emit (b : Bld F) (g : LGate F) : Bld F × ℕ :=
  (⟨b.nIn, b.gates ++ [g]⟩, b.next)

/-- Copy the circuit `C` into the construction, its inputs bound to the wires `ins`; returns the
wires of its outputs. -/
def Bld.embed (b : Bld F) (C : LinCircuit F) (ins : List ℕ) : Bld F × List ℕ :=
  let f : ℕ → ℕ := fun r => if r < C.nIn then ins.getD r 0 else b.next + (r - C.nIn)
  (⟨b.nIn, b.gates ++ C.gates.map (LGate.remap f)⟩, C.outs.map f)

/-- Emit the linear combination `Σ cₖ · wireₖ` (a `0·wire₀` gate when the list is empty). -/
def Bld.linComb (b : Bld F) (terms : List (F × ℕ)) : Bld F × ℕ :=
  match terms with
  | [] => b.emit (.smul 0 0)
  | t :: ts =>
    let p₀ := b.emit (.smul t.1 t.2)
    ts.foldl (fun (p : Bld F × ℕ) t' =>
      let q := p.1.emit (.smul t'.1 t'.2)
      q.1.emit (.add p.2 q.2)) p₀

/-- Emit the coordinatewise sums `uᵢ + vᵢ`. -/
def Bld.addVec (b : Bld F) (u v : List ℕ) : Bld F × List ℕ :=
  (u.zip v).foldl (fun (p : Bld F × List ℕ) uv =>
    let q := p.1.emit (.add uv.1 uv.2)
    (q.1, p.2 ++ [q.2])) (b, [])

/-- Emit the coordinatewise differences `uᵢ − vᵢ`. -/
def Bld.subVec (b : Bld F) (u v : List ℕ) : Bld F × List ℕ :=
  (u.zip v).foldl (fun (p : Bld F × List ℕ) uv =>
    let q := p.1.emit (.smul (-1) uv.2)
    let r := q.1.emit (.add uv.1 q.2)
    (r.1, p.2 ++ [r.2])) (b, [])

/-- Finish a construction with the given output wires. -/
def Bld.finish (b : Bld F) (outs : List ℕ) : LinCircuit F := ⟨b.nIn, b.gates, outs⟩

/-- The dense circuit for `x ↦ Ax` (Algorithm 1, line 4: "a `O(d²)`-circuit computing
`x ↦ Ux`"): each output is the full linear combination of its row. -/
def denseCircuit {a b : ℕ} (A : Matrix (Fin a) (Fin b) F) : LinCircuit F :=
  let r := (List.finRange a).foldl (fun (p : Bld F × List ℕ) i =>
    let q := p.1.linComb ((List.finRange b).map fun j => (A i j, (j : ℕ)))
    (q.1, p.2 ++ [q.2])) (⟨b, []⟩, [])
  r.1.finish r.2

/-- The sparse circuit for `x ↦ Ex`: each output combines only the nonzero entries of its row
(Lemma 2.6: "sparse multiplication by `E` costs `O(n + m + W)`"). -/
def sparseCircuit [DecidableEq F] {a b : ℕ} (E : Matrix (Fin a) (Fin b) F) : LinCircuit F :=
  let r := (List.finRange a).foldl (fun (p : Bld F × List ℕ) i =>
    let q := p.1.linComb (((List.finRange b).filter fun j => E i j ≠ 0).map fun j => (E i j, (j : ℕ)))
    (q.1, p.2 ++ [q.2])) (⟨b, []⟩, [])
  r.1.finish r.2

/-- A builder of circuits for multiplication by the circulant matrix with first column `c`. -/
abbrev CircMulBuilder (F : Type) [Field F] : Type := (a : ℕ) → (Fin a → F) → LinCircuit F

/-- The builder is correct: `circMul a c` computes `x ↦ Cx` for the circulant `C` of `c`. -/
def CircMulCorrect (circMul : CircMulBuilder F) : Prop :=
  ∀ (a : ℕ) (c : Fin a → F), (circMul a c).Computes (Matrix.circulant c)

/-- The builder has size `≤ K · a · (⌊log₂ a⌋ + 1)²` (the `O(a log² a)` bound of [CK91], p. 7). -/
def CircMulSize (K : ℕ) (circMul : CircMulBuilder F) : Prop :=
  ∀ (a : ℕ) (c : Fin a → F), (circMul a c).size ≤ K * a * (Nat.log 2 a + 1) ^ 2

/-- The trapdoor circuit of `M = QE` (Lemma 2.6): `x ↦ Q(Ex) = (Ex)_top + C (Ex)_bottom`,
with `Q = [I_a | C]`, `E` sparse and `C` the circulant of `c`. -/
def dmCircuit [DecidableEq F] (circMul : CircMulBuilder F) {a m : ℕ} (c : Fin a → F)
    (E : Matrix (Fin (a + a)) (Fin m) F) : LinCircuit F :=
  let b₀ : Bld F := ⟨m, []⟩
  let p₁ := b₀.embed (sparseCircuit E) (List.range m)
  let p₂ := p₁.1.embed (circMul a c) (p₁.2.drop a)
  let p₃ := p₂.1.addVec (p₁.2.take a) p₂.2
  p₃.1.finish p₃.2

/-! ## Algorithm 1 -/

/-- The recursion tree sampled by Algorithm 1: a leaf `U ∈ U°_d`, or an internal node with block
dimensions `d₁ = ⌈d/2⌉`, `d₂ = ⌊d/2⌋`, the coefficients `c` of the circulant part of
`Q ∈ Q_{d₁}`, the error matrix `E ∈ F^{2d₁ × d₂}` and the two subtrees. -/
inductive Alg1Tree (F : Type) : Type
  | leaf (d : ℕ) (U : Matrix (Fin d) (Fin d) F)
  | node (d₁ d₂ : ℕ) (c : Fin d₁ → F) (E : Matrix (Fin (d₁ + d₁)) (Fin d₂) F)
      (t₁ t₂ : Alg1Tree F)

/-- The dimension of the matrix described by a tree. -/
def Alg1Tree.dim : Alg1Tree F → ℕ
  | .leaf d _ => d
  | .node d₁ d₂ _ _ _ _ => d₁ + d₂

/-- The entries (indexed by natural numbers, `0` outside the matrix) of the matrix
`U = [[U₁, QE], [0, U₂]]` described by a tree (Algorithm 1, line 9). -/
def Alg1Tree.entry : Alg1Tree F → ℕ → ℕ → F
  | .leaf d U, i, j => if h : i < d ∧ j < d then U ⟨i, h.1⟩ ⟨j, h.2⟩ else 0
  | .node d₁ d₂ c E t₁ t₂, i, j =>
    if i < d₁ ∧ j < d₁ then t₁.entry i j
    else if h : i < d₁ ∧ d₁ ≤ j ∧ j < d₁ + d₂ then
      (qcMat c * E) ⟨i, h.1⟩ ⟨j - d₁, by omega⟩
    else if d₁ ≤ i ∧ d₁ ≤ j then t₂.entry (i - d₁) (j - d₁)
    else 0

/-- The `d × d` matrix described by a tree. -/
def Alg1Tree.mat (t : Alg1Tree F) (d : ℕ) : Matrix (Fin d) (Fin d) F := fun i j => t.entry i j

/-- The trapdoor circuit `C_mult,U` of Algorithm 1: at a leaf the dense circuit, at a node
`(x₁, x₂) ↦ (C_{U₁}(x₁) + C_M(x₂), C_{U₂}(x₂))` (line 10). -/
def Alg1Tree.multCircuit [DecidableEq F] (circMul : CircMulBuilder F) : Alg1Tree F → LinCircuit F
  | .leaf _ U => denseCircuit U
  | .node d₁ d₂ c E t₁ t₂ =>
    let b₀ : Bld F := ⟨d₁ + d₂, []⟩
    let x₁ := List.range d₁
    let x₂ := (List.range d₂).map (· + d₁)
    let p₁ := b₀.embed (t₁.multCircuit circMul) x₁
    let p₂ := p₁.1.embed (dmCircuit circMul c E) x₂
    let p₃ := p₂.1.addVec p₁.2 p₂.2
    let p₄ := p₃.1.embed (t₂.multCircuit circMul) x₂
    p₄.1.finish (p₃.2 ++ p₄.2)

/-- `Unif(U°_d)`: independent uniform entries above the diagonal, zeros elsewhere. -/
noncomputable def unifStrictUpper [Fintype F] [DecidableEq F] (d : ℕ) :
    PMF (Matrix (Fin d) (Fin d) F) :=
  (PMF.uniformOfFintype ({p : Fin d × Fin d // p.1 < p.2} → F)).map fun f i j =>
    if h : i < j then f ⟨(i, j), h⟩ else 0

/-- **Algorithm 1** (`StrictUpperTriangular(d)`, p. 9) with initial dimension `n`, integer
`c`, base dimension `b`: the law of the recursion tree. A block of dimension `d ≤ b` is a uniform
leaf; otherwise `M ← DM(⌈d/2⌉, ⌊d/2⌋, 2 log₂^c n / d)` and the two halves are sampled
recursively and independently. (A block of dimension `≤ 1` is always a leaf, which only matters
for `b = 0`.) -/
noncomputable def alg1 [Fintype F] [DecidableEq F] (n c b : ℕ) : ℕ → PMF (Alg1Tree F)
  | d =>
    if h : d ≤ b ∨ d ≤ 1 then (unifStrictUpper d).map (Alg1Tree.leaf d)
    else
      (PMF.uniformOfFintype (Fin (d - d / 2) → F)).bind fun cc =>
        (iidMat (ber F (2 * Real.logb 2 n ^ c / d)) ((d - d / 2) + (d - d / 2)) (d / 2)).bind
          fun E =>
            (alg1 n c b (d - d / 2)).bind fun t₁ =>
              (alg1 n c b (d / 2)).map fun t₂ => Alg1Tree.node (d - d / 2) (d / 2) cc E t₁ t₂
  decreasing_by all_goals omega

variable [Fintype F]

/-- Sparse word encoding of a matrix: the number `W` of nonzero entries, then the triple
`(i, j, code of E_ij)` of every nonzero entry, row by row (Lemma 2.6, p. 8: "we store only the
`n` defining coefficients of `C` and the nonzero entries of `E`"). -/
noncomputable def encSparse [DecidableEq F] {a b : ℕ} (E : Matrix (Fin a) (Fin b) F) : List ℕ :=
  let nz : List (Fin a × Fin b) :=
    (List.finRange a).flatMap fun i => ((List.finRange b).filter fun j => E i j ≠ 0).map fun j => (i, j)
  nz.length :: nz.flatMap fun p => [(p.1 : ℕ), (p.2 : ℕ), fcode (E p.1 p.2)]

/-- Word encoding of a recursion tree (the succinct description of `U`): a leaf lists its
`d × d` block densely, an internal node lists `d₁, d₂`, the `d₁` circulant coefficients and the
nonzero entries of `E` (sparse encoding, as in the proof of Lemma 2.6), then its two subtrees. -/
noncomputable def Alg1Tree.encode [DecidableEq F] : Alg1Tree F → List ℕ
  | .leaf d U => [0, d] ++ encMat U
  | .node d₁ d₂ c E t₁ t₂ => [1, d₁, d₂] ++ encVec c ++ encSparse E ++ t₁.encode ++ t₂.encode

/-! ## Algorithms 2 and 3 -/

/-- The back-substitution circuit for `y ↦ A⁻¹y`, `A` invertible upper-triangular (footnote 3,
p. 12): `xᵢ = aᵢᵢ⁻¹ (yᵢ − Σ_{j>i} aᵢⱼ xⱼ)` for `i = d, …, 1`. -/
def backSubCircuit {d : ℕ} (A : Matrix (Fin d) (Fin d) F) : LinCircuit F :=
  let r := (List.finRange d).reverse.foldl (fun (p : Bld F × (ℕ → ℕ)) (i : Fin d) =>
    let q := p.1.linComb ((1, (i : ℕ)) ::
      (((List.finRange d).filter fun j => i < j).map fun j => (-A i j, p.2 (j : ℕ))))
    let s := q.1.emit (.smul (A i i)⁻¹ q.2)
    (s.1, Function.update p.2 (i : ℕ) s.2)) (⟨d, []⟩, fun _ => 0)
  r.1.finish ((List.range d).map r.2)

/-- **Algorithm 2** (`EfficientInversionCircuit`, p. 12): the circuit `C_inv,U*` for
`U* = U + D`, `D = diag(D₀, D₁, …)`, built along the tree: back-substitution at a leaf; at a
node, on input `(y₁, y₂)`, `z ← C₂(y₂)` and output `(C₁(y₁ − C_M(z)), z)`. -/
def Alg1Tree.invCircuit [DecidableEq F] (circMul : CircMulBuilder F) :
    Alg1Tree F → (ℕ → F) → LinCircuit F
  | .leaf d U, D => backSubCircuit (U + Matrix.diagonal fun i : Fin d => D i)
  | .node d₁ d₂ c E t₁ t₂, D =>
    let b₀ : Bld F := ⟨d₁ + d₂, []⟩
    let y₁ := List.range d₁
    let y₂ := (List.range d₂).map (· + d₁)
    let p₁ := b₀.embed (t₂.invCircuit circMul fun i => D (i + d₁)) y₂
    let p₂ := p₁.1.embed (dmCircuit circMul c E) p₁.2
    let p₃ := p₂.1.subVec y₁ p₂.2
    let p₄ := p₃.1.embed (t₁.invCircuit circMul D) p₃.2
    p₄.1.finish (p₄.2 ++ p₁.2)

/-- `C_mult,U*` of Algorithm 3 (line 6): `x ↦ C_mult,U(x) + Dx`. -/
def Alg1Tree.multStarCircuit [DecidableEq F] (circMul : CircMulBuilder F) (t : Alg1Tree F)
    (D : ℕ → F) : LinCircuit F :=
  let b₀ : Bld F := ⟨t.dim, []⟩
  let p₁ := b₀.embed (t.multCircuit circMul) (List.range t.dim)
  let p₂ := (List.range t.dim).foldl (fun (p : Bld F × List ℕ) i =>
    let q := p.1.emit (.smul (D i) i)
    (q.1, p.2 ++ [q.2])) (p₁.1, [])
  let p₃ := p₂.1.addVec p₁.2 p₂.2
  p₃.1.finish p₃.2

variable [DecidableEq F]

/-- **Algorithm 3** (`InvertibleUpperTriangular(n)`, p. 13): the law of the pair
`(tree of U, diagonal D)`, `D = diag(a₁, …, aₙ)` with independent `aᵢ ← Unif(F_q \ {0})` and the
tree from Algorithm 1; then `U* = U + D`, with circuits `multStarCircuit` and `invCircuit`. -/
noncomputable def alg3 (n c b : ℕ) : PMF (Alg1Tree F × (Fin n → F)) :=
  (iid (unifNonzero F) n).bind fun D => (alg1 n c b n).map fun t => (t, D)

/-- Extend a diagonal given on `Fin n` by zeros. -/
def diagExt {n : ℕ} (D : Fin n → F) : ℕ → F := fun i => if h : i < n then D ⟨i, h⟩ else 0

/-! ## The Mallows distribution (Definition 2.19) -/

/-- The inversion number `In(σ) = #{(i, j) : i < j, σ(i) > σ(j)}`. -/
def inversions {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ σ p.2 < σ p.1).card

/-- **Definition 2.19 (Mallows distribution `M_{n,q}`)**, p. 14: the probability
`(q − 1)^n q^{In(σ)} / ∏_{k=1}^n (q^k − 1)` of the permutation `σ`, `q = |F|`. -/
noncomputable def mallows (n : ℕ) (σ : Equiv.Perm (Fin n)) : ℝ :=
  ((Fintype.card F : ℝ) - 1) ^ n * (Fintype.card F : ℝ) ^ inversions σ /
    ∏ k ∈ Finset.Icc 1 n, ((Fintype.card F : ℝ) ^ k - 1)

/-! ## Block-diagonal matrices and conjugacy classes (Corollary 2.22) -/

/-- A list of square blocks `B₁, …, B_m`. -/
abbrev Blocks (F : Type) : Type := List (Σ r : ℕ, Matrix (Fin r) (Fin r) F)

/-- The entries (indexed by natural numbers) of `diag(B₁, …, B_m)`. -/
def blockEntry : Blocks F → ℕ → ℕ → F
  | [], _, _ => 0
  | ⟨r, B⟩ :: bs, i, j =>
    if h : i < r ∧ j < r then B ⟨i, h.1⟩ ⟨j, h.2⟩
    else if r ≤ i ∧ r ≤ j then blockEntry bs (i - r) (j - r) else 0

/-- The `n × n` block-diagonal matrix `diag(B₁, …, B_m)`. -/
def blockDiag (bs : Blocks F) (n : ℕ) : Matrix (Fin n) (Fin n) F := fun i j => blockEntry bs i j

/-- Word encoding of a list of blocks. -/
noncomputable def encBlocks (bs : Blocks F) : List ℕ :=
  bs.length :: bs.flatMap fun b => b.1 :: encMat b.2

/-- The conjugacy class `Cl(B) = {PBP⁻¹ : P ∈ GL(n, F_q)}`. -/
def conjClass {n : ℕ} (B : Matrix (Fin n) (Fin n) F) : Set (Matrix (Fin n) (Fin n) F) :=
  {A | ∃ P : Matrix (Fin n) (Fin n) F, IsUnit P.det ∧ A = P * B * P⁻¹}

/-- The binary digits of `k` (least significant first), as `0/1` words. -/
def natBits (k : ℕ) : List ℕ := (Nat.bits k).map fun b => if b then 1 else 0

end TrapClifford


