-- Prove2me | Definitions.hex_ad.hex_fe.Def_TrapClifford_Matrix_Trapdoored
-- name    : TrapClifford_Matrix_Trapdoored
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:25:53.928262+00:00
-- url     : https://prove2.me/theorems/adfe0e1b-116a-5d0c-915e-74b9ebe9323d
-- title:
--   Trapdoored matrix distributions, $T$-samplability and $T$-efficient trapdoor evaluation (Definitions 2.1, 2.2)
-- statement:
--   Let $m=m(n)$, let $H_n\subseteq\mathrm{Mat}_{n\times m}(\mathbb F_q)$ be a nonempty family, and let $f_1,\dots,f_k$ be maps among
--   $$\mathrm{mult}(H,x)=Hx,\quad\mathrm{multT}(H,x)=H^Tx,\quad\mathrm{inv}(H,x)=H^{-1}x,\quad\mathrm{invT}(H,x)=(H^T)^{-1}x .$$
--   A **sampler** is a word-RAM machine run on input $[n,m(n)]$. Its output (the **trapdoor**) consists of encoded linear circuits $C_{\mathrm{mult}},C_{f_1},\dots,C_{f_k}$ followed by arbitrary auxiliary words. The sampled matrix $M$ is the matrix computed by $C_{\mathrm{mult}}$.
--
--   **Definition 2.1.** The sampler defines a **trapdoored matrix distribution over $H$ supporting $\mathrm{mult},f_1,\dots,f_k$** if:
--
--   1. **Correctness.** Every possible output is such a trapdoor with $M\in H_n$, and $C_{f_i}(x)=f_i(M,x)$ for every $i$ and every $x$.
--   2. **Pseudorandomness.** The explicit matrix $M$ (the distinguisher never sees the trapdoor, Remark 2.3) is computationally indistinguishable from $\mathrm{Unif}(H_n)$ against QPT distinguishers.
--
--   **Definition 2.2.** The distribution is **$T$-samplable** if the sampler halts within $T(n)$ steps with overwhelming probability, i.e. with probability $\ge1-\mu(n)$ for a negligible $\mu$. It supports **$T$-efficient evaluation of $f_i$** if, with overwhelming probability, the sampled circuit $C_{f_i}$ has at most $T(n)$ gates. Depth bounds are expressed the same way. The guarantees of Theorems 2.7–2.17 are collected as: trapdoored distribution, $\tilde O(f)$-samplable, and $\tilde O(f)$-efficient for every supported map.
--
--   **Formalization Note** $\mathrm{inv}$ and $\mathrm{invT}$ require the sampled matrix to be square and invertible. The value $\perp$ on singular matrices never arises, because these maps are supported only on $U^*_n$ and $\mathrm{GL}(n,\mathbb F_q)$. Circuit size stands for evaluation time (Remark 2.12: the circuits are linear).
-- source:
--   Hhan, Lee, Trapdoored Clifford Operators and Applications, arXiv:2610.01848v1, Definitions 2.1, 2.2, Remark 2.3 (pp. 5–6); Section 2.1 maps (p. 6)

import Mathlib
import Definitions.hex_6a.hex_0c.Def_PPADSIS_SubexpSIS_Negligible
import Definitions.hex_cc.hex_37.Def_TrapClifford_Model_RAM
import Definitions.hex_c6.hex_5e.Def_TrapClifford_Model_Quantum
import Definitions.hex_9a.hex_c5.Def_TrapClifford_Model_LinCircuit
import Definitions.hex_c4.hex_aa.Def_TrapClifford_Model_LPN

set_option autoImplicit false

open scoped ENNReal
open Matrix

namespace TrapClifford

/-!
# Trapdoored matrix distributions (Definitions 2.1, 2.2, Remark 2.3)

Hhan–Lee, arXiv:2610.01848v1, pp. 5–6.

A sampler is a word-RAM machine run on input `[n, m(n)]`. Its output is the **trapdoor**: the
word encodings of linear circuits `C_mult, C_{f_1}, …, C_{f_k}`, followed by arbitrary auxiliary
words. The circuit `C_mult` always comes first; it determines the sampled matrix `M` (Remark 2.3:
"the trapdoor … also serves as a succinct description of the sampled matrix"), and the
distinguisher receives the explicit entries of `M` (Remark 2.3), never the trapdoor.
-/

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-- The supported maps of Section 2.1 (p. 6): `mult(H,x) = Hx`, `multT(H,x) = Hᵀx`,
`inv(H,x) = H⁻¹x`, `invT(H,x) = (Hᵀ)⁻¹x`. -/
inductive MatMap : Type
  | mult
  | multT
  | inv
  | invT

/-- An `n × m` matrix with `m = n`, viewed as a square matrix. -/
def sqMat {n m : ℕ} (h : m = n) (M : Matrix (Fin n) (Fin m) F) : Matrix (Fin n) (Fin n) F :=
  fun i j => M i (Fin.cast h.symm j)

/-- The correctness requirement `C_{f,M}(x) = f(M, x)` for every `x` (Definition 2.1(i)).
For `inv` and `invT` the matrix must be square and invertible, and the circuit computes
`M⁻¹x`, resp. `(Mᵀ)⁻¹x` (the value `⊥` of a singular matrix does not occur: these maps are only
supported on families of invertible matrices). -/
def MatMap.Spec {n m : ℕ} (f : MatMap) (M : Matrix (Fin n) (Fin m) F) (C : LinCircuit F) : Prop :=
  match f with
  | .mult => C.Computes M
  | .multT => C.Computes Mᵀ
  | .inv => ∃ h : m = n, IsUnit (sqMat h M).det ∧ C.Computes (sqMat h M)⁻¹
  | .invT => ∃ h : m = n, IsUnit (sqMat h M).det ∧ C.Computes ((sqMat h M)ᵀ)⁻¹

/-- Decoding of a sampler output into its circuits and its auxiliary words. -/
noncomputable def decodeTrap (o : List ℕ) : Option (List (LinCircuit F) × List ℕ) :=
  decodeVia (fun p : List (LinCircuit F) × List ℕ => encodeCircuits p.1 ++ p.2) o

/-- The matrix described by a sampler output: the `n × m` matrix of its first circuit
(`0` if the output is not a trapdoor). -/
noncomputable def trapMatrix (n m : ℕ) (o : List ℕ) : Matrix (Fin n) (Fin m) F :=
  match decodeTrap (F := F) o with
  | some (C₀ :: _, _) => C₀.toMatrix n m
  | _ => 0

/-- The input law of the matrix marginal of the sampler `S`: the explicit matrix described by its
output, preceded by `n`. -/
noncomputable def samplerMatLaw (S : Machine) (m : ℕ → ℕ) : InputLaw :=
  fun n g => expect S.prog (wordSize S.κ n) [n, m n]
    (fun o => g (n :: encMat (trapMatrix (F := F) n (m n) o)))

/-- The input law of `Unif(H_n)`, the explicit matrix preceded by `n`. -/
noncomputable def unifMatLaw (m : ℕ → ℕ) (H : (n : ℕ) → Set (Matrix (Fin n) (Fin (m n)) F)) :
    InputLaw :=
  unifLaw (X := fun n => Matrix (Fin n) (Fin (m n)) F) H (fun n M => n :: encMat M)

/-- **Definition 2.1 (trapdoored matrix distribution)** over the family `H_n ⊆ Mat_{n×m(n)}(F_q)`
supporting `mult` and the maps `fs`, sampled by the machine `S` on input `[n, m(n)]`:

1. *Correctness*: every possible output is a trapdoor `(C_mult, C_{fs_1}, …; aux)` whose first
   circuit computes a matrix `M ∈ H_n` and whose `i`-th further circuit computes `fs_i(M, ·)`;
2. *Pseudorandomness*: the explicit matrix `M` is computationally indistinguishable from
   `Unif(H_n)` by QPT distinguishers.

"Efficiently samplable" is a separate clause (`SamplableIn`). -/
def IsTrapMatDist (m : ℕ → ℕ) (H : (n : ℕ) → Set (Matrix (Fin n) (Fin (m n)) F))
    (fs : List MatMap) (S : Machine) : Prop :=
  (∀ (n : ℕ) (o : List ℕ), CanOutput S.prog (wordSize S.κ n) [n, m n] o →
    ∃ (C₀ : LinCircuit F) (cs : List (LinCircuit F)) (aux : List ℕ),
      decodeTrap o = some (C₀ :: cs, aux) ∧ cs.length = fs.length ∧
      C₀.Computes (C₀.toMatrix n (m n)) ∧ C₀.toMatrix n (m n) ∈ H n ∧
      ∀ (i : ℕ) (h₁ : i < fs.length) (h₂ : i < cs.length),
        (fs[i]).Spec (C₀.toMatrix n (m n)) cs[i]) ∧
  CompIndist (samplerMatLaw (F := F) S m) (unifMatLaw m H)

/-- **`T`-samplable** (Definition 2.2): the sampler halts within `T(n)` steps with overwhelming
probability, i.e. with probability at least `1 − μ(n)` for a negligible `μ`. -/
def SamplableIn (S : Machine) (m : ℕ → ℕ) (T : ℕ → ℝ) : Prop :=
  ∃ μ : ℕ → ℝ, PPADSIS.SubexpSIS.Negligible μ ∧
    ∀ n, 1 - μ n ≤ (S.probWithin n [n, m n] ⌊T n⌋₊ (fun _ => True)).toReal

/-- **`T`-efficient evaluation of the `i`-th circuit** (Definition 2.2; index `0` is `mult`, index
`i+1` is `fs_i`): with overwhelming probability the sampled circuit has size at most `T(n)`, so
that it is evaluated within `O(T(n))` operations on every input. -/
def EfficientIn (S : Machine) (m : ℕ → ℕ) (i : ℕ) (T : ℕ → ℝ) : Prop :=
  ∃ μ : ℕ → ℝ, PPADSIS.SubexpSIS.Negligible μ ∧
    ∀ n, 1 - μ n ≤ (prob S.prog (wordSize S.κ n) [n, m n] (fun o =>
      ∃ (cs : List (LinCircuit F)) (aux : List ℕ) (C : LinCircuit F),
        decodeTrap o = some (cs, aux) ∧ cs[i]? = some C ∧ (C.size : ℝ) ≤ T n)).toReal

/-- With overwhelming probability the `i`-th sampled circuit has depth at most `D(n)`
(Section 2.6, p. 16). -/
def DepthIn (S : Machine) (m : ℕ → ℕ) (i : ℕ) (D : ℕ → ℝ) : Prop :=
  ∃ μ : ℕ → ℝ, PPADSIS.SubexpSIS.Negligible μ ∧
    ∀ n, 1 - μ n ≤ (prob S.prog (wordSize S.κ n) [n, m n] (fun o =>
      ∃ (cs : List (LinCircuit F)) (aux : List ℕ) (C : LinCircuit F),
        decodeTrap o = some (cs, aux) ∧ cs[i]? = some C ∧ (C.depth : ℝ) ≤ D n)).toReal

/-- `Õ(f)`-samplable: `T(n) = C · f(n) · log₂(n+2)^K` for some constants `C, K`. -/
def SamplableTilde (S : Machine) (m : ℕ → ℕ) (f : ℕ → ℝ) : Prop :=
  ∃ C K : ℕ, SamplableIn S m fun n => C * f n * polylog K n

/-- `Õ(f)`-efficient evaluation of the `i`-th circuit. -/
def EfficientTilde (S : Machine) (m : ℕ → ℕ) (i : ℕ) (f : ℕ → ℝ) : Prop :=
  ∃ C K : ℕ, EfficientIn (F := F) S m i fun n => C * f n * polylog K n

/-- The guarantees of Theorems 2.7, 2.13, 2.14, 2.17 for a square family `H` with maps
`mult :: fs`: a trapdoored matrix distribution, `Õ(f)`-samplable, with `Õ(f)`-efficient
evaluation of every supported map. -/
def TrapMatGuarantee (H : (n : ℕ) → Set (Matrix (Fin n) (Fin n) F)) (fs : List MatMap)
    (f : ℕ → ℝ) (S : Machine) : Prop :=
  IsTrapMatDist (F := F) id H fs S ∧ SamplableTilde S id f ∧
    ∀ i ≤ fs.length, EfficientTilde (F := F) S id i f

end TrapClifford


