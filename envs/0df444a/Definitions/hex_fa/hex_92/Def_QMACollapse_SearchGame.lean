-- Prove2me | Definitions.hex_fa.hex_92.Def_QMACollapse_SearchGame
-- name    : QMACollapse_SearchGame
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T04:48:00.186487+00:00
-- url     : https://prove2.me/theorems/fa924d73-0d0b-557a-bf24-25122e5c8423
-- title:
--   Quantum interactive search games, success and sequential success probabilities (Definitions 4.1–4.3), circuits with arbitrary two-qubit gates, coherent tests
-- statement:
--   **Definition 4.1 (p. 15).** A quantum interactive search game $\Gamma$ is a polynomial-size family of interactive verifiers $V_\lambda$ (Watrous clients) whose output is a string $x\in\{0,1\}^{m(\lambda)}$ or $\perp$ (a validity flag followed by $m$ bits). For an interactive strategy $B$, interaction with $V_\lambda$ (fresh verifier workspace) defines $\mathrm{Exec}_{\Gamma,\lambda}[B]$ from the adversary's register to itself and the output register $X$.
--
--   **Definition 4.2.** A QPT adversary $\mathcal B=(|\psi\rangle,B,B_{out})$: polynomial-size advice, strategy, and predictor circuit measured on a register $Y$; $p_{\Gamma,\lambda}(\mathcal B)=\mathrm{Tr}[\Pi_{win}(B_{out}\otimes I_X)\mathrm{Exec}_{\Gamma,\lambda}[B](|\psi_\lambda\rangle\langle\psi_\lambda|)]$, $\Pi_{win}=\sum_x|x\rangle\langle x|_X\otimes|x\rangle\langle x|_Y$.
--
--   **Definition 4.3.** For $\ell=\ell(\lambda)$, $\mathcal A=(|\psi\rangle,A_1,\dots,A_\ell,A_{out})$: $\sigma_0=|\psi_\lambda\rangle\langle\psi_\lambda|$, $\sigma_i=(\mathrm{Exec}_{\Gamma,\lambda}[A_i]\otimes I_{X_1\dots X_{i-1}})(\sigma_{i-1})$ (fresh verifier randomness and workspace per copy), $p^\ell_{\Gamma,\lambda}(\mathcal A)=\mathrm{Tr}[\Pi^\ell_{win}(A_{out}\otimes I)(\sigma_\ell)]$.
--
--   **Setting of Lemma 4.5 (p. 16).** Circuits with arbitrary one- and two-qubit unitary gates and ancillas returned to $|0\rangle$; $U$ is implementable by size $S$ if such a circuit with (ancillas + gates) $\le S$ acts as $U$. The coherent test of a projector $P$ is $|\psi\rangle|b\rangle\mapsto(P|\psi\rangle)|b\oplus1\rangle+((I-P)|\psi\rangle)|b\rangle$; $\|K\|$ is the operator norm; $L=(\langle0|_C\otimes\Pi_{out})W(|0\rangle_C\otimes\Pi_{in})$ with $C$ the extra qubit.
--
--   **Formalization Note** The verifier's registers are discarded at the end of each copy (the adversary keeps only its own register, into which it can move anything it needs during its last move). $\perp$ never wins. Lemma 4.5 builds circuits with exact rotations, hence the arbitrary-gate circuit model for Corollary 4.6.
-- source:
--   Bartusek, Malavolta, Succinct Arguments for QMA from Collapsing Hash Functions, arXiv:2609.35633v1, §4, Definitions 4.1–4.3, pp. 15–16; Lemma 4.5 setting, p. 16

import Mathlib
import Definitions.hex_79.hex_55.Def_QMACollapse_Interaction

set_option autoImplicit false

/-!
# Quantum interactive search games, sequential repetition, singular value amplification

Bartusek–Malavolta, arXiv:2609.35633v1, §4: Definitions 4.1–4.3 (pp. 15–16) and the setting of
Lemma 4.5 / Corollary 4.6 (p. 16).

A search game's verifier is a Watrous client (`QClient`, the general quantum interactive circuit)
whose output wires are a validity flag (`1` = a string, `0` = `⊥`) followed by `m(λ)` bits. The
adversary interacts through the server side and keeps its private register; the verifier's
registers (its workspace and the message register) are fresh in every copy and discarded at the
end of the copy, so `Exec_{Γ,λ}[B]` maps the adversary's register to itself and the output
register `X`.
-/

noncomputable section

namespace QMACollapse

open Matrix
open scoped ComplexOrder
open QMAPerfectCompleteness.Main
open QAlgorithms.Complexity (Str)

/-! ### Definitions 4.1–4.3 -/

/-- **Definition 4.1**: a quantum interactive search game, a family of verifiers `V_λ` whose
output is a string `x ∈ {0,1}^{m(λ)}` or `⊥`, read from the output wires as (flag, `x`). -/
structure SearchGame where
  /-- Output length. -/
  m : ℕ → ℕ
  /-- The verifier at each security parameter. -/
  V : ℕ → QClient

/-- The game is specified by a polynomial-size family, with `1 + m(λ)` output wires. -/
def SearchGame.IsPolySize (Γ : SearchGame) : Prop :=
  PolyBound (fun lam => (Γ.V lam).size) ∧ PolyBound Γ.m ∧
    ∀ lam, (Γ.V lam).outW.length = 1 + Γ.m lam

/-- `Exec_{Γ,λ}[B]` on the branch where the verifier outputs the string `x`: the adversary's
register after interacting with a fresh copy of `V_λ`, its circuits `circ` and its register
starting in `σ` (linear in `σ`). -/
def SearchGame.execBranch (Γ : SearchGame) (lam : ℕ) {nP : ℕ}
    (circ : Fin (Γ.V lam).rounds → Circ ((Γ.V lam).nM + nP))
    (σ : Matrix (Basis nP) (Basis nP) ℂ) (x : Basis (Γ.m lam)) : Matrix (Basis nP) (Basis nP) ℂ :=
  (Γ.V lam).finalCQ ⟨nP, σ, circ⟩ [] (true :: toBits x)

/-- An adversary `B = (|ψ⟩, B, B_out)` against one copy (Definition 4.2): advice state, interactive
strategy, and a predictor circuit whose wires `yW` are measured to give `y ∈ {0,1}^{m}`. -/
structure SGAdv (Γ : SearchGame) (lam : ℕ) where
  /-- Adversary qubits. -/
  nP : ℕ
  /-- Advice state. -/
  init : Matrix (Basis nP) (Basis nP) ℂ
  /-- The interactive strategy. -/
  circ : Fin (Γ.V lam).rounds → Circ ((Γ.V lam).nM + nP)
  /-- The predictor circuit `B_out`. -/
  pred : Circ nP
  /-- The register `Y` of the prediction. -/
  yW : Fin (Γ.m lam) ↪ Fin nP

/-- **Definition 4.2**: `p_{Γ,λ}(B) = Tr[Π_win (B_out ⊗ I_X) Exec_{Γ,λ}[B](|ψ_λ⟩⟨ψ_λ|)]`,
`Π_win = Σ_x |x⟩⟨x|_X ⊗ |x⟩⟨x|_Y` (`⊥` never wins). -/
def successProb (Γ : SearchGame) (lam : ℕ) (B : SGAdv Γ lam) : ℝ :=
  ∑ x : Basis (Γ.m lam),
    ((outcomeProj (List.ofFn B.yW) (toBits x) *
      conjM (circuitMatrix B.pred) (Γ.execBranch lam B.circ B.init x)).trace).re

/-- A QPT adversary against one copy: polynomial-size advice, strategy and predictor. -/
def IsQPTSGAdv (Γ : SearchGame) (B : (lam : ℕ) → SGAdv Γ lam) : Prop :=
  (∀ lam, IsDensity (B lam).init) ∧
    PolyBound fun lam => (B lam).nP + circSize (B lam).circ + (B lam).pred.length

/-- An adversary `A = (|ψ⟩, A₁, …, A_ℓ, A_out)` against the `ℓ`-sequentially-repeated game
(Definition 4.3): the strategies of the `ℓ` copies on a persistent register, and a predictor whose
wires `yW (i, ·)` give the guess `y_i`. -/
structure SeqAdv (Γ : SearchGame) (ℓ lam : ℕ) where
  /-- Adversary qubits (kept across copies). -/
  nP : ℕ
  /-- Advice state. -/
  init : Matrix (Basis nP) (Basis nP) ℂ
  /-- Strategy of copy `i`. -/
  circ : Fin ℓ → Fin (Γ.V lam).rounds → Circ ((Γ.V lam).nM + nP)
  /-- The predictor `A_out`. -/
  pred : Circ nP
  /-- The registers `Y₁, …, Y_ℓ`. -/
  yW : Fin ℓ × Fin (Γ.m lam) ↪ Fin nP

/-- `σ_i` of Definition 4.3 on the branch where the verifiers of copies `1, …, i` output
`xs 0, …, xs (i-1)`: `σ_0 = |ψ⟩⟨ψ|`, `σ_i = Exec_{Γ,λ}[A_i](σ_{i-1})` (fresh verifier randomness
and workspace in every copy). -/
def seqState (Γ : SearchGame) {ℓ lam : ℕ} (A : SeqAdv Γ ℓ lam) (xs : Fin ℓ → Basis (Γ.m lam)) :
    ℕ → Matrix (Basis A.nP) (Basis A.nP) ℂ
  | 0 => A.init
  | i + 1 => if h : i < ℓ then Γ.execBranch lam (A.circ ⟨i, h⟩) (seqState Γ A xs i) (xs ⟨i, h⟩)
      else seqState Γ A xs i

/-- **Definition 4.3**: `p^ℓ_{Γ,λ}(A) = Tr[Π^ℓ_win (A_out ⊗ I) σ_ℓ]`: all `ℓ` predictions, made
after the last copy, match the verifiers' outputs. -/
def seqSuccessProb (Γ : SearchGame) (ℓ lam : ℕ) (A : SeqAdv Γ ℓ lam) : ℝ :=
  ∑ xs : Fin ℓ → Basis (Γ.m lam),
    ((outcomeProj (List.ofFn fun k : Fin (ℓ * Γ.m lam) => A.yW (finProdFinEquiv.symm k))
        (toBits (ofBlocks xs)) *
      conjM (circuitMatrix A.pred) (seqState Γ A xs ℓ)).trace).re

/-- A QPT adversary against the `ℓ`-sequentially-repeated game: polynomial total size. -/
def IsQPTSeqAdv (Γ : SearchGame) (ℓ : ℕ → ℕ) (A : (lam : ℕ) → SeqAdv Γ (ℓ lam) lam) : Prop :=
  (∀ lam, IsDensity (A lam).init) ∧
    PolyBound fun lam => (A lam).nP + (∑ i, circSize ((A lam).circ i)) + (A lam).pred.length

/-! ### Circuits with arbitrary two-qubit gates (setting of Lemma 4.5) -/

/-- An arbitrary unitary gate on at most two qubits placed on distinct wires. Lemma 4.5 builds
circuits with exact rotation angles, so this circuit model allows every one- and two-qubit
unitary. -/
structure AnyInstr (n : ℕ) where
  /-- The gate (a unitary of the published `Gate` type). -/
  gate : Gate
  /-- At most two qubits. -/
  small : gate.arity ≤ 2
  /-- Target wires. -/
  targets : Fin gate.arity ↪ Fin n

/-- The matrix of an instruction on the whole register. -/
def AnyInstr.matrix {n : ℕ} (i : AnyInstr n) : Matrix (Basis n) (Basis n) ℂ :=
  Matrix.of fun y x =>
    if ∀ w, (∀ a, i.targets a ≠ w) → y w = x w then
      i.gate.matrix (y ∘ i.targets) (x ∘ i.targets)
    else 0

/-- The unitary of a circuit (head of the list first). -/
def anyCircMatrix {n : ℕ} : List (AnyInstr n) → Matrix (Basis n) (Basis n) ℂ
  | [] => 1
  | g :: gs => anyCircMatrix gs * g.matrix

/-- `U` on `n` qubits is implementable by a circuit of size at most `S`: a circuit on the `n`
qubits and `a` ancillas in `|0⟩` (returned to `|0⟩`), with `a` plus the number of gates at most
`S`, acts as `U`. -/
def ImplementsWithin {n : ℕ} (U : Matrix (Basis n) (Basis n) ℂ) (S : ℝ) : Prop :=
  ∃ (a : ℕ) (c : List (AnyInstr (n + a))), ((a + c.length : ℕ) : ℝ) ≤ S ∧
    ∀ ψ : Ket n, act (anyCircMatrix c) (tensorKet ψ (ketB (zeroBasis a))) =
      tensorKet (act U ψ) (ketB (zeroBasis a))

/-- The coherent test of a projector `P` on `n` qubits, with flag qubit `n`:
`|ψ⟩|b⟩ ↦ (P|ψ⟩)|b ⊕ 1⟩ + ((I − P)|ψ⟩)|b⟩`. -/
def coherentTest {n : ℕ} (P : Matrix (Basis n) (Basis n) ℂ) :
    Matrix (Basis (n + 1)) (Basis (n + 1)) ℂ :=
  Matrix.of fun y z =>
    (if sndPart y 0 = !(sndPart z 0) then P (fstPart y) (fstPart z) else 0) +
      (if sndPart y 0 = sndPart z 0 then (1 - P) (fstPart y) (fstPart z) else 0)

/-- The operator norm on `ℂ^ι` with the Euclidean norm. -/
def opNorm {ι : Type} [Fintype ι] [DecidableEq ι] (K : Matrix ι ι ℂ) : ℝ :=
  ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι) K‖

/-- `(⟨0|_C ⊗ Π_out) W (|0⟩_C ⊗ Π_in)` for `W` on `n + 1` qubits, `C` the last qubit. -/
def blockZero {n : ℕ} (W : Matrix (Basis (n + 1)) (Basis (n + 1)) ℂ)
    (Pin Pout : Matrix (Basis n) (Basis n) ℂ) : Matrix (Basis n) (Basis n) ℂ :=
  Pout * (Matrix.of fun y z => W (Fin.snoc (α := fun _ => Bool) y false)
    (Fin.snoc (α := fun _ => Bool) z false)) * Pin

end QMACollapse

end


