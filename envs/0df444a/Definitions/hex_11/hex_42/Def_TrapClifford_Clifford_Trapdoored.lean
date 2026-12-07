-- Prove2me | Definitions.hex_11.hex_42.Def_TrapClifford_Clifford_Trapdoored
-- name    : TrapClifford_Clifford_Trapdoored
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:27:12.917261+00:00
-- url     : https://prove2.me/theorems/11428cf7-fbb4-5daf-af46-c500724c7291
-- title:
--   Trapdoored distributions over $\bar{\mathcal F}_n$, $\bar{\mathcal B}_n$, $\bar{\mathcal C}_n$; efficient quantum application; trapdoor records
-- statement:
--   A **Clifford sampler** is a word-RAM machine run on input $[n]$. Its output (the trapdoor) consists of quantum circuits over the basic Clifford gates $X,H,P,\mathrm{CX}$: $Q_{\mathrm{app}}$, and $Q_{\mathrm{app}^{-1}}$ when inverses are supported. These are followed by linear circuits over $\mathbb F_2$ for $\mathrm{tab}$ (and $\mathrm{tab}^{-1}$), then auxiliary words. The sampled operator is the one implemented by $Q_{\mathrm{app}}$; the distinguisher receives its explicit representation and never the trapdoor (Remark 2.3).
--
--   1. **Over $H=\bar{\mathcal F}_n$ or $\bar{\mathcal B}_n$** (Theorem 3.1). Every possible output is a correct trapdoor for some $F=F(a,b,\Gamma,\Delta)\in H$. That is, $Q_{\mathrm{app}}(|\psi\rangle\otimes|0\rangle^{\otimes r})=F|\psi\rangle\otimes|0\rangle^{\otimes r}$ up to phase for every $|\psi\rangle$, and $C_{\mathrm{tab}}$ computes $\mathrm{tab}(F,\cdot)$; with inverses, likewise for $F^{-1}$ and $\mathrm{tab}^{-1}$. The parameters $(a,b,\Gamma,\Delta)$ are computationally indistinguishable from those of $\mathrm{Unif}(H)$.
--   2. **Over $\bar{\mathcal C}_n$** (Theorem 3.2). Every possible output is a correct trapdoor for a Clifford unitary $V$ with signed tableau $(S,s)$: $Q_{\mathrm{app}}$ implements $V$ with clean ancillas, $C_{\mathrm{tab}}$ computes $p\mapsto Sp$, and $Q_{\mathrm{app}^{-1}}$ (if present) implements $V^\dagger$. The **operator marginal** (the signed tableau) is computationally indistinguishable from $\mathrm{Unif}(\bar{\mathcal C}_n)$.
--
--   **Efficiency** (p. 18). $T$-samplable means the sampler halts within $T(n)$ steps w.o.p. **$T$-efficient quantum application** means that w.o.p. the circuit uses at most $T(n)$ basic Clifford gates and at most $T(n)$ ancilla qubits. $T$-efficient $\mathrm{tab}$ means that w.o.p. the linear circuit has at most $T(n)$ gates. Depth bounds are expressed the same way.
--
--   **Trapdoor records** (p. 20). A trapdoor of $F(a,b,\Gamma,\Delta)$ with size bound $T$ consists of the vectors $a,b$, circuits for $\mathrm{app}$, $\mathrm{app}^{-1}$, $\mathrm{tab}$, $\mathrm{tab}^{-1}$, and linear circuits for $\Gamma$, $\Delta$, $\Delta^{-1}$, $\Delta^{-T}$, $\Delta^T$, all correct and of size at most $T$ (and at most $T$ ancillas). The module also fixes the shape of an output carrying the four action circuits of an operator.
-- source:
--   Hhan, Lee, Trapdoored Clifford Operators and Applications, arXiv:2610.01848v1, Section 3.2 (pp. 18–20); Section 3.3 (pp. 20–21); Remark 2.3 (p. 6)

import Mathlib
import Definitions.hex_6a.hex_0c.Def_PPADSIS_SubexpSIS_Negligible
import Definitions.hex_cc.hex_37.Def_TrapClifford_Model_RAM
import Definitions.hex_c6.hex_5e.Def_TrapClifford_Model_Quantum
import Definitions.hex_9a.hex_c5.Def_TrapClifford_Model_LinCircuit
import Definitions.hex_c4.hex_aa.Def_TrapClifford_Model_LPN
import Definitions.hex_de.hex_3b.Def_TrapClifford_Clifford_Basic

set_option autoImplicit false

open scoped ENNReal
open Matrix

namespace TrapClifford

/-!
# Trapdoored distributions over `F̄_n`, `B̄_n` and `C̄_n` (Sections 3.2, 3.3)

Hhan–Lee, arXiv:2610.01848v1, pp. 18–21. A sampler is a word-RAM machine run on input `[n]`.
Its output is the trapdoor: quantum circuits `Q_app` (and, when inverses are supported,
`Q_app⁻¹`) over the basic Clifford gates, linear circuits over `F₂` for `tab` (and `tab⁻¹`),
then auxiliary words. The operator is the one implemented by `Q_app`; the distinguisher receives
its explicit representation (the parameters `(a, b, Γ, Δ)` for `F̄_n`, `B̄_n`; the signed tableau
for `C̄_n`, Remark 2.3), never the trapdoor.
-/

/-- Decoding of a Clifford-sampler output into quantum circuits, linear circuits over `F₂` and
auxiliary words. -/
noncomputable def decodeCliff (o : List ℕ) :
    Option (List QCircuit × List (LinCircuit (ZMod 2)) × List ℕ) :=
  decodeVia (fun p : List QCircuit × List (LinCircuit (ZMod 2)) × List ℕ =>
    (p.1.length :: p.1.flatMap QCircuit.encode) ++ encodeCircuits p.2.1 ++ p.2.2) o

/-- The circuit `Q` applies `V` with clean ancillas up to phase, using only basic Clifford gates
(the "trapdoor quantum circuit" of p. 18). -/
def CliffImpl (Q : QCircuit) (n : ℕ) (V : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) : Prop :=
  Q.IsClifford ∧ ImplementsUpToPhase Q n V

/-! ## Hadamard-free distributions (Theorem 3.1) -/

/-- Correctness of a trapdoor for `F(p)`: `Q_app` implements `F(p)`, `C_tab` computes
`tab(F, ·)`; with `inv = true` also `Q_app⁻¹` implements `F(p)⁻¹` and `C_tab⁻¹` computes
`tab⁻¹(F, ·)`. -/
def HFTrapCorrect {n : ℕ} (inv : Bool) (p : HFParam n) (qs : List QCircuit)
    (ls : List (LinCircuit (ZMod 2))) : Prop :=
  ∃ (Qa : QCircuit) (Ct : LinCircuit (ZMod 2)),
    qs[0]? = some Qa ∧ ls[0]? = some Ct ∧ CliffImpl Qa n (hfUnitary p) ∧
    Ct.Computes (tabFin (tabHF p)) ∧
    (inv = true → ∃ (Qi : QCircuit) (Ci : LinCircuit (ZMod 2)),
      qs[1]? = some Qi ∧ ls[1]? = some Ci ∧ CliffImpl Qi n (hfUnitary p)⁻¹ ∧
      Ci.Computes (tabFin (tabInvHF p)))

/-- The parameters of the Hadamard-free operator implemented by the first circuit of an output
(`0` if there is none). -/
noncomputable def hfParamOf (n : ℕ) (borel : Bool) (o : List ℕ) : HFParam n :=
  open Classical in
  if h : ∃ (p : HFParam n) (qs : List QCircuit) (ls : List (LinCircuit (ZMod 2))) (aux : List ℕ)
      (Qa : QCircuit), p ∈ hfParams n borel ∧ decodeCliff o = some (qs, ls, aux) ∧
      qs[0]? = some Qa ∧ ImplementsUpToPhase Qa n (hfUnitary p)
  then Classical.choose h else (0, 0, 0, 0)

/-- **Trapdoored distribution over `H = F̄_n` (`borel = false`) or `B̄_n` (`borel = true`)**
(Theorem 3.1): every possible output of the sampler `S` on `[n]` is a correct trapdoor for some
`F(p)`, `p` a parameter of `H`, and the parameters `(a, b, Γ, Δ)` of the sampled operator are
computationally indistinguishable from those of `Unif(H)`. -/
def IsTrapHFDist (borel inv : Bool) (S : Machine) : Prop :=
  (∀ (n : ℕ) (o : List ℕ), CanOutput S.prog (wordSize S.κ n) [n] o →
    ∃ (p : HFParam n) (qs : List QCircuit) (ls : List (LinCircuit (ZMod 2))) (aux : List ℕ),
      p ∈ hfParams n borel ∧ decodeCliff o = some (qs, ls, aux) ∧ HFTrapCorrect inv p qs ls) ∧
  CompIndist (fun n g => expect S.prog (wordSize S.κ n) [n]
      (fun o => g (n :: encHF (hfParamOf n borel o))))
    (unifLaw (X := HFParam) (fun n => hfParams n borel) (fun n p => n :: encHF p))

/-! ## Clifford distributions (Theorem 3.2) -/

/-- Correctness of a trapdoor for a Clifford operator with signed tableau `τ = (S, s)`: `Q_app`
implements a unitary `V` with tableau `τ`, `C_tab` computes the action `p ↦ Sp` on Pauli labels;
with `inv = true` also `Q_app⁻¹` implements `V⁻¹ = V†`. -/
def CliffTrapCorrect {n : ℕ} (inv : Bool) (τ : SignedTableau n) (qs : List QCircuit)
    (ls : List (LinCircuit (ZMod 2))) : Prop :=
  ∃ (V : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) (Qa : QCircuit) (Ct : LinCircuit (ZMod 2)),
    V ∈ unitaryGroup (Fin n → Bool) ℂ ∧ HasTableau V τ ∧
    qs[0]? = some Qa ∧ ls[0]? = some Ct ∧ CliffImpl Qa n V ∧ Ct.Computes (tabFin τ.1) ∧
    (inv = true → ∃ Qi : QCircuit, qs[1]? = some Qi ∧ CliffImpl Qi n Vᴴ)

/-- The signed tableau of the operator implemented by the first circuit of an output (`0` if
there is none). -/
noncomputable def tabOf (n : ℕ) (o : List ℕ) : SignedTableau n :=
  open Classical in
  if h : ∃ (τ : SignedTableau n) (V : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
      (qs : List QCircuit) (ls : List (LinCircuit (ZMod 2))) (aux : List ℕ) (Qa : QCircuit),
      HasTableau V τ ∧ decodeCliff o = some (qs, ls, aux) ∧ qs[0]? = some Qa ∧
      ImplementsUpToPhase Qa n V
  then Classical.choose h else (0, 0)

/-- The input law of the operator marginal of `S`: the signed tableau, preceded by `n`. -/
noncomputable def samplerTabLaw (S : Machine) : InputLaw :=
  fun n g => expect S.prog (wordSize S.κ n) [n] (fun o => g (n :: encTableau (tabOf n o)))

/-- The input law of `Unif(C̄_n)` (signed tableau, preceded by `n`). -/
noncomputable def unifTabLaw : InputLaw :=
  unifLaw (X := SignedTableau) cliffTab (fun n τ => n :: encTableau τ)

/-- **Trapdoored Clifford distribution over `C̄_n`** (Theorem 3.2): every possible output of `S`
on `[n]` is a correct trapdoor for a Clifford operator, and the operator marginal (its signed
tableau, Remark 2.3) is computationally indistinguishable from `Unif(C̄_n)`. -/
def IsTrapCliffDist (inv : Bool) (S : Machine) : Prop :=
  (∀ (n : ℕ) (o : List ℕ), CanOutput S.prog (wordSize S.κ n) [n] o →
    ∃ (τ : SignedTableau n) (qs : List QCircuit) (ls : List (LinCircuit (ZMod 2))) (aux : List ℕ),
      τ ∈ cliffTab n ∧ decodeCliff o = some (qs, ls, aux) ∧ CliffTrapCorrect inv τ qs ls) ∧
  CompIndist (samplerTabLaw S) unifTabLaw

/-! ## Efficiency (Section 3.2, p. 18) -/

/-- `T`-samplable: `S` halts on `[n]` within `T(n)` steps with overwhelming probability. -/
def CliffSamplableIn (S : Machine) (T : ℕ → ℝ) : Prop :=
  ∃ μ : ℕ → ℝ, PPADSIS.SubexpSIS.Negligible μ ∧
    ∀ n, 1 - μ n ≤ (S.probWithin n [n] ⌊T n⌋₊ (fun _ => True)).toReal

/-- With overwhelming probability the output satisfies `E`. -/
def CliffWOP (S : Machine) (E : ℕ → List QCircuit → List (LinCircuit (ZMod 2)) → Prop) : Prop :=
  ∃ μ : ℕ → ℝ, PPADSIS.SubexpSIS.Negligible μ ∧
    ∀ n, 1 - μ n ≤ (prob S.prog (wordSize S.κ n) [n] (fun o =>
      ∃ (qs : List QCircuit) (ls : List (LinCircuit (ZMod 2))) (aux : List ℕ),
        decodeCliff o = some (qs, ls, aux) ∧ E n qs ls)).toReal

/-- **`T`-efficient quantum application** of the `i`-th quantum circuit: with overwhelming
probability it uses at most `T(n)` basic Clifford gates and at most `T(n)` ancilla qubits. -/
def QAppEfficientIn (S : Machine) (i : ℕ) (T : ℕ → ℝ) : Prop :=
  CliffWOP S fun n qs _ => ∃ Q : QCircuit, qs[i]? = some Q ∧ (Q.size : ℝ) ≤ T n ∧
    ((Q.nq - n : ℕ) : ℝ) ≤ T n

/-- `T`-efficient classical evaluation of the `i`-th linear circuit (`tab`, `tab⁻¹`): with
overwhelming probability its size is at most `T(n)` (Definition 2.2). -/
def TabEfficientIn (S : Machine) (i : ℕ) (T : ℕ → ℝ) : Prop :=
  CliffWOP S fun n _ ls => ∃ C : LinCircuit (ZMod 2), ls[i]? = some C ∧ (C.size : ℝ) ≤ T n

/-- With overwhelming probability the `i`-th quantum circuit has depth at most `D(n)`. -/
def QDepthIn (S : Machine) (i : ℕ) (D : ℕ → ℝ) : Prop :=
  CliffWOP S fun n qs _ => ∃ Q : QCircuit, qs[i]? = some Q ∧ (Q.depth : ℝ) ≤ D n

/-- The `Õ(f)` guarantees of Theorems 3.1, 3.2: `Õ(f)`-samplable, `Õ(f)`-efficient quantum
application and classical `tab` (and, with `inv = true`, the same for `app⁻¹` and `tab⁻¹`). -/
def CliffTildeBounds (inv : Bool) (S : Machine) (f : ℕ → ℝ) : Prop :=
  ∃ C K : ℕ,
    CliffSamplableIn S (fun n => C * f n * polylog K n) ∧
    QAppEfficientIn S 0 (fun n => C * f n * polylog K n) ∧
    TabEfficientIn S 0 (fun n => C * f n * polylog K n) ∧
    (inv = true → QAppEfficientIn S 1 (fun n => C * f n * polylog K n) ∧
      TabEfficientIn S 1 (fun n => C * f n * polylog K n))

/-! ## Trapdoors of Hadamard-free operators (Section 3.2, inversion and composition) -/

/-- A full trapdoor of a Hadamard-free operator `F(a, b, Γ, Δ)` as used on p. 20: the Pauli
vectors `a, b`, circuits for `app`, `app⁻¹`, `tab`, `tab⁻¹`, and linear circuits for the matrix
actions of `Γ`, `Δ`, `Δ⁻¹`, `Δ^{−T}` and `Δᵀ`. -/
structure HFTrap where
  a : List (ZMod 2)
  b : List (ZMod 2)
  qApp : QCircuit
  qInv : QCircuit
  cTab : LinCircuit (ZMod 2)
  cTabInv : LinCircuit (ZMod 2)
  cGam : LinCircuit (ZMod 2)
  cDel : LinCircuit (ZMod 2)
  cDelInv : LinCircuit (ZMod 2)
  cDelInvT : LinCircuit (ZMod 2)
  cDelT : LinCircuit (ZMod 2)

/-- The linear circuits of a trapdoor. -/
def HFTrap.linCircuits (t : HFTrap) : List (LinCircuit (ZMod 2)) :=
  [t.cTab, t.cTabInv, t.cGam, t.cDel, t.cDelInv, t.cDelInvT, t.cDelT]

/-- `t` is a trapdoor for `F(p)` with circuit-size bound `T`: every component is correct, every
circuit has at most `T` gates and the quantum circuits at most `T` ancillas. -/
def HFTrap.IsFor {n : ℕ} (t : HFTrap) (p : HFParam n) (T : ℝ) : Prop :=
  t.a = List.ofFn p.1 ∧ t.b = List.ofFn p.2.1 ∧
  CliffImpl t.qApp n (hfUnitary p) ∧ CliffImpl t.qInv n (hfUnitary p)⁻¹ ∧
  t.cTab.Computes (tabFin (tabHF p)) ∧ t.cTabInv.Computes (tabFin (tabInvHF p)) ∧
  t.cGam.Computes p.2.2.1 ∧ t.cDel.Computes p.2.2.2 ∧ t.cDelInv.Computes p.2.2.2⁻¹ ∧
  t.cDelInvT.Computes (p.2.2.2⁻¹)ᵀ ∧ t.cDelT.Computes p.2.2.2ᵀ ∧
  (t.qApp.size : ℝ) ≤ T ∧ (t.qInv.size : ℝ) ≤ T ∧
  ((t.qApp.nq - n : ℕ) : ℝ) ≤ T ∧ ((t.qInv.nq - n : ℕ) : ℝ) ≤ T ∧
  ∀ C ∈ t.linCircuits, (C.size : ℝ) ≤ T

/-- Word encoding of a trapdoor. -/
noncomputable def HFTrap.encode (t : HFTrap) : List ℕ :=
  (t.a.length :: t.a.map fcode) ++ (t.b.length :: t.b.map fcode) ++ t.qApp.encode ++
    t.qInv.encode ++ encodeCircuits t.linCircuits

/-- The four action circuits `(app, app⁻¹, tab, tab⁻¹)` of an operator `G = F(p')` up to phase,
encoded as a Clifford-sampler output with two quantum and two linear circuits. -/
def ActionCircuitsFor {n : ℕ} (G : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
    (tab tabInv : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (ZMod 2)) (T : ℝ) (o : List ℕ) : Prop :=
  ∃ (Qa Qi : QCircuit) (Ct Ci : LinCircuit (ZMod 2)) (aux : List ℕ),
    decodeCliff o = some ([Qa, Qi], [Ct, Ci], aux) ∧
    CliffImpl Qa n G ∧ CliffImpl Qi n G⁻¹ ∧ Ct.Computes (tabFin tab) ∧ Ci.Computes (tabFin tabInv) ∧
    (Qa.size : ℝ) ≤ T ∧ (Qi.size : ℝ) ≤ T ∧ ((Qa.nq - n : ℕ) : ℝ) ≤ T ∧
    ((Qi.nq - n : ℕ) : ℝ) ≤ T ∧ (Ct.size : ℝ) ≤ T ∧ (Ci.size : ℝ) ≤ T

end TrapClifford


