-- Prove2me | Definitions.hex_13.hex_e4.Def_HarrowThesis_Tradeoffs_States
-- name    : HarrowThesis_Tradeoffs_States
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T15:22:58.196167+00:00
-- url     : https://prove2.me/theorems/13e47bb7-c1cb-502f-ae28-d83f585fd16c
-- title:
--   Purifications, instruments, ensembles of operations and isometries, QP extensions, the output states σ of Chapter 4 and tensor powers of a bipartite state
-- statement:
--   - A probability vector is a nonnegative vector summing to one. $|\psi\rangle\langle\psi|$ is the projector of a vector $\psi$.
--   - **Purification** (p. 23): $|\psi\rangle\langle\psi|^{ABE}\supseteq\rho^{AB}$ means $\psi\in\mathbb C^{A\times B\times E}$ is a unit vector and $\operatorname{Tr}_E|\psi\rangle\langle\psi|=\rho$.
--   - **Instrument** $\mathbb T:A\to A'X$ (p. 22): an ordered family $(\mathcal T_x)_x$ of completely positive maps $A\to A'$ adding up to a trace-preserving map; it maps $\rho$ to $\sum_x|x\rangle\langle x|^X\otimes\mathcal T_x(\rho)$.
--   - **Ensemble of operations** $(p_x,\mathcal E_x)$, $\mathcal E_x:A\to A'$ (p. 22): a probability vector and CPTP maps. **Ensemble of isometries** $(p_x,U_x)$, $U_x:A\to A'E'$ (pp. 23–24): a probability vector and isometries ($U_x^\dagger U_x=1$, acting as $\rho\mapsto U_x\rho U_x^\dagger$).
--   - **Instrument with pure quantum output** $\mathbb T':A\to A'E'X$ (Eq. (4.20)): $\mathcal T_x(\rho)=K_x\rho K_x^\dagger$ with $K_x:A\to A'E'$ and $\sum_xK_x^\dagger K_x=1$.
--   - **QP extension** (pp. 23–24, Theorem 4.4): $\widetilde{\mathbb T}:A\to A'E'X$, $\widetilde{\mathbb T}(\rho)=\sum_x|x\rangle\langle x|^X\otimes V_x\rho V_x^\dagger$ with $V_x:A\to A'E'$, extends the instrument $\mathbb T$ if $\operatorname{Tr}_{E'}(V_x\rho V_x^\dagger)=\mathcal T_x(\rho)$ for every $x$ and every $\rho$.
--   - For maps $\mathcal M_x:A\to P$ and a state $\psi$ on $A\times R$, the **output state** is $\sigma^{XPR}=\sum_x|x\rangle\langle x|^X\otimes(\mathcal M_x\otimes\mathrm{id}_R)(\psi)$ on $X\times(P\times R)$. With $\mathcal M_x=p_x\mathcal E_x$ it is (4.6), with $\mathcal M_x=p_xU_x(\cdot)U_x^\dagger$ it is (4.9), with an instrument it is (4.14), (4.20) and $\widetilde{\mathbb T}(\psi)$.
--   - `envUnit` views a state on $A\times B$ as a state on $A\times(B\times E)$ with a one-dimensional $E$.
--   - The tensor power $(\rho^{AB})^{\otimes l}$ is the bipartite state on $A^lB^l$ (Alice holds $A^l$, Bob $B^l$) with entries $\prod_t\rho_{(a_t,b_t),(a'_t,b'_t)}$.
-- source:
--   Harrow, Applications of coherent classical communication and the Schur transform to quantum information theory, arXiv:quant-ph/0512255v1, §1.1.1, pp. 22–24 (instruments, ensembles, CP and QP formalisms, purifications), and §4.2, pp. 104–109 (states (4.6), (4.9), (4.14), (4.20))

import Mathlib
import Definitions.hex_21.hex_80.Def_HarrowThesis_Tradeoffs_Entropy
import Definitions.hex_65.hex_3c.Def_QuantumInfo_Channels_Unbundled
import Definitions.hex_08.hex_3a.Def_HarrowThesis_UnitaryGates_Entropy

/-!
# Purifications, instruments, ensembles and the states σ of Chapter 4

Harrow, arXiv:quant-ph/0512255v1, §1.1.1 (pp. 22–24: instruments, ensembles of operations, the CP
and QP formalisms, extensions and purifications) and §4.2 (pp. 104–109: the states (4.6), (4.9),
(4.14), (4.20) and the QP extension of a remote instrument in Theorem 4.4).
A quantum operation `A → A′` is a `MatrixMap A A′ ℂ` (Schrödinger picture); an isometry
`U : A → A′E′` is a matrix `U : Matrix (A′ × E′) A ℂ` with `U†U = 1`, acting by `ρ ↦ UρU†`
(`MatrixMap.conj U`).
-/

open scoped Matrix ComplexOrder MatrixMap

namespace HarrowThesis.Tradeoffs

/-- The projector `|ψ⟩⟨ψ|` of a vector `ψ ∈ ℂ^Y`. -/
def pureProj {Y : Type} (ψ : Y → ℂ) : Matrix Y Y ℂ :=
  fun i j => ψ i * star (ψ j)

/-- `|ψ⟩⟨ψ|^{ABE} ⊇ ρ^{AB}` (p. 23): `ψ ∈ ℂ^{A × (B × E)}` is a unit vector (a pure state) and its
restriction to `AB`, `Tr_E |ψ⟩⟨ψ|`, is `ρ`; i.e. `ψ` is a **purification** of `ρ` on the
environment `E`. -/
def IsPurification {A B E : Type} [Fintype A] [Fintype B] [Fintype E]
    (ψ : A × (B × E) → ℂ) (ρ : Matrix (A × B) (A × B) ℂ) : Prop :=
  ∑ i, Complex.normSq (ψ i) = 1 ∧
    ∀ i j : A × B, ρ i j = ∑ e, ψ (i.1, (i.2, e)) * star (ψ (j.1, (j.2, e)))

/-- An **instrument** `T : A → A′X` (a `{q → cq}` entity, p. 22): an ordered family `(T_x)_x` of
completely positive maps `A → A′` that add up to a CPTP map. It maps `ρ` to
`Σ_x |x⟩⟨x|^X ⊗ T_x(ρ)`. -/
def IsInstrument {X A A' : Type} [Fintype X] [Fintype A] [Fintype A'] [DecidableEq A]
    (T : X → MatrixMap A A' ℂ) : Prop :=
  (∀ x, (T x).IsCompletelyPositive) ∧ (∑ x, T x).IsTracePreserving

/-- An **ensemble of operations** `(p_x, E_x)_x`, `E_x : A → A′` (p. 22): a probability vector
`p` and CPTP maps `E_x`. -/
def IsEnsembleOps {X A A' : Type} [Fintype X] [Fintype A] [Fintype A'] [DecidableEq A]
    (p : X → ℝ) (E : X → MatrixMap A A' ℂ) : Prop :=
  HarrowThesis.UnitaryGates.IsProb p ∧ ∀ x, HarrowThesis.Resources.IsOperation (E x)

/-- An **ensemble of isometries** `(p_x, U_x)_x`, `U_x : A → A′E′` (pp. 23–24, Eq. (4.9)): a
probability vector `p` and isometries `U_x` (`U_x†U_x = 1`). -/
def IsEnsembleIsom {X A A' E' : Type} [Fintype X] [Fintype A] [Fintype A'] [Fintype E']
    [DecidableEq A] (p : X → ℝ) (U : X → Matrix (A' × E') A ℂ) : Prop :=
  HarrowThesis.UnitaryGates.IsProb p ∧ ∀ x, (U x)ᴴ * U x = 1

/-- An **instrument with pure quantum output** `T : A → A′E′X` (Eq. (4.20), p. 109): every
`T_x` has a single Kraus operator, `T_x(ρ) = K_x ρ K_x†` with `K_x : A → A′E′`, and
`Σ_x K_x†K_x = 1` (the `T_x` add up to a CPTP map). The instrument is `x ↦ MatrixMap.conj (K x)`. -/
def IsPureOutputInstrument {X A A' E' : Type} [Fintype X] [Fintype A] [Fintype A'] [Fintype E']
    [DecidableEq A] (K : X → Matrix (A' × E') A ℂ) : Prop :=
  ∑ x, (K x)ᴴ * K x = 1

/-- `T̃ : A → A′E′X` is a **QP extension** of the instrument `T : A → A′X` (pp. 23–24 and
Theorem 4.4): in the QP formalism an instrument is an isometry `A → A′E′E_X` followed by the
completely dephasing operation `E_X → X`, i.e. `T̃(ρ) = Σ_x |x⟩⟨x|^X ⊗ V_x ρ V_x†` with
`V_x : A → A′E′`, and tracing out `E′` gives back `T`: `Tr_{E′}(V_x ρ V_x†) = T_x(ρ)` for all
`x` and all `ρ`. -/
def IsQPExtension {X A A' E' : Type} [Fintype A] [Fintype A'] [Fintype E']
    (V : X → Matrix (A' × E') A ℂ) (T : X → MatrixMap A A' ℂ) : Prop :=
  ∀ x (ρ : Matrix A A ℂ), HarrowThesis.Resources.ptraceSnd (MatrixMap.conj (V x) ρ) = T x ρ

/-- The classical–quantum output state of a family of maps `M_x : A → P` applied to the `A` part
of a state `ψ` on `A × R`:
`σ^{X P R} = Σ_x |x⟩⟨x|^X ⊗ (M_x ⊗ id_R)(ψ^{AR})`, on the layout `X × (P × R)`.
With `M_x = p_x E_x` this is (4.6); with `M_x = p_x U_x(·)U_x†` it is (4.9); with an instrument
`M_x = T_x` it is (4.14), (4.20) and `T̃(ψ)` of Theorem 4.4. -/
noncomputable def instrState {X A P R : Type} [Fintype A] [Fintype P] [Fintype R] [DecidableEq A]
    [DecidableEq R] [DecidableEq X] (M : X → MatrixMap A P ℂ) (ψ : Matrix (A × R) (A × R) ℂ) :
    Matrix (X × (P × R)) (X × (P × R)) ℂ :=
  fun i j => if i.1 = j.1 then ((M i.1 ⊗ₖₘ MatrixMap.id R ℂ) ψ) i.2 j.2 else 0

/-- A state `ρ^{AB}` viewed on `A × (B × E)` with a trivial (one-dimensional) environment
`E = Unit`, so that the state (4.6), which has no environment, sits on the common layout. -/
def envUnit {A B : Type} (ρ : Matrix (A × B) (A × B) ℂ) :
    Matrix (A × (B × Unit)) (A × (B × Unit)) ℂ :=
  ρ.submatrix (fun i => (i.1, i.2.1)) (fun i => (i.1, i.2.1))

/-- The tensor power `(ρ^{AB})^{⊗l}` of a bipartite state as a bipartite state on
`A^l B^l` (Alice holds `A^l = (Fin l → A)`, Bob `B^l`):
`(ρ^{⊗l})_{(a,b),(a',b')} = Π_{t} ρ_{(a_t,b_t),(a'_t,b'_t)}`. -/
def bipPow {A B : Type} (ρ : Matrix (A × B) (A × B) ℂ) (l : ℕ) :
    Matrix ((Fin l → A) × (Fin l → B)) ((Fin l → A) × (Fin l → B)) ℂ :=
  fun i j => ∏ t, ρ (i.1 t, i.2 t) (j.1 t, j.2 t)

end HarrowThesis.Tradeoffs


