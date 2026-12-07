-- Prove2me | Definitions.hex_9a.hex_ab.Def_CliffStabSim_Update_Proxy
-- name    : CliffStabSim_Update_Proxy
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:46:29.321996+00:00
-- url     : https://prove2.me/theorems/9aab3b47-90c4-55e9-a9ba-25ea50b95a75
-- title:
--   Valid Pauli proxies, frame-state execution and the Pauli-proxy measurements of Algorithm 1
-- statement:
--   Objects of Sec. VII for an admissible factorization with generators $G_1,\dots,G_n$.
--
--   1. **Valid Pauli proxies** (Eqs. (152)-(154)). Hermitian Pauli operators $\hat P_{G_1},\dots,\hat P_{G_n}$ such that for every possible Pauli dressing $D\in\mathcal D$, $[G_j,D]=\lambda I$ and $[\hat P_{G_j},D]=\lambda I$ with the same $\lambda\in\{\pm1\}$ (Eq. (153)); $[\hat P_{G_i},\hat P_{G_j}]=I$ (Eq. (154)); and the proxies are independent (no nontrivial product $\prod_j\hat P_{G_j}^{m_j}$ is a multiple of $I$).
--   2. **Measurement-conjugated picture** (Eqs. (145), (149), (113)). With accumulated error $E$, measuring an effectively measured operator $M$ of $G_j$ on $E\psi$ is measuring $\tilde M=E^\dagger ME=D_MG_j$, $D_M:=E^\dagger MEG_j^\dagger$, on $\psi$. Its **Pauli-proxy version** is $\hat P_{\tilde M}=D_M\hat P_{G_j}$ (p. 24).
--   3. **Frame-state execution** (Sec. VII A). The frame state stays error-free; errors accumulate into $E$; a measurement measures $E^\dagger ME$ on the frame state (Eq. (148)). The frame generators are kept as words $c\,\tilde G_1\cdots\tilde G_s$ in Pauli-dressed original generators $\tilde G_k=D_kG_{i_k}$, updated by the pivot rule; their proxy versions are $c\prod_kD_k\hat P_{G_{i_k}}$ (Eq. (160)).
--   4. **Protocols and Algorithm 1.** A protocol is a list of steps, each a Pauli-or-hook data error or a measurement of an effectively measured operator of some $G_j$. For outcomes $b_1,b_2,\dots$ the noisy protocol has outcome probability $\|\Pi_{b_k}(M_k)\cdots E\,\Pi_{b_1}(M_1)\cdots\psi_0\|^2$; Algorithm 1 instead accumulates the errors and measures the Pauli-proxy versions $D_{M_k}\hat P_{G_{j_k}}$, one after another, on a Pauli-stabilizer state $\varphi_0$.
--
--   These are the objects of the Pauli-proxy reduction from the Clifford-stabilizer simulation to an ordinary Clifford simulation.
--
--   **Formalization Note** The source asks for "independent Pauli operators" without fixing their phases; since the proxies must stabilize the input Pauli-stabilizer state of Algorithm 1, they are taken Hermitian. Outcome probabilities are squared norms of the unnormalized sequential projections (`noisyAmp`, `proxyAmp`); a missing outcome gives the zero vector on both sides.
-- source:
--   Takada, Bartlett, Williamson, Exact efficient simulation of noisy logical magic states using Clifford stabilizers, arXiv:2609.16929v1, Sec. VII A, Eqs. (145)-(151), p. 22; Sec. VII B, Eqs. (152)-(154), (160), pp. 23-24; Sec. VII C, Algorithm 1, p. 24

import Mathlib
import Definitions.hex_8c.hex_eb.Def_CliffStabSim_Update_Protocol

open Matrix

/-!
arXiv:2609.16929v1, Sec. VII A-C, pp. 22-24: the measurement-conjugated picture (Eqs. (145)-(151)),
valid sets of Pauli proxies (Eqs. (152)-(154)), the frame-state execution, and the operator-level
Algorithm 1: a protocol (data errors and noisy protocol measurements), its outcome amplitudes, and
the Pauli-proxy measurements on a Pauli-stabilizer state.
-/

namespace CliffStabSim.Update

variable {n : ℕ}

/-- A valid set of Pauli proxies `P̂_{G_1}, …, P̂_{G_n}` of the original generators (Sec. VII B,
p. 23): Hermitian Pauli operators such that
1. (Eq. (153)) for every possible Pauli dressing `D ∈ D`, `[G_j, D] = λ I` and `[P̂_{G_j}, D] = λ I`
   with the same `λ ∈ {±1}`;
2. (Eq. (154)) `[P̂_{G_i}, P̂_{G_j}] = I` for all `i, j`;
3. the proxies are independent: no nontrivial ordered product `∏_j P̂_{G_j}^{m_j}` is a multiple
   of the identity. -/
def IsValidProxySet (F : FactoredGens n) (P : Fin n → Op n) : Prop :=
  (∀ j, IsPauli (P j) ∧ (P j)ᴴ = P j) ∧
    (∀ j, ∀ D ∈ dressings F,
      (gcomm (F.gen j) D = 1 ∨ gcomm (F.gen j) D = -1) ∧ gcomm (P j) D = gcomm (F.gen j) D) ∧
    (∀ i j, gcomm (P i) (P j) = 1) ∧
    (∀ m : Fin n → ZMod 2, (∃ c : ℂ, orderedProd P m = c • (1 : Op n)) → m = 0)

/-- One step of a protocol: a data error `E`, or a protocol measurement of the generator `G_j`
whose effectively measured operator is `M` (Eq. (127)). -/
inductive PStep (n : ℕ) where
  | err (E : Op n)
  | meas (j : Fin n) (M : Op n)

/-- A step is admissible for the factorization `F`: errors are Pauli-or-hook errors, and the
measured operator of a measurement of `G_j` is one of its effectively measured operators. -/
def PStep.Valid (F : FactoredGens n) : PStep n → Prop
  | PStep.err E => E ∈ dataErrors F
  | PStep.meas j M => M ∈ effMeasuredOf F j

/-- The unnormalized post-measurement vector of the noisy protocol for a list of outcomes
(one per measurement step, `false ↦ +1`): errors act on the state, each measurement applies
`Π_b(M)`. Its squared norm is the Born probability of that outcome sequence. A missing outcome
gives `0`. -/
noncomputable def noisyAmp : List (PStep n) → List Bool → Vec n → Vec n
  | [], _, v => v
  | PStep.err E :: s, bs, v => noisyAmp s bs (E *ᵥ v)
  | PStep.meas _ M :: s, b :: bs, v => noisyAmp s bs (proj b M *ᵥ v)
  | PStep.meas _ _ :: _, [], _ => 0

/-- Measurement-conjugated picture (Eqs. (145), (149), (113)): with accumulated error `E`, the
noisy measurement of `M` (an effectively measured operator of `G_j`) is the measurement of
`M̃ = E† M E = D_M G_j`, `D_M := E† M E G_j†`; its Pauli-proxy version is `P̂_{M̃} = D_M P̂_{G_j}`
(p. 24). -/
def proxyOp (F : FactoredGens n) (P : Fin n → Op n) (E M : Op n) (j : Fin n) : Op n :=
  (Eᴴ * M * E * (F.gen j)ᴴ) * P j

/-- Algorithm 1 (operator level): the unnormalized vector of the Pauli-proxy measurements for a
list of outcomes. Errors are accumulated (`E ↦ E' E`) instead of applied; each measurement step
measures the Pauli-proxy version `proxyOp F P E M j` on the Pauli-stabilizer state. -/
noncomputable def proxyAmp (F : FactoredGens n) (P : Fin n → Op n) :
    List (PStep n) → Op n → List Bool → Vec n → Vec n
  | [], _, _, v => v
  | PStep.err E' :: s, E, bs, v => proxyAmp F P s (E' * E) bs v
  | PStep.meas j M :: s, E, b :: bs, v => proxyAmp F P s E bs (proj b (proxyOp F P E M j) *ᵥ v)
  | PStep.meas _ _ :: _, _, [], _ => 0

/-- A current frame stabilizer generator `G'^fr = c · G̃_1 ⋯ G̃_s` written as a word in
Pauli-dressed original generators `G̃_k = D_k G_{i_k}` (Sec. VII A, p. 22). -/
structure FrameWord (n : ℕ) where
  /-- The overall sign or phase `c`. -/
  coeff : ℂ
  /-- The letters `(D_k, i_k)`, in product order. -/
  letters : List (Op n × Fin n)

/-- The operator `c ∏_k D_k G_{i_k}` of a frame word. -/
def FrameWord.op (F : FactoredGens n) (w : FrameWord n) : Op n :=
  w.coeff • (w.letters.map (fun x => x.1 * F.gen x.2)).prod

/-- The Pauli-proxy version `c ∏_k D_k P̂_{G_{i_k}}` of a frame word (Eq. (160)). -/
def FrameWord.proxy (P : Fin n → Op n) (w : FrameWord n) : Op n :=
  w.coeff • (w.letters.map (fun x => x.1 * P x.2)).prod

open Classical in
/-- The pivot update (Eqs. (106)-(107)) on frame words, for the conjugated measured operator
`M̃ = E† M E = D_M G_j`, outcome `(-1)^b` and pivot `p`. -/
noncomputable def framePivot (F : FactoredGens n) (W : Fin n → FrameWord n) (E M : Op n)
    (j p : Fin n) (b : Bool) (ψ : Vec n) : Fin n → FrameWord n :=
  fun k =>
    if k = p then ⟨sgn b, [(Eᴴ * M * E * (F.gen j)ᴴ, j)]⟩
    else if EffAnti (Eᴴ * M * E) ((W k).op F) ψ then
      ⟨(W k).coeff * (W p).coeff, (W k).letters ++ (W p).letters⟩
    else W k

/-- The frame-state execution of the measurement-conjugated picture (Sec. VII A): the frame state
`ψ^fr`, the current frame generators (as words) and the accumulated error `E`. Errors only
accumulate; a measurement of an effectively measured operator `M` of `G_j` measures
`E† M E` on the frame state (Eq. (148)) and updates the frame generators by the pivot rule
when some frame generator effectively anticommutes with it. -/
inductive FrameReach (F : FactoredGens n) (ψ₀ : Vec n) :
    Vec n → (Fin n → FrameWord n) → Op n → Prop
  | init : FrameReach F ψ₀ ψ₀ (fun j => ⟨1, [(1, j)]⟩) 1
  | error {ψ : Vec n} {W : Fin n → FrameWord n} {E E' : Op n} :
      FrameReach F ψ₀ ψ W E → E' ∈ dataErrors F → FrameReach F ψ₀ ψ W (E' * E)
  | measRandom {ψ : Vec n} {W : Fin n → FrameWord n} {E M : Op n} {j p : Fin n} {b : Bool} :
      FrameReach F ψ₀ ψ W E → M ∈ effMeasuredOf F j → Mᴴ = M →
      EffAnti (Eᴴ * M * E) ((W p).op F) ψ → bornProb b (Eᴴ * M * E) ψ ≠ 0 →
      FrameReach F ψ₀ (postState b (Eᴴ * M * E) ψ) (framePivot F W E M j p b ψ) E
  | measOther {ψ : Vec n} {W : Fin n → FrameWord n} {E M : Op n} {j : Fin n} {b : Bool} :
      FrameReach F ψ₀ ψ W E → M ∈ effMeasuredOf F j → Mᴴ = M →
      (∀ k, ¬ EffAnti (Eᴴ * M * E) ((W k).op F) ψ) → bornProb b (Eᴴ * M * E) ψ ≠ 0 →
      FrameReach F ψ₀ (postState b (Eᴴ * M * E) ψ) W E

end CliffStabSim.Update


