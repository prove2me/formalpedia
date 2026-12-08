-- Prove2me | Definitions.hex_57.hex_1e.Def_InfoPotentialQIC_AND
-- name    : InfoPotentialQIC_AND
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:19:26.715252+00:00
-- url     : https://prove2.me/theorems/571ea353-d36b-5125-b606-aa43e3516985
-- title:
--   AND, $\mu_0$, $\mu_p$, the reference $\alpha$, $\gamma_\varepsilon$, set disjointness, product distributions, and the corrected final states of Section 6
-- statement:
--   **Definition 2.14.** $\mathrm{AND}(x,y)=x\wedge y$; $\mu_0$ is uniform on $\{00,01,10\}$; $\mu_p=(1-p)\mu_0+p\,\delta_{11}$; the fixed reference state is $\alpha=\tfrac23|0\rangle\langle0|+\tfrac13|1\rangle\langle1|$. $\gamma_\varepsilon=1-2\sqrt{\varepsilon(1-\varepsilon)}$.
--
--   **Definition 2.16.** $\mathrm{DISJ}_n(x,y)=1$ iff $x_jy_j=0$ for every $j\in\{1,\dots,n\}$. The product distribution is $\nu^{\otimes k}(x,y)=\prod_j\nu(x(j),y(j))$.
--
--   **Section 6.1.** For a safe protocol with final workspace states $|\psi_{xy}\rangle_{AB}$ and unitaries $U_A$, $U_B$ on the final workspaces, the corrected vectors are $\theta=\psi_{00}$, $\eta=(I\otimes U_B)\psi_{01}$, $\zeta=(U_A\otimes I)\psi_{10}$, $\xi=(U_A\otimes U_B)\psi_{11}$ (Alice applies $U_A$ iff $x=1$, Bob $U_B$ iff $y=1$). $\rho^{xy}_B=\operatorname{Tr}_A|\psi_{xy}\rangle\langle\psi_{xy}|$, $\rho^{xy}_A=\operatorname{Tr}_B|\psi_{xy}\rangle\langle\psi_{xy}|$; $I(X:B\mid Y=0)$ is the mutual information of $\tfrac12|0\rangle\langle0|\otimes\rho^{00}_B+\tfrac12|1\rangle\langle1|\otimes\rho^{10}_B$ and $I(Y:A\mid X=0)$ that of $\tfrac12|0\rangle\langle0|\otimes\rho^{00}_A+\tfrac12|1\rangle\langle1|\otimes\rho^{01}_A$. The final state $\rho_r(p)$ of the corrected protocol and the initial state $\rho_0(p)$ under $\mu_p$ are reduced to $T=R_X$, $K=R_YYB$; $\hat\rho_j(p)=\operatorname{Tr}_{XAB}\rho_j(p)$ is the state on $T\otimes Q$, $Q=\operatorname{span}\{|00\rangle,|11\rangle\}\subset R_YY$ with basis $|0\rangle_Q=|00\rangle$, $|1\rangle_Q=|11\rangle$ (Section 6.2).
--
--   **Formalization Note** Bits are `Bool` with $0=$ `false`. $\mathrm{DISJ}_n$ outputs `true` on disjoint inputs. Restricting $R_YY$ to $Q$ keeps the entries with $R_Y=Y$; for a safe protocol the state is supported there.
-- source:
--   Yao and Zhou, Information Potential: A Variational Approach to Quantum Information Complexity, arXiv:2609.39328v2, Definitions 2.14–2.16, p. 9; Section 6.1, pp. 19–20; Section 6.2, p. 21; Section 7.2, p. 24

import Mathlib
import Definitions.hex_8a.hex_dd.Def_InfoPotentialQIC_Protocol

/-!
# AND, `μ₀`, `μ_p`, the reference `α`, set disjointness, product distributions, and the final-state
objects of Section 6.1

Yao and Zhou, arXiv:2609.39328v2, Definitions 2.14–2.16 (p. 9), Section 6 (pp. 18–22) and
Section 7.2 (p. 24). Bits are `Bool` with `0 = false`, `1 = true`.
-/

open Matrix ComplexConjugate
open scoped ComplexOrder Kronecker

noncomputable section

namespace InfoPotentialQIC

/-- `AND(x, y) = x ∧ y` (Definition 2.14). -/
def AND (x y : Bool) : Bool := x && y

/-- `μ₀`: uniform on `{00, 01, 10}` (Definition 2.14). -/
def mu0 : Bool × Bool → ℝ := fun xy => if xy = (true, true) then 0 else 1 / 3

/-- `μ_p = (1 − p) μ₀ + p δ₁₁` (Definition 2.14). -/
def muP (p : ℝ) : Bool × Bool → ℝ :=
  fun xy => (1 - p) * mu0 xy + p * (if xy = (true, true) then 1 else 0)

/-- The fixed reference state `α = (2/3)|0⟩⟨0| + (1/3)|1⟩⟨1|` on `T = R_X` (Definition 2.14). -/
def alphaAND : Matrix Bool Bool ℂ := Matrix.diagonal (fun b => if b then (1 / 3 : ℂ) else 2 / 3)

/-- `γ_ε = 1 − 2 √(ε(1 − ε))` (Lemma 4.3, Section 6). -/
def gammaErr (ε : ℝ) : ℝ := 1 - 2 * Real.sqrt (ε * (1 - ε))

/-- Set disjointness (Definition 2.16): `DISJ_n(x, y) = 1` iff `x_j y_j = 0` for every `j`
(`true` means disjoint). -/
def DISJ (n : ℕ) (x y : Fin n → Bool) : Bool := decide (∀ j, (x j && y j) = false)

/-- The product distribution `ν^{⊗k}` on `X^k × Y^k`: `ν^{⊗k}(x, y) = Π_j ν(x(j), y(j))`. -/
def prodDist {X Y : Type} (ν : X × Y → ℝ) (k : ℕ) : (Fin k → X) × (Fin k → Y) → ℝ :=
  fun xy => ∏ j, ν (xy.1 j, xy.2 j)

/-! ### Final workspace states and local corrections (Section 6.1) -/

/-- The vector `(U_A ⊗ U_B) ψ` on `A ⊗ B`. -/
def applyLocal {A B : Type} [Fintype A] [Fintype B] (UA : Matrix A A ℂ) (UB : Matrix B B ℂ)
    (ψ : A × B → ℂ) : A × B → ℂ :=
  fun ab => ∑ a', ∑ b', UA ab.1 a' * UB ab.2 b' * ψ (a', b')

namespace SafeProtocol

variable {O : Type}

/-- The corrected final workspace states of Lemma 6.2: on input `(x, y)` Alice applies `U_A` iff
`x = 1` and Bob applies `U_B` iff `y = 1` to the final state `ψ_xy`:
`θ = ψ₀₀`, `η = (I ⊗ U_B) ψ₀₁`, `ζ = (U_A ⊗ I) ψ₁₀`, `ξ = (U_A ⊗ U_B) ψ₁₁`. -/
def corrected (P : SafeProtocol Bool Bool O) (UA : Matrix P.steps.finA P.steps.finA ℂ)
    (UB : Matrix P.steps.finB P.steps.finB ℂ) (x y : Bool) :
    P.steps.finA × P.steps.finB → ℂ :=
  applyLocal (if x then UA else 1) (if y then UB else 1) (P.finalState x y)

/-- `ρ^{xy}_B = Tr_A |ψ_xy⟩⟨ψ_xy|`. -/
def finalB (P : SafeProtocol Bool Bool O) (x y : Bool) : Matrix P.steps.finB P.steps.finB ℂ :=
  ptraceL (pureDM (P.finalState x y))

/-- `ρ^{xy}_A = Tr_B |ψ_xy⟩⟨ψ_xy|`. -/
def finalA (P : SafeProtocol Bool Bool O) (x y : Bool) : Matrix P.steps.finA P.steps.finA ℂ :=
  ptraceR (pureDM (P.finalState x y))

/-- `I(X : B | Y = 0)` on the final state `τ^{μ₀}` (Definition 2.8): conditioned on `Y = 0`, `X` is
uniform on `{0, 1}` and Bob's workspace is `ρ^{x0}_B`; this is the mutual information of the
classical–quantum state `½|0⟩⟨0| ⊗ ρ^{00}_B + ½|1⟩⟨1| ⊗ ρ^{10}_B` (bits). -/
def infoXB_Y0 (P : SafeProtocol Bool Bool O) : ℝ :=
  mutualInfo (cqState (fun _ => (1 / 2 : ℝ)) (fun x => P.finalB x false))

/-- `I(Y : A | X = 0)` on `τ^{μ₀}`: the mutual information of
`½|0⟩⟨0| ⊗ ρ^{00}_A + ½|1⟩⟨1| ⊗ ρ^{01}_A` (bits). -/
def infoYA_X0 (P : SafeProtocol Bool Bool O) : ℝ :=
  mutualInfo (cqState (fun _ => (1 / 2 : ℝ)) (fun y => P.finalA false y))

/-- The reduced state on `T = R_X`, `K = R_Y Y B` of the coherent final state of the corrected
protocol under `μ_p` (the state `ρ_r(p)` of Section 6.2, after the local unitaries of Lemma 6.2). -/
def finalTKCorrected (P : SafeProtocol Bool Bool O) (UA : Matrix P.steps.finA P.steps.finA ℂ)
    (UB : Matrix P.steps.finB P.steps.finB ℂ) (p : ℝ) :
    Matrix (Bool × (Bool × (Bool × P.steps.finB))) (Bool × (Bool × (Bool × P.steps.finB))) ℂ :=
  Steps.cohTK (muP p) (P.corrected UA UB)

/-- The reduced state on `T = R_X`, `K = R_Y Y B₀` of the initial coherent state under `μ_p`
(`ρ_0(p)`). -/
def initTK (P : SafeProtocol Bool Bool O) (p : ℝ) :
    Matrix (Bool × (Bool × (Bool × P.B0))) (Bool × (Bool × (Bool × P.B0))) ℂ :=
  Steps.cohTK (A := P.A0) (muP p) (fun _ _ => P.θ)

end SafeProtocol

/-- From a state on `T ⊗ (R_Y ⊗ Y ⊗ B)` of a safe protocol, the `4 × 4` state on `T ⊗ Q` of
Section 6.2: trace out `B`, then restrict `R_Y Y` to `Q = span{|00⟩, |11⟩}` with basis
`|0⟩_Q = |00⟩`, `|1⟩_Q = |11⟩` (`ρ̂ = Tr_{XAB} ρ`). -/
def reduceToTQ {B : Type} [Fintype B] (ρ : Matrix (Bool × (Bool × (Bool × B)))
    (Bool × (Bool × (Bool × B))) ℂ) : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  fun tq tq' => ∑ b, ρ (tq.1, (tq.2, (tq.2, b))) (tq'.1, (tq'.2, (tq'.2, b)))

end InfoPotentialQIC


