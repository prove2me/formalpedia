-- Prove2me | Definitions.hex_99.hex_a6.Def_InterferenceDecision_MarkovAB
-- name    : InterferenceDecision_MarkovAB
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:46:08.098377+00:00
-- url     : https://prove2.me/theorems/99a6332d-f53e-50f4-bc69-5c970867336d
-- title:
--   A/B and A/A experiments on general finite Markov chains (Appendix A.1-A.2)
-- statement:
--   **A/B experiment** (Appendix A.1, pp. 43-46). A finite nonempty state space $S$, transition matrices $P(\cdot,\cdot|0)$, $P(\cdot,\cdot|1)$, stochastic and irreducible, and a reward $g(x,z)$. With $Z_i$ i.i.d. Bernoulli($a$), $Y_i=g(X_i,Z_i)$ and $X_{i+1}\sim P(X_i,\cdot|Z_i)$, from an arbitrary initial distribution $\mu$. $P(\cdot,\cdot|a)=aP(\cdot,\cdot|1)+(1-a)P(\cdot,\cdot|0)$ with invariant distribution $\varphi_a$; $\varphi_0,\varphi_1$ are those of $P(\cdot,\cdot|0)$, $P(\cdot,\cdot|1)$.
--
--   $GTE=\sum_x\varphi_1(x)g(x,1)-\sum_x\varphi_0(x)g(x,0)$ (29), $ADE_a=\sum_x\varphi_a(x)(g(x,1)-g(x,0))$, $m_z=\sum_x\varphi_a(x)g(x,z)$, $V(z)=\sum_x\varphi_a(x)(g(x,z)-m_z)^2$, $C_j(z,z')=E_{\nu_a}[(g(X_1,z)-m_z)(g(X_j,z')-m_{z'})\mid Z_1=z,Z_j=z']$, and
--   $$\tilde\sigma_a^2=\frac{V(0)}{1-a}+\frac{V(1)}a+2\sum_{j>1}\big[C_j(0,0)+C_j(1,1)-C_j(0,1)-C_j(1,0)\big]\quad(31),$$
--   the series read as its Cesàro sum.
--
--   **A/A experiment** (Appendix A.2, p. 50). $P(\cdot,\cdot|0)=P(\cdot,\cdot|1)=P$ and $g(x,0)=g(x,1)=g(x)$; $V=\sum_x\varphi(x)(g(x)-\sum_{x'}\varphi(x')g(x'))^2$ (34); $FPP_N=P(|\hat T_N|>\Phi_{\alpha/2})$ (37).
--
--   **Formalization Note.** $C_j$ is written by the Markov property as $\sum_{x,x'}\varphi_a(x)(g(x,z)-m_z)(P_zP_a^{j-2})(x,x')(g(x',z')-m_{z'})$. For a periodic $P(\cdot,\cdot|a)$ the terms of (31) need not tend to $0$ (two states, both $P_z$ the swap, $g(x,0)=x$, $g(x,1)=0$, $a=1/2$: $C_j(0,0)=(-1)^{j-1}/4$), so the series is read as its Cesàro sum, which exists for every finite irreducible chain and equals the ordinary sum when that converges. (37) prints $P(\hat T_N>\Phi_{\alpha/2})$; the decision rule (15) it refers to uses $|\hat T_N|$.
-- source:
--   R. Johari, H. Li, A. Murthy, G. Y. Weintraub, When Does Interference Matter? Decision-Making in Platform Experiments, arXiv:2410.06580v4, Appendix A.1-A.2, pp. 43-51

import Mathlib
import Definitions.hex_f1.hex_b6.Def_InterferenceDecision_Basic
import Definitions.hex_ce.hex_9e.Def_InterferenceDecision_FiniteChain

open Finset

/-!
# A/B and A/A experiments on general finite Markov chains (arXiv:2410.06580v4, Appendix A.1-A.2)
-/

namespace InterferenceDecision

/-- An A/B experiment between two Markov chains on a finite state space `S` (Appendix A.1,
pp. 43-45): the control and treatment transition matrices `P(·,·|0)`, `P(·,·|1)` and the reward
function `g(x, z)`; `Y_i = g(X_i, Z_i)` and, given `X_i = x`, `Z_i = z`, the next state is drawn from
`P(x, ·|z)`. -/
structure MarkovAB (S : Type*) [Fintype S] where
  /-- control transition matrix `P(·,·|0)` -/
  P0 : Matrix S S ℝ
  /-- treatment transition matrix `P(·,·|1)` -/
  P1 : Matrix S S ℝ
  /-- reward function `g(x, z)` -/
  g : S → Bool → ℝ

namespace MarkovAB

variable {S : Type*} [Fintype S] [DecidableEq S] (E : MarkovAB S)

/-- The standing assumptions of Appendix A.1: `S` is nonempty, `P(·,·|0)` and `P(·,·|1)` are
stochastic and irreducible. -/
def Valid : Prop :=
  Nonempty S ∧ IsStochastic E.P0 ∧ IsStochastic E.P1 ∧ IsIrreducible E.P0 ∧ IsIrreducible E.P1

/-- `P(·,·|z)`. -/
def Pz (z : Bool) : Matrix S S ℝ := if z then E.P1 else E.P0

/-- `P(·,·|a) = a P(·,·|1) + (1 − a) P(·,·|0)`, the transition matrix of `{X_i}` when the
assignments are i.i.d. Bernoulli(`a`). -/
def Pa (a : ℝ) : Matrix S S ℝ := a • E.P1 + (1 - a) • E.P0

/-- `φ_a`, the invariant distribution of `P(·,·|a)`. -/
noncomputable def phiA (a : ℝ) : S → ℝ := stationaryDist (E.Pa a)

/-- `φ_z`, the invariant distribution of `P(·,·|z)` (global control `z = 0`, global treatment
`z = 1`). -/
noncomputable def phiZ (z : Bool) : S → ℝ := stationaryDist (E.Pz z)

/-- (29): `GTE = ∑_x φ₁(x) g(x, 1) − ∑_x φ₀(x) g(x, 0)`. -/
noncomputable def GTE : ℝ := ∑ x, E.phiZ true x * E.g x true - ∑ x, E.phiZ false x * E.g x false

/-- `ADE_a = ∑_x φ_a(x) g(x, 1) − ∑_x φ_a(x) g(x, 0)` (p. 45). -/
noncomputable def ADE (a : ℝ) : ℝ := ∑ x, E.phiA a x * E.g x true - ∑ x, E.phiA a x * E.g x false

/-- `m_z = ∑_x φ_a(x) g(x, z)`. -/
noncomputable def meanA (a : ℝ) (z : Bool) : ℝ := ∑ x, E.phiA a x * E.g x z

/-- `V(z) = ∑_x φ_a(x) (g(x, z) − ∑_{x'} φ_a(x') g(x', z))² = Var_{ν_a}(Y₁ | Z₁ = z)` (p. 45). -/
noncomputable def V (a : ℝ) (z : Bool) : ℝ := ∑ x, E.phiA a x * (E.g x z - E.meanA a z) ^ 2

/-- `C_j(z, z') = E_{ν_a}[(g(X₁, z) − m_z)(g(X_j, z') − m_{z'}) | Z₁ = z, Z_j = z']` for `j ≥ 2`
(p. 45), with `(X₁, Z₁) ∼ ν_a`. By the Markov property `X_j` given `X₁ = x, Z₁ = z` has law
`(P(·,·|z) P(·,·|a)^{j−2})(x, ·)` and does not depend on `Z_j`, so
`C_j(z, z') = ∑_{x,x'} φ_a(x)(g(x, z) − m_z) (P_z P_a^{j−2})(x, x') (g(x', z') − m_{z'})`. -/
noncomputable def C (a : ℝ) (z z' : Bool) (j : ℕ) : ℝ :=
  ∑ x, ∑ x', E.phiA a x * (E.g x z - E.meanA a z) * (E.Pz z * E.Pa a ^ (j - 2)) x x' *
    (E.g x' z' - E.meanA a z')

/-- The `j`-th term `C_j(0,0) + C_j(1,1) − C_j(0,1) − C_j(1,0)` of the series in (31). -/
noncomputable def covTerm (a : ℝ) (j : ℕ) : ℝ :=
  E.C a false false j + E.C a true true j - E.C a false true j - E.C a true false j

/-- (31): `σ̃²_a = V(0)/(1 − a) + V(1)/a + 2 ∑_{j>1} [C_j(0,0) + C_j(1,1) − C_j(0,1) − C_j(1,0)]`,
the series over `j ≥ 2` read as its Cesàro sum (equal to the ordinary sum whenever that converges;
for a periodic `P(·,·|a)` the terms need not tend to `0`). -/
noncomputable def sigmaTildeSq (a : ℝ) : ℝ :=
  E.V a false / (1 - a) + E.V a true / a + 2 * cesaroSum (fun j => E.covTerm a (j + 2))

/-- The outcome space of the first `N` steps: states `X_i` and assignments `Z_i`. -/
abbrev Outcome (S : Type*) (N : ℕ) := (Fin N → S) × (Fin N → Bool)

/-- The law of `(X_i, Z_i)_{i ≤ N}` (Appendix A.1): `X₁ ∼ μ` (arbitrary initial distribution),
`Z_i` i.i.d. Bernoulli(`a`) independent of the past, and `X_{i+1} ∼ P(X_i, ·|Z_i)`. -/
noncomputable def trajWeight (a : ℝ) (μ : S → ℝ) (N : ℕ) (ω : Outcome S N) : ℝ :=
  (if h : 0 < N then μ (ω.1 ⟨0, h⟩) else 1) * bernWeight a ω.2 *
    ∏ i : Fin N, if h : (i : ℕ) + 1 < N then E.Pz (ω.2 i) (ω.1 i) (ω.1 ⟨i + 1, h⟩) else 1

/-- The observations `Y_i = g(X_i, Z_i)`. -/
def obs {N : ℕ} (ω : Outcome S N) : Fin N → ℝ := fun i => E.g (ω.1 i) (ω.2 i)

/-- `ĜTE_N` (5) of the observations. -/
noncomputable def gte {N : ℕ} (ω : Outcome S N) : ℝ := gteHat ω.2 (E.obs ω)

/-- `V̂ar_N` (6) of the observations. -/
noncomputable def var {N : ℕ} (ω : Outcome S N) : ℝ := varHat ω.2 (E.obs ω)

/-- `T̂_N` (14) of the observations. -/
noncomputable def tstat {N : ℕ} (ω : Outcome S N) : ℝ := tStat ω.2 (E.obs ω)

end MarkovAB

/-- An A/A experiment of Markov chains (Appendix A.2, p. 50): one transition matrix
`P(·,·|0) = P(·,·|1) = P` and one reward `g(x, 0) = g(x, 1) = g(x)`. -/
def MarkovAB.ofAA {S : Type*} [Fintype S] (P : Matrix S S ℝ) (g : S → ℝ) : MarkovAB S :=
  ⟨P, P, fun x _ => g x⟩

/-- (34): `V = ∑_x φ(x) (g(x) − ∑_{x'} φ(x') g(x'))²`, `φ` the invariant distribution of `P`. -/
noncomputable def aaMarkovV {S : Type*} [Fintype S] [DecidableEq S] (P : Matrix S S ℝ)
    (g : S → ℝ) : ℝ :=
  ∑ x, stationaryDist P x * (g x - ∑ x', stationaryDist P x' * g x') ^ 2

/-- (37): the false positive probability of the decision rule (15) in the A/A experiment of `P`, `g`
with initial distribution `μ`: `FPP_N = P(|T̂_N| > Φ_{α/2})` (the printed (37) omits `|·|`, which the
decision rule (15) it refers to uses). -/
noncomputable def aaMarkovFPP {S : Type*} [Fintype S] [DecidableEq S] (P : Matrix S S ℝ)
    (g : S → ℝ) (a α : ℝ) (μ : S → ℝ) (N : ℕ) : ℝ :=
  probOf ((MarkovAB.ofAA P g).trajWeight a μ N)
    (fun ω => stdNormalUpperQuantile (α / 2) < |(MarkovAB.ofAA P g).tstat ω|)

end InterferenceDecision


