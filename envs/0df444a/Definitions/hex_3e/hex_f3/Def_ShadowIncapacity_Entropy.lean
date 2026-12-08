-- Prove2me | Definitions.hex_3e.hex_f3.Def_ShadowIncapacity_Entropy
-- name    : ShadowIncapacity_Entropy
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:19:39.065835+00:00
-- url     : https://prove2.me/theorems/3ef37536-b3ba-5121-8c80-3b6f288146c2
-- title:
--   Relative entropy, coherent information, private information, and the capacities Q⁽¹⁾, P⁽¹⁾, Q, P
-- statement:
--   Logarithms are base two; $S(\rho)=-\operatorname{Tr}\rho\log\rho$ is the published von Neumann entropy in bits.
--   1. **Relative entropy** (S9): $D(\rho\|\sigma)=\operatorname{Tr}[\rho(\log\rho-\log\sigma)]$ if $\operatorname{supp}\rho\subseteq\operatorname{supp}\sigma$, and $+\infty$ otherwise, valued in the extended reals.
--   2. **Purification** $\psi_{RA}$ of $\rho_A$ with $R\cong A$: $|\psi\rangle=\sum_{r,a}(\sqrt\rho)_{ar}|r\rangle|a\rangle$. The **environment entropy** of $\rho$ through $N$ is $S(E)_\omega=S\big((\mathrm{id}_R\otimes N)(\psi_{RA})\big)$.
--   3. **Coherent information** (S2): $I_c(\rho,N)=S(N(\rho))-S(E)_\omega$.
--   4. For a finite ensemble $\{p(u),\rho^u\}$ (probability vector, states), $\bar\rho=\sum_up(u)\rho^u$ and the Holevo quantity $\chi(\{p,\sigma^u\})=S(\sum p\,\sigma^u)-\sum p\,S(\sigma^u)$. The **private information** (the bracket in (S7)) is $I(U;B)-I(U;E)$ with $I(U;B)=\chi(\{p,N(\rho^u)\})$ and $I(U;E)=S(E)_{\bar\rho}-\sum_up(u)S(E)_{\rho^u}$.
--   5. $Q^{(1)}(N)=\sup_\rho I_c(\rho,N)$ over states (S4); $P^{(1)}(N)=\sup$ of the private information over finite ensembles of every size (S7).
--   6. $Q(N)=\sup_{n\ge1}Q^{(1)}(N^{\otimes n})/n$ and $P(N)=\sup_{n\ge1}P^{(1)}(N^{\otimes n})/n$ (Eqs. (S5), (S8)).
--   7. For the cq state $\omega_{XB}=\sum_xp_x|x\rangle\langle x|\otimes\sigma^x$ (S122)–(S123): $H(X|B)_\omega=S(XB)_\omega-S(B)_\omega$.
--
--   **Formalization Note** The paper computes $S(E)$ on $\omega_{RBE}=(1\otimes V)\psi(1\otimes V)^\dagger$ for an isometric extension $V$. Since $\omega_{RBE}$ is pure, $S(E)_\omega=S(RB)_\omega$, which is the complement-free expression used here. It agrees with (S2) and (S7) for every $V$. All suprema are `EReal`-valued, so an empty optimization gives $-\infty$, never a spurious $0$. $Q$ and $P$ are the regularized formulas (S5) and (S8), which the paper identifies with the operational capacities through the quoted coding theorems [29–31]. For $P$ this is the second form in (S8); for $Q$ the limit in (S5) equals the supremum by superadditivity. The logarithm in $D$ is the functional calculus of $\ln$ (equal to $0$ on the kernel), divided by $\ln2$.
-- source:
--   arXiv:2607.24693v3, Eqs. (S2), (S4)–(S9), pp. S2–S3 (PDF 11–12); Eqs. (S122)–(S124), p. S23 (PDF 32)

import Mathlib
import Definitions.hex_f9.hex_30.Def_ShadowIncapacity_Basic
import Definitions.hex_f7.hex_1f.Def_ShadowTomography_QuantumLB_vnEntropy

/-!
# Relative entropy, coherent and private information, and the capacities `Q`, `P`

Zhu and Wang, arXiv:2607.24693v3, Section S1, Eqs. (S2), (S4)–(S8) (pp. S2–S3, PDF 11–12),
Eq. (S9) (p. S3, PDF 12), Eqs. (S122)–(S124) (p. S23, PDF 32).

All logarithms are base two. Entropies are the published `ShadowTomography.QuantumLB.vnEntropy`
(`S(ρ) = −Σ λ log₂ λ`, `0 log 0 = 0`).

**Complement-free form of the environment entropies.** For an isometric extension `V` of `N`
and a purification `ψ_{RA}` of `ρ_A`, the state `ω_{RBE}` is pure, so `S(E)_ω = S(RB)_ω` with
`ω_{RB} = (id_R ⊗ N)(ψ_{RA})`. Hence `I_c(ρ, N) = S(B) − S(E) = S(N(ρ)) − S((id ⊗ N)(ψ))` and, for an
ensemble, `I(U;E)_ω = S(N^c(ρ̄)) − Σ p(u) S(N^c(ρ^u))` with `S(N^c(ρ)) = S((id ⊗ N)(ψ_ρ))`. The
definitions below use these complement-free expressions; they agree with the paper's (S2), (S7)
for every isometric extension `V`, and are independent of `V` as the paper's quantities are.

**Capacities.** `Q`, `P` are defined by the regularized formulas (S5), (S8), which the paper takes
from the coding theorems [29–31]; as suprema over `n ≥ 1` of `Q^{(1)}(N^{⊗n})/n`, resp.
`P^{(1)}(N^{⊗n})/n`. For `P` this is the second form of (S8); for `Q` the limit (S5) equals the
supremum by superadditivity of `Q^{(1)}` on product inputs. All optimizations are `EReal` suprema,
so an empty optimization domain gives `⊥`, never a spurious `0`.
-/

namespace ShadowIncapacity

open Matrix
open scoped ComplexOrder Kronecker BigOperators
open ShadowTomography.QuantumLB (vnEntropy)

noncomputable section

variable {A B : Type}

open Classical in
/-- Umegaki relative entropy in bits, Eq. (S9):
`D(ρ‖σ) = Tr[ρ(log ρ − log σ)]` if `supp ρ ⊆ supp σ`, and `+∞` otherwise. The logarithms are the
functional calculus of the natural logarithm (equal to `0` on the kernel, so only the supports
enter), divided by `ln 2`. -/
def relEnt [Fintype A] [DecidableEq A] (ρ σ : Op A) : EReal :=
  if SuppLE ρ σ then
    (((ρ * (hermFun Real.log ρ - hermFun Real.log σ)).trace.re / Real.log 2 : ℝ) : EReal)
  else ⊤

/-- The canonical purification `ψ_{RA} = |ψ⟩⟨ψ|` of `ρ_A` with reference `R ≅ A` (first factor):
`|ψ⟩ = Σ_{r,a} (√ρ)_{a r} |r⟩|a⟩`, so that `Tr_R ψ = √ρ √ρ† = ρ`. -/
def purif [Fintype A] [DecidableEq A] (ρ : Op A) : Op (A × A) :=
  ketbra (fun x : A × A => hermFun Real.sqrt ρ x.2 x.1)

/-- The environment entropy `S(E)_ω` (entropy exchange) of `ρ` through `N`, computed as
`S(RB)` of `(id_R ⊗ N)(ψ_{RA})` (the global state on `RBE` is pure). -/
def envEntropy [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (N : SOp A B) (ρ : Op A) : ℝ :=
  vnEntropy (ampR (R := A) N (purif ρ))

/-- Coherent information, Eq. (S2): `I_c(ρ_A, N) = S(B)_ω − S(E)_ω`. -/
def cohInfo [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (ρ : Op A) (N : SOp A B) : ℝ :=
  vnEntropy (N ρ) - envEntropy N ρ

/-- A finite ensemble `{p(u), ρ^u}_{u ∈ Fin k}`: a probability vector and density operators. -/
def IsEnsemble [Fintype A] {k : ℕ} (p : Fin k → ℝ) (ρ : Fin k → Op A) : Prop :=
  (∀ u, 0 ≤ p u) ∧ ∑ u, p u = 1 ∧ ∀ u, IsDensity (ρ u)

/-- The average state `Σ_u p(u) ρ^u`. -/
def avgState {k : ℕ} (p : Fin k → ℝ) (ρ : Fin k → Op A) : Op A :=
  ∑ u, ((p u : ℝ) : ℂ) • ρ u

/-- Holevo information of the cq state `Σ_u p(u)|u⟩⟨u| ⊗ σ^u`:
`I(U;B) = S(Σ_u p(u)σ^u) − Σ_u p(u) S(σ^u)`. -/
def holevo [Fintype B] [DecidableEq B] {k : ℕ} (p : Fin k → ℝ) (σ : Fin k → Op B) : ℝ :=
  vnEntropy (avgState p σ) - ∑ u, p u * vnEntropy (σ u)

/-- Private information of an ensemble through `N`, the bracket in Eq. (S7):
`I(U;B)_ω − I(U;E)_ω` for `ω_{UBE}` of Eq. (S6), with
`I(U;E)_ω = S(N^c(ρ̄)) − Σ_u p(u) S(N^c(ρ^u))` written through `envEntropy`. -/
def privInfo [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] {k : ℕ}
    (N : SOp A B) (p : Fin k → ℝ) (ρ : Fin k → Op A) : ℝ :=
  holevo p (fun u => N (ρ u)) -
    (envEntropy N (avgState p ρ) - ∑ u, p u * envEntropy N (ρ u))

/-- Optimized coherent information, Eq. (S4): `Q^{(1)}(N) = max_ρ I_c(ρ, N)` (an `EReal`
supremum over all density operators). -/
def Q1 [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] (N : SOp A B) : EReal :=
  ⨆ (ρ : Op A) (_ : IsDensity ρ), ((cohInfo ρ N : ℝ) : EReal)

/-- Optimized private information, Eq. (S7): `P^{(1)}(N) = sup [I(U;B) − I(U;E)]` over finite
input ensembles of every size (an `EReal` supremum). -/
def P1 [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] (N : SOp A B) : EReal :=
  ⨆ (k : ℕ) (p : Fin k → ℝ) (ρ : Fin k → Op A) (_ : IsEnsemble p ρ),
    ((privInfo N p ρ : ℝ) : EReal)

/-- Quantum capacity, Eq. (S5), as the regularized coherent information
`Q(N) = sup_{n ≥ 1} Q^{(1)}(N^{⊗n}) / n` (the limit of (S5) equals this supremum). -/
def Qcap [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] (N : SOp A B) : EReal :=
  ⨆ n : ℕ, (((1 : ℝ) / ((n : ℝ) + 1) : ℝ) : EReal) * Q1 (tensorPow N (n + 1))

/-- Private capacity, Eq. (S8): `P(N) = sup_{n ≥ 1} P^{(1)}(N^{⊗n}) / n`. -/
def Pcap [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] (N : SOp A B) : EReal :=
  ⨆ n : ℕ, (((1 : ℝ) / ((n : ℝ) + 1) : ℝ) : EReal) * P1 (tensorPow N (n + 1))

/-- The classical–quantum state `ω_{XB} = Σ_x p_x |x⟩⟨x|_X ⊗ σ^x_B`, Eqs. (S122)–(S123). -/
def cqState [Fintype B] {k : ℕ} (p : Fin k → ℝ) (σ : Fin k → Op B) : Op (Fin k × B) :=
  ∑ x, Matrix.single x x ((p x : ℝ) : ℂ) ⊗ₖ σ x

/-- Conditional entropy `H(X|B)_ω = S(XB)_ω − S(B)_ω` of the cq state, Eq. (S124). -/
def condEntCQ [Fintype B] [DecidableEq B] {k : ℕ} (p : Fin k → ℝ) (σ : Fin k → Op B) : ℝ :=
  vnEntropy (cqState p σ) - vnEntropy (avgState p σ)

end

end ShadowIncapacity


