-- Prove2me | Definitions.hex_ee.hex_70.Def_RealQT_IsDensity
-- name    : RealQT_IsDensity
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:23:28.051484+00:00
-- url     : https://prove2.me/theorems/ee706fc9-b69c-5aff-a36f-08091c240f34
-- title:
--   States, effects, POVMs, channels and instruments of QT and RQT
-- statement:
--   QT is the finite-dimensional density-operator formalism over $\mathbb C$; RQT is its restriction to real matrices (Definition 1). For $\mathbb K\in\{\mathbb R,\mathbb C\}$ and a finite-dimensional space $\mathbb K^d$:
--
--   1. a **state** is a positive semidefinite matrix $\rho$ with $\operatorname{tr}\rho=1$ (for $\mathbb K=\mathbb R$: real symmetric);
--   2. an **effect** is $E$ with $0\preceq E\preceq\mathbb 1$, and a **POVM** is a finite family $\{F_a\}_a$ of positive semidefinite matrices with $\sum_aF_a=\mathbb 1$; outcome probabilities are $\operatorname{Re}\operatorname{tr}[\rho F_a]$ (eq. (6));
--   3. a map $\Phi:L(\mathbb K^{d})\to L(\mathbb K^{d'})$ is **completely positive** if $\Phi(X)=\sum_kK_kXK_k^\dagger$ for finitely many $K_k\in\mathbb K^{d'\times d}$, **trace preserving** if $\operatorname{tr}\Phi(X)=\operatorname{tr}X$ for all $X$, and a **channel** if both;
--   4. an **instrument** is a finite family of completely positive maps whose sum is trace preserving.
--
--   Taking $\mathbb K=\mathbb C$ gives the objects of QT, $\mathbb K=\mathbb R$ those of RQT (for which RQT channels are completely positive trace-preserving maps between operators on real Hilbert spaces, as in Ref. [40] of the source).
--
--   **Formalization Note** Complete positivity is stated in Kraus form, equivalent to complete positivity over $\mathbb C$ and over $\mathbb R$ (Choi–Kraus); for real matrices $K^\dagger=K^T$.
-- source:
--   Hoffreumon & Woods, Quantum theory based on real numbers cannot be experimentally falsified, arXiv:2603.19208v1, Definition 1, p. 9; eqs. (4)–(6), pp. 9–11; S.I. C.1, pp. 48–51 (PDF pp. 9–11, 48–51)

import Mathlib

open scoped Matrix ComplexOrder

namespace RealQT

/-!
# States, effects, POVMs and channels of QT and RQT (Definition 1)

T. Hoffreumon and M. P. Woods, *Quantum theory based on real numbers cannot be experimentally
falsified*, arXiv:2603.19208v1, Definition 1 (p. 9), eqs. (4)–(6) (pp. 9–11), S.I. C.1
(pp. 48–51, with Ref. [40] for RQT channels).

QT is the finite-dimensional density-operator formalism over `ℂ`; RQT is its restriction to real
matrices. Every notion below is defined once for a field `𝕜 ∈ {ℝ, ℂ}` (`RCLike 𝕜`): `𝕜 = ℂ` gives
QT, `𝕜 = ℝ` gives RQT.

* A **state** (density matrix) is a positive semidefinite matrix of trace one; for `𝕜 = ℝ` positive
  semidefinite includes symmetric.
* An **effect** is `E` with `0 ⪯ E ⪯ 1`; a **POVM** is a finite family of positive semidefinite
  matrices summing to `1`.
* A map `Φ : L(H) → L(K)` is **completely positive** if it has a Kraus form
  `Φ(X) = ∑ₖ Kₖ X Kₖ†` (finitely many `Kₖ ∈ 𝕜^{dim K × dim H}`), **trace preserving** if
  `tr Φ(X) = tr X` for all `X`, and a **channel** if both.
* An **instrument** is a finite family of completely positive maps whose sum is trace preserving.

**Formalization Note.** Complete positivity is taken in Kraus form, which is equivalent to complete
positivity for complex and for real matrices (Choi–Kraus). For `𝕜 = ℝ`, `K†` is the transpose.
Probabilities are `Re tr[ρ E]` (for `𝕜 = ℝ` simply `tr[ρ E]`).
-/

variable {𝕜 : Type*} [RCLike 𝕜]

/-- A state (density matrix): positive semidefinite with trace one. -/
def IsDensity {ι : Type*} [Fintype ι] (ρ : Matrix ι ι 𝕜) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- An effect: `0 ⪯ E ⪯ 1`. -/
def IsEffect {ι : Type*} [Fintype ι] [DecidableEq ι] (E : Matrix ι ι 𝕜) : Prop :=
  E.PosSemidef ∧ (1 - E).PosSemidef

/-- A POVM with finite outcome set `α`: positive semidefinite elements summing to `1`. -/
def IsPOVM {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] (F : α → Matrix ι ι 𝕜) : Prop :=
  (∀ a, (F a).PosSemidef) ∧ ∑ a, F a = 1

/-- Complete positivity, in Kraus form: `Φ(X) = ∑ₖ Kₖ X Kₖ†`. -/
def IsCP {ι ι' : Type*} [Fintype ι] [Fintype ι'] (Φ : Matrix ι ι 𝕜 → Matrix ι' ι' 𝕜) : Prop :=
  ∃ (r : ℕ) (K : Fin r → Matrix ι' ι 𝕜), ∀ X, Φ X = ∑ k, K k * X * (K k)ᴴ

/-- Trace preservation: `tr Φ(X) = tr X` for every `X`. -/
def IsTP {ι ι' : Type*} [Fintype ι] [Fintype ι'] (Φ : Matrix ι ι 𝕜 → Matrix ι' ι' 𝕜) : Prop :=
  ∀ X, (Φ X).trace = X.trace

/-- A channel: completely positive and trace preserving. -/
def IsCPTP {ι ι' : Type*} [Fintype ι] [Fintype ι'] (Φ : Matrix ι ι 𝕜 → Matrix ι' ι' 𝕜) : Prop :=
  IsCP Φ ∧ IsTP Φ

/-- An instrument with finite outcome set `α`: completely positive subchannels whose sum is trace
preserving. -/
def IsInstrument {ι α : Type*} [Fintype ι] [Fintype α] (M : α → Matrix ι ι 𝕜 → Matrix ι ι 𝕜) :
    Prop :=
  (∀ a, IsCP (M a)) ∧ IsTP (fun X => ∑ a, M a X)

end RealQT


