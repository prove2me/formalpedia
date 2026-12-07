-- Prove2me | Definitions.hex_24.hex_77.Def_SubsysComplexity_Moments_Designs
-- name    : SubsysComplexity_Moments_Designs
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:17:19.622161+00:00
-- url     : https://prove2.me/theorems/24776b59-46b8-5fd4-a90e-d835a056a9aa
-- title:
--   The $k$-fold channel $\Phi^{(k)}_\nu$ and relative-error $\varepsilon$-approximate unitary $k$-designs
-- statement:
--   Let $\mu_H$ be the normalized Haar measure on the unitary group $U(D)$. For a probability distribution $\nu$ on $U(D)$, the **$k$-fold channel** of $\nu$ acts on operators $O$ on $(\mathbb C^D)^{\otimes k}$ by (Eq. (C.1))
--   $$\Phi^{(k)}_\nu(O)=\int d\nu(U)\;U^{\otimes k}\,O\,(U^\dagger)^{\otimes k}.$$
--
--   A map $\Phi$ on operators is **completely positive**, written $\Phi\succeq0$, if $\mathrm{id}_r\otimes\Phi$ maps positive semidefinite operators to positive semidefinite operators for every ancilla dimension $r$.
--
--   **Definition 1.** A distribution $\nu$ on $U(D)$ is a **relative-error $\varepsilon$-approximate unitary $k$-design** if both
--   $$\Phi^{(k)}_\nu-(1-\varepsilon)\,\Phi^{(k)}_{\mu_H}\succeq0\qquad\text{and}\qquad(1+\varepsilon)\,\Phi^{(k)}_{\mu_H}-\Phi^{(k)}_\nu\succeq0 .$$
--
--   Random quantum circuits of sufficient depth have this property, and it is the only property of the circuit distribution that Proposition 1 uses.
--
--   **Formalization Note** The Haar measure is the published `QAdvFew.PoQOracle.Supplement.haarU` (Borel probability Haar measure on `Matrix.unitaryGroup ι ℂ`). The operator-valued integral is taken entrywise. $\mathrm{id}_r\otimes\Phi$ applies $\Phi$ to each block of an $r\times r$ block matrix. The paper's phrase "for any $\varepsilon>0$" is read as naming the fixed accuracy $\varepsilon$ of the design; $\varepsilon$ is a parameter of the predicate, and that $\nu$ is a probability measure is a separate hypothesis of every theorem.
-- source:
--   Y. Fan, N. Hunter-Jones, A. Karch, S. Mittal, Sharp Transitions for Subsystem Complexity, arXiv:2510.18832v2, p. 38, Eq. (C.1), Definition 1 (Eq. (C.2))

import Mathlib
import Definitions.hex_98.hex_ef.Def_QAdvFew_PoQOracle_Supplement_haarU
import Definitions.hex_74.hex_9d.Def_SubsysComplexity_Moments_States

/-!
# The k-fold channel and relative-error approximate unitary k-designs

Fan, Hunter-Jones, Karch, Mittal, *Sharp Transitions for Subsystem Complexity*,
arXiv:2510.18832v2, Appendix C.1, Eqs. (C.1)–(C.2) and Definition 1 (p. 38).

The Haar measure `µ_H` on `U(D)` is the published normalized Haar measure
`QAdvFew.PoQOracle.Supplement.haarU` (a Borel probability measure on `Matrix.unitaryGroup ι ℂ`).
-/

noncomputable section

namespace SubsysComplexity.Moments

open Matrix MeasureTheory QAdvFew.PoQOracle.Supplement
open scoped Matrix ComplexOrder

/-- The `k`-fold channel of a distribution `ν` on `U(D)` (Eq. (C.1)):
`Φ^{(k)}_ν(O) = ∫ U^{⊗k} O (U†)^{⊗k} dν(U)` for `O` an operator on `(ℂ^D)^{⊗k}`. The
operator-valued integral is taken entrywise. -/
def kfoldChannel {ι : Type} [Fintype ι] [DecidableEq ι] (k : ℕ)
    (ν : Measure (Matrix.unitaryGroup ι ℂ)) (O : Matrix (Fin k → ι) (Fin k → ι) ℂ) :
    Matrix (Fin k → ι) (Fin k → ι) ℂ :=
  fun x y => ∫ U, (tensorPow k (U : Matrix ι ι ℂ) * O * tensorPow k ((U : Matrix ι ι ℂ)ᴴ)) x y ∂ν

/-- The ampliation `id_r ⊗ Φ` of a map `Φ` on operators to operators on `ℂ^r ⊗ ℂ^α`:
it applies `Φ` to every `α`-block of the `r × r` block matrix. -/
def ampliate {α β : Type} (r : ℕ) (Φ : Matrix α α ℂ → Matrix β β ℂ)
    (X : Matrix (Fin r × α) (Fin r × α) ℂ) : Matrix (Fin r × β) (Fin r × β) ℂ :=
  fun p q => Φ (fun a a' => X (p.1, a) (q.1, a')) p.2 q.2

/-- Complete positivity `Φ ⪰ 0`: for every ancilla dimension `r`, `id_r ⊗ Φ` maps positive
semidefinite operators to positive semidefinite operators. -/
def IsCompletelyPositive {α β : Type} [Fintype α] [Fintype β]
    (Φ : Matrix α α ℂ → Matrix β β ℂ) : Prop :=
  ∀ (r : ℕ) (X : Matrix (Fin r × α) (Fin r × α) ℂ), X.PosSemidef → (ampliate r Φ X).PosSemidef

/-- **Definition 1** (relative-error `ε`-approximate unitary `k`-design, p. 38). A distribution
`ν` on `U(D)` is a relative-error `ε`-approximate unitary `k`-design if both
`Φ^{(k)}_ν − (1 − ε) Φ^{(k)}_{µ_H} ⪰ 0` and `(1 + ε) Φ^{(k)}_{µ_H} − Φ^{(k)}_ν ⪰ 0` (Eq. (C.2)).
`ν` being a distribution (probability measure) is a separate hypothesis of every statement. -/
def IsRelErrDesign {ι : Type} [Fintype ι] [DecidableEq ι] (k : ℕ) (ε : ℝ)
    (ν : Measure (Matrix.unitaryGroup ι ℂ)) : Prop :=
  IsCompletelyPositive (fun O => kfoldChannel k ν O - ((1 - ε : ℝ) : ℂ) • kfoldChannel k (haarU ι) O) ∧
  IsCompletelyPositive (fun O => ((1 + ε : ℝ) : ℂ) • kfoldChannel k (haarU ι) O - kfoldChannel k ν O)

end SubsysComplexity.Moments


