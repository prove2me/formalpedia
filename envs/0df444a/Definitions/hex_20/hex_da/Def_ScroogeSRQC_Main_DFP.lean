-- Prove2me | Definitions.hex_20.hex_da.Def_ScroogeSRQC_Main_DFP
-- name    : ScroogeSRQC_Main_DFP
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:31:49.190677+00:00
-- url     : https://prove2.me/theorems/20dad0d9-a6d5-514d-8db4-98b6b6a4142b
-- title:
--   Diagonal frame potential $\mathrm{DFP}^{(t)}$ and moments of diagonal observables
-- statement:
--   For a finitely supported ensemble $\mathcal E$ of pure $n$-qubit states:
--
--   1. The **$t$-th diagonal frame potential** is
--   $$\mathrm{DFP}^{(t)}(\mathcal E)=\mathbb E_{\psi,\phi\sim\mathcal E}\Big(\sum_{x}|\langle x|\psi\rangle|^2|\langle x|\phi\rangle|^2\Big)^t\tag{7}$$
--   with $\psi,\phi$ independent.
--   2. For a diagonal observable $O=|x_1,\dots,x_t\rangle\langle x_1,\dots,x_t|$ the moment is $\chi^{(t)}_{\mathcal E}(O)=\mathbb E_{\psi\sim\mathcal E}\operatorname{tr}(O|\psi\rangle\langle\psi|^{\otimes t})=\mathbb E_{\psi\sim\mathcal E}\prod_i|\langle x_i|\psi\rangle|^2$.
--   3. A **random diagonal observable** has $x_1,\dots,x_t$ independent and uniform on the bitstrings with $\langle x|\rho|x\rangle\neq0$.
--
--   These are the objects of the claim (C65)–(C66) relating frame potentials to relative errors of moments.
-- source:
--   Y. Liu, M. McGinley, T. Schuster, D. Gosset, Conditional dependence and Scrooge ensembles in shallow random quantum circuits, arXiv:2608.12255v1, Eq. (7) (PDF p. 4), Eq. (C61) (PDF p. 48), PDF p. 50

import Mathlib
import Definitions.hex_17.hex_17.Def_ScroogeSRQC_Main_Basic
import Definitions.hex_fa.hex_c0.Def_ScroogeSRQC_Main_Stabilizer

/-!
# Diagonal frame potentials and diagonal moments (Appendix C 4)

Liu, McGinley, Schuster, Gosset, arXiv:2608.12255v1, Eq. (7) (PDF p. 4), Eq. (C61) (PDF p. 48)
and PDF pp. 50–52: the `t`-th diagonal frame potential of an ensemble of pure states, the
moments `χ^{(t)}_E(O)` of the diagonal observables `O = |x₁, …, x_t⟩⟨x₁, …, x_t|`, and the
uniform distribution of such observables over the support of `ρ`.
-/

noncomputable section

namespace ScroogeSRQC.Main

open Matrix

/-- The **`t`-th diagonal frame potential**
`DFP^{(t)}(E) = E_{ψ,φ∼E} (Σ_x |⟨x|ψ⟩|² |⟨x|φ⟩|²)^t` (Eq. (7), PDF p. 4) of a finitely supported
ensemble of pure states (projectors). -/
def dfp {Q : Type} [Fintype Q] [DecidableEq Q] (t : ℕ)
    (w : Matrix (Q → Bool) (Q → Bool) ℂ → ℝ) : ℝ :=
  ensExp w (fun P => ensExp w (fun P' => (∑ x, (P x x).re * (P' x x).re) ^ t))

/-- The moment `χ^{(t)}_E(O) = E_{ψ∼E} tr(O |ψ⟩⟨ψ|^{⊗t}) = E_{ψ∼E} Π_i ⟨x_i|ψ⟩⟨ψ|x_i⟩` of the
diagonal observable `O = |x₁, …, x_t⟩⟨x₁, …, x_t|` (PDF p. 50). -/
def diagMoment {Q : Type} [Fintype Q] [DecidableEq Q] {t : ℕ}
    (w : Matrix (Q → Bool) (Q → Bool) ℂ → ℝ) (xs : Fin t → Q → Bool) : ℝ :=
  ensExp w (fun P => ∏ i, (P (xs i) (xs i)).re)

/-- The bitstrings `x` with `⟨x|ρ|x⟩ ≠ 0` (the support of the output distribution of `ρ`). -/
def suppDiag {Q : Type} [Fintype Q] [DecidableEq Q] (ρ : Matrix (Q → Bool) (Q → Bool) ℂ) :
    Finset (Q → Bool) :=
  Finset.univ.filter (fun x => ρ x x ≠ 0)

/-- The probability of an event over a random diagonal observable `|x₁, …, x_t⟩⟨x₁, …, x_t|` with
the `x_i` independent and uniform on `suppDiag ρ` (PDF p. 50). -/
def probDiagObs {Q : Type} [Fintype Q] [DecidableEq Q] (t : ℕ)
    (ρ : Matrix (Q → Bool) (Q → Bool) ℂ) (E : (Fin t → Q → Bool) → Prop) [DecidablePred E] : ℝ :=
  ((Fintype.piFinset (fun _ : Fin t => suppDiag ρ)).filter E).card /
    ((suppDiag ρ).card : ℝ) ^ t

end ScroogeSRQC.Main


