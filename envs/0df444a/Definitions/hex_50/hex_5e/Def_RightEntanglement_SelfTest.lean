-- Prove2me | Definitions.hex_50.hex_5e.Def_RightEntanglement_SelfTest
-- name    : RightEntanglement_SelfTest
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:34:21.383404+00:00
-- url     : https://prove2.me/theorems/505e3983-7a83-55c0-8c75-95b1755a7aba
-- title:
--   Exact self-testing on the Schmidt supports
-- statement:
--   A matrix $W:\mathbb C^\iota\to\mathbb C^\kappa$ is a **unitary identification of the support of $\rho$** with $\mathbb C^\kappa$ if $WW^\dagger=I$ and $W^\dagger W$ is the support projection of $\rho$; then $W=V\Pi$ with $V$ unitary on $\operatorname{supp}\rho$ and $\Pi$ the orthogonal projection onto it, and $WTW^\dagger=V(\Pi T\Pi)V^*$ is the compression of $T$ followed by the identification.
--
--   A strategy $(\Psi,\{A^x_a\},\{B^y_b\})$ **self-tests the state $\varphi$** if there are $J=\mathbb C^m$, a unit vector $|\mathrm{aux}\rangle\in J\otimes J$ and unitary identifications $V_A$, $V_B$ of the Schmidt supports of $\Psi$ (the supports of $\rho_A$, $\rho_B$) with $\mathbb C^\kappa\otimes J$ such that $(V_A\otimes V_B)|\Psi\rangle=|\varphi\rangle\otimes|\mathrm{aux}\rangle$ after the canonical regrouping $(\mathbb C^\kappa\otimes J)^{\otimes2}\cong(\mathbb C^\kappa)^{\otimes 2}\otimes J^{\otimes2}$. It **self-tests $\varphi$ and the measurements $P$, $Q$** if moreover the same identifications satisfy $V_AA^x_aV_A^*=P^x_a\otimes I_J$ and $V_BB^y_bV_B^*=Q^y_b\otimes I_J$ for the compressed effects.
-- source:
--   L. Mančinska, The right entanglement for perfect nonlocality and zero-error communication, arXiv:2610.06512v1, Theorem 11, p. 19, Eqs. (38)-(39); Appendix C (i), p. 23; Theorem 17, p. 24

import Definitions.hex_b3.hex_c2.Def_RightEntanglement_Games

open scoped Matrix Kronecker

namespace RightEntanglement

/-!
# Exact self-testing on the Schmidt supports

L. Mančinska, arXiv:2610.06512v1, Theorem 11 (p. 19, Eqs. (38)-(39)), Appendix C (i) (p. 23),
Theorem 17 (p. 24).

* `IsSupportUnitary W ρ`: the matrix `W : ℂ^ι → ℂ^κ` restricts to a unitary identification of the
  support of `ρ` (the range of `ρ`) with `ℂ^κ`, and vanishes on its orthogonal complement:
  `W W† = I_κ` and `W† W` is the support projection of `ρ`. Thus `W = V ∘ Π` for a unitary
  `V : supp ρ ≅ ℂ^κ` and the orthogonal projection `Π` onto `supp ρ`, and `W T W† = V (Π T Π) V*`
  is the compression of `T` to the support followed by the identification.
* `StateSelfTest S φ`: there are a finite-dimensional `J = ℂ^m`, a unit vector `aux ∈ J ⊗ J` and
  unitary identifications `V_A`, `V_B` of the two Schmidt supports of the shared state `ψ` (the
  supports of `ρ_A` and `ρ_B`) with `ℂ^κ ⊗ J` such that `(V_A ⊗ V_B) ψ = φ ⊗ aux` after the
  canonical regrouping `(ℂ^κ ⊗ J) ⊗ (ℂ^κ ⊗ J) ≅ (ℂ^κ ⊗ ℂ^κ) ⊗ (J ⊗ J)`:
  `((V_A ⊗ V_B) ψ)_{(h,k),(h',k')} = φ_{h,h'} · aux_{k,k'}`.
* `SelfTest S φ P Q`: the same identifications also carry the compressed effects to
  `P^x_a ⊗ I_J` (Alice) and `Q^y_b ⊗ I_J` (Bob): `V_A A^x_a V_A* = P^x_a ⊗ I_J`,
  `V_B B^y_b V_B* = Q^y_b ⊗ I_J`.
-/

/-- `W` restricted to the support of `ρ` is a unitary onto `ℂ^κ`, and `W` vanishes on its
orthogonal complement. -/
def IsSupportUnitary {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq κ]
    (W : Matrix κ ι ℂ) (ρ : Matrix ι ι ℂ) : Prop :=
  W * Wᴴ = 1 ∧ IsSuppProj ρ (Wᴴ * W)

variable {ιA ιB : Type} [Fintype ιA] [Fintype ιB] [DecidableEq ιA] [DecidableEq ιB]
variable {X Y A B : Type} [Fintype A] [Fintype B]

/-- Exact self-test of the state `φ` (Eq. (38)): on its Schmidt supports and up to unitary
identifications with `ℂ^κ ⊗ J`, the shared state of `S` is `φ ⊗ aux` for a unit `aux ∈ J ⊗ J`. -/
def StateSelfTest (S : Strategy ιA ιB X Y A B) {κ : Type} [Fintype κ] [DecidableEq κ]
    (φ : κ × κ → ℂ) : Prop :=
  ∃ (m : ℕ) (WA : Matrix (κ × Fin m) ιA ℂ) (WB : Matrix (κ × Fin m) ιB ℂ)
    (aux : Fin m × Fin m → ℂ),
    IsUnitVec aux ∧ IsSupportUnitary WA (reducedA S.ψ) ∧ IsSupportUnitary WB (reducedB S.ψ) ∧
    ∀ h k h' k', ((WA ⊗ₖ WB) *ᵥ S.ψ) ((h, k), (h', k')) = φ (h, h') * aux (k, k')

/-- Exact self-test of the state `φ` and the measurements `P` (Alice), `Q` (Bob, physical
effects) (Eqs. (38)-(39)). -/
def SelfTest (S : Strategy ιA ιB X Y A B) {κ : Type} [Fintype κ] [DecidableEq κ]
    (φ : κ × κ → ℂ) (P : X → A → Matrix κ κ ℂ) (Q : Y → B → Matrix κ κ ℂ) : Prop :=
  ∃ (m : ℕ) (WA : Matrix (κ × Fin m) ιA ℂ) (WB : Matrix (κ × Fin m) ιB ℂ)
    (aux : Fin m × Fin m → ℂ),
    IsUnitVec aux ∧ IsSupportUnitary WA (reducedA S.ψ) ∧ IsSupportUnitary WB (reducedB S.ψ) ∧
    (∀ h k h' k', ((WA ⊗ₖ WB) *ᵥ S.ψ) ((h, k), (h', k')) = φ (h, h') * aux (k, k')) ∧
    (∀ x a, WA * S.E x a * WAᴴ = P x a ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) ∧
    (∀ y b, WB * S.F y b * WBᴴ = Q y b ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ))

end RightEntanglement


