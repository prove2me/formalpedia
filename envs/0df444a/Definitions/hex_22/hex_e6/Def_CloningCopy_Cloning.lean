-- Prove2me | Definitions.hex_22.hex_e6.Def_CloningCopy_Cloning
-- name    : CloningCopy_Cloning
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:20:18.753407+00:00
-- url     : https://prove2.me/theorems/22e62d0e-3b4b-5580-bee7-6246e5573b2d
-- title:
--   Unitary-covariant cloning maps (S12), the flat hard instance $\rho_l=\Pi_l/l$, tomography algorithms and their failure probability (S75)–(S76)
-- statement:
--   A map $\mathcal T:\mathrm{End}((\mathbb C^d)^{\otimes N})\to\mathrm{End}((\mathbb C^d)^{\otimes m})$ is **unitary-covariant** if
--
--   $$\mathcal T(U^{\otimes N}XU^{\dagger\otimes N})=U^{\otimes m}\,\mathcal T(X)\,U^{\dagger\otimes m}\qquad\text{for all }U\in\mathrm U(d)\text{ and all }X\quad(\text{Eq. (S12)}).$$
--
--   (Permutation invariance (S13) is the published `MixedCloning.Optimal.PermInvariant`.)
--
--   The **hard instance** is $\rho_l=(I_l\oplus 0_{d-l})/l=\Pi_l/l$, where $\Pi_l$ projects onto the span of the **first** $l$ standard basis vectors of $\mathbb C^d$.
--
--   A **tomography algorithm** on $N$ copies with a finite outcome set $X$ is a POVM $\{E_x\}_{x\in X}$ on $(\mathbb C^d)^{\otimes N}$ ($E_x\succeq0$, $\sum_xE_x=I$; $E_x=K_x^\dagger K_x$ for the Kraus operators of (S75)) together with an estimate $\hat\rho_x$ (a density matrix on $\mathbb C^d$) for every outcome. On input $\rho^{\otimes N}$ its **failure probability** at accuracy $\varepsilon$ is
--
--   $$\Pr_{x\sim p}\big[F(\rho,\hat\rho_x)<1-\varepsilon\big]=\sum_{x:\,F(\rho,\hat\rho_x)<1-\varepsilon}\operatorname{Tr}(E_x\rho^{\otimes N}),\qquad p_x=\operatorname{Tr}(K_x\rho^{\otimes N}K_x^\dagger)\quad(\text{(S75)–(S76)}),$$
--
--   with $F$ the squared Uhlmann fidelity.
--
--   **Formalization Note** Operators are `MixedCloning.Optimal.Op` matrices on words; $\operatorname{Tr}(E_x\rho^{\otimes N})$ is taken as its real part (it is real). Indices are 0-based, so $\Pi_l$ is the diagonal projector on indices $0,\dots,l-1$ (the published `baseProjector` uses the last coordinates and is not used). The POVM form changes no instance: every POVM has Kraus operators $\sqrt{E_x}$.
-- source:
--   Jeon, Sohn, Oh, Optimal copy complexity of quantum state cloning, arXiv:2608.24484v1, Supplemental Material, Eqs. (S12)-(S13), p. 4; hard instance, pp. 5-6; Eqs. (S75)-(S76), p. 9

import Mathlib
import Definitions.hex_a3.hex_2f.Def_MixedCloning_Optimal_Model

noncomputable section

namespace CloningCopy

open Matrix MixedCloning.Optimal
open scoped Matrix ComplexOrder

attribute [local instance] Classical.propDecidable

/-! # Symmetric cloning maps, the hard instance `ρ_l`, tomography algorithms

Jeon–Sohn–Oh, *Optimal copy complexity of quantum state cloning*, arXiv:2608.24484v1,
Supplemental Material: Eqs. (S12)–(S13) (PDF 10), the hard instance `ρ_l` (PDF 11–12) and the
tomography algorithm of Eqs. (S75)–(S76) (PDF 15). Cloning maps, states, tensor powers and the
squared Uhlmann fidelity are the published `MixedCloning.Optimal` objects. -/

/-- Eq. (S12): `T : End((ℂ^d)^{⊗n}) → End((ℂ^d)^{⊗m})` is unitary-covariant,
`T(U^{⊗n} X U^{†⊗n}) = U^{⊗m} T(X) U^{†⊗m}` for every `U ∈ U(d)` and every operator `X`. -/
def UnitaryCovariant {d n m : ℕ} (T : Cloner d n m) : Prop :=
  ∀ (U : Matrix.unitaryGroup (Fin d) ℂ) (X : Op (Word (Fin d) n)),
    T (tensorPower n (U : Op (Fin d)) * X * (tensorPower n (U : Op (Fin d)))ᴴ) =
      tensorPower m (U : Op (Fin d)) * T X * (tensorPower m (U : Op (Fin d)))ᴴ

/-- PDF 12: `Π_l`, the projector onto the span of the FIRST `l` standard basis vectors of `ℂ^d`
(0-based indices `0, …, l−1`). -/
def firstProjector (d l : ℕ) : Op (Fin d) :=
  Matrix.diagonal fun i => if i.val < l then 1 else 0

/-- PDF 11–12: the hard instance `ρ_l = (I_l ⊕ 0_{d−l})/l = Π_l / l`. -/
def flatState (d l : ℕ) : Op (Fin d) := ((l : ℂ)⁻¹) • firstProjector d l

/-- Eqs. (S75)–(S76): a tomography algorithm on `N` copies of a `d`-dimensional state with a finite
outcome set `X`: a POVM `E_x = K_x†K_x` (positive semidefinite, `Σ_x E_x = I`) on `(ℂ^d)^{⊗N}` and
an estimate `ρ̂_x` (a state) for every outcome. -/
def IsTomographyAlgorithm {d N : ℕ} {X : Type} [Fintype X]
    (E : X → Op (Word (Fin d) N)) (est : X → Op (Fin d)) : Prop :=
  (∀ x, (E x).PosSemidef) ∧ ∑ x, E x = 1 ∧ ∀ x, IsState (est x)

/-- Eq. (S76): the failure probability `Pr_{x∼p}[F(ρ, ρ̂_x) < 1 − ε]` on input `ρ^{⊗N}`, with
`p_x = Tr(K_x ρ^{⊗N} K_x†) = Tr(E_x ρ^{⊗N})` (Eq. (S75); real part) and `F` the squared fidelity. -/
def failureProb {d N : ℕ} {X : Type} [Fintype X]
    (E : X → Op (Word (Fin d) N)) (est : X → Op (Fin d)) (ε : ℝ) (ρ : Op (Fin d)) : ℝ :=
  ∑ x ∈ Finset.univ.filter (fun x => fidelity ρ (est x) < 1 - ε),
    (E x * tensorPower N ρ).trace.re

end CloningCopy


