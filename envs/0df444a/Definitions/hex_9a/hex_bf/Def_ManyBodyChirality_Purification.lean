-- Prove2me | Definitions.hex_9a.hex_bf.Def_ManyBodyChirality_Purification
-- name    : ManyBodyChirality_Purification
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:18:01.252363+00:00
-- url     : https://prove2.me/theorems/9abf4a8e-cbf7-5808-ad22-1cb2e3d71c80
-- title:
--   Strong and weak symmetries, the canonical purification $|\Psi_\rho\rangle$, supports and partial traces (Definitions 7, 8)
-- statement:
--   **Definition 7.** A unitary $O$ is a **strong symmetry** of $\rho$ if $O\rho=\rho=\rho O^\dagger$; a unitary $g$ is a **weak symmetry** if $g\rho g^\dagger=\rho$.
--
--   **Definition 8.** The **canonical purification** of $\rho$ on $A$ is
--   $$|\Psi_\rho\rangle_{AA'}=\sum_j\sqrt\rho\,|j\rangle_A\otimes|j\rangle_{A'} ,$$
--   a vector on two co-located layers $A$, $A'$, with $\|\Psi_\rho\|^2=\mathrm{Tr}\rho$.
--
--   The module also provides $O\otimes I$ and $I\otimes O$ on the doubled system, $g\otimes g^*$ (the weak-symmetry stabilizers of eqs. (28), (34)), expectation values $\langle\Phi|A|\Phi\rangle$, $|\Phi\rangle\langle\Phi|$, operators supported on a set of sites ($O=o_T\otimes I_{T^c}$) and the partial trace over a set of sites.
--
--   **Formalization Note** The doubled system has sites (site, layer); $\Psi_\rho(x)=\langle x_A|\sqrt\rho|x_{A'}\rangle$ with $\sqrt\rho$ the continuous functional calculus square root. The partial trace is the published `WildeQIT.partialTraceLeft` after splitting the product basis.
-- source:
--   Ellison, Lee, Li, Moharramipour, Panahi, Yoshida, Many-body chirality of topological stabilizer states, arXiv:2606.20472v1, pp. 12–13, Definitions 7 and 8, eqs. (19)–(20), (25), (28)

import Mathlib
import Definitions.hex_99.hex_bb.Def_ManyBodyChirality_QuditPauli
import Definitions.hex_67.hex_19.Def_WildeQIT_partialTrace

open Matrix

namespace ManyBodyChirality

/-!
# Strong and weak symmetries, the canonical purification, supports and partial traces

T. D. Ellison et al., *Many-body chirality of topological stabilizer states*, arXiv:2606.20472v1,
Definition 7 (eqs. (19)–(20), p. 12) and Definition 8 (eq. (25), p. 13).

**Definition 7.** A unitary `O` is a strong symmetry of `ρ` if `Oρ = ρ = ρO†`; a unitary `g` is a
weak symmetry of `ρ` if `gρg† = ρ`.
**Definition 8.** The canonical purification of `ρ` on `A` is
`|Ψ_ρ⟩_{AA'} = ∑_j √ρ |j⟩_A ⊗ |j⟩_{A'}`.

**Formalization Note.**
* A doubled system has sites `ι × Bool`: `(i, false)` is the site `i` of the first layer `A`,
  `(i, true)` the co-located site `i'` of the second layer `A'`; its product basis is
  `ι × Bool → ZMod d`. Then `Ψ_ρ(x) = ⟨x_A|√ρ|x_{A'}⟩`; `√ρ` is the continuous functional
  calculus square root (for a density matrix, its positive square root), and `‖Ψ_ρ‖² = Tr ρ`.
* `onFirst O = O ⊗ I`, `onSecond O = I ⊗ O`, `doubled g = g ⊗ g*` on the doubled system.
* `IsSupportedOn O T`: `O = o_T ⊗ I_{T^c}` for some operator `o_T` on the sites `T`.
* `traceOut T M` is the partial trace of `M` over the sites in `T` (the published
  `WildeQIT.partialTraceLeft` after splitting the product basis into `T` and its complement).
-/

/-- **Definition 7.** `O` is a strong symmetry of `ρ`: `O` unitary, `Oρ = ρ = ρO†`. -/
def IsStrongSym {n : Type} [Fintype n] [DecidableEq n] (O ρ : Matrix n n ℂ) : Prop :=
  O ∈ Matrix.unitaryGroup n ℂ ∧ O * ρ = ρ ∧ ρ * Oᴴ = ρ

/-- **Definition 7.** `g` is a weak symmetry of `ρ`: `g` unitary, `gρg† = ρ`. -/
def IsWeakSym {n : Type} [Fintype n] [DecidableEq n] (g ρ : Matrix n n ℂ) : Prop :=
  g ∈ Matrix.unitaryGroup n ℂ ∧ g * ρ * gᴴ = ρ

/-- **Definition 8.** The canonical purification `|Ψ_ρ⟩ = ∑_j √ρ|j⟩ ⊗ |j⟩` as a vector on the
doubled system: `Ψ_ρ(x) = (√ρ)(x_A, x_{A'})`. -/
noncomputable def canonPurif {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ} [NeZero d]
    (ρ : Matrix (ι → ZMod d) (ι → ZMod d) ℂ) : (ι × Bool → ZMod d) → ℂ :=
  fun x => (cfc Real.sqrt ρ) (fun i => x (i, false)) (fun i => x (i, true))

/-- `O ⊗ I` on the doubled system (`O` on the first layer). -/
def onFirst {ι Q : Type} [Fintype ι] [DecidableEq Q] (O : Matrix (ι → Q) (ι → Q) ℂ) :
    Matrix (ι × Bool → Q) (ι × Bool → Q) ℂ :=
  Matrix.of fun x y =>
    O (fun i => x (i, false)) (fun i => y (i, false)) *
      if ∀ i, x (i, true) = y (i, true) then 1 else 0

/-- `I ⊗ O` on the doubled system (`O` on the second layer). -/
def onSecond {ι Q : Type} [Fintype ι] [DecidableEq Q] (O : Matrix (ι → Q) (ι → Q) ℂ) :
    Matrix (ι × Bool → Q) (ι × Bool → Q) ℂ :=
  Matrix.of fun x y =>
    (if ∀ i, x (i, false) = y (i, false) then 1 else 0) *
      O (fun i => x (i, true)) (fun i => y (i, true))

/-- `g ⊗ g*` on the doubled system (the weak-symmetry stabilizer of the canonical purification,
eqs. (28), (34)). -/
def doubled {ι Q : Type} [Fintype ι] [DecidableEq Q] (g : Matrix (ι → Q) (ι → Q) ℂ) :
    Matrix (ι × Bool → Q) (ι × Bool → Q) ℂ :=
  Matrix.of fun x y =>
    g (fun i => x (i, false)) (fun i => y (i, false)) *
      star (g (fun i => x (i, true)) (fun i => y (i, true)))

/-- Expectation value `⟨Φ|A|Φ⟩`. -/
def expect {n : Type} [Fintype n] (A : Matrix n n ℂ) (Φ : n → ℂ) : ℂ :=
  star Φ ⬝ᵥ (A *ᵥ Φ)

/-- The outer product `|Φ⟩⟨Φ|`. -/
def ketbra {n : Type} (Φ : n → ℂ) : Matrix n n ℂ := Matrix.of fun x y => Φ x * star (Φ y)

/-- Splitting the product basis of the sites `W` into `T` and its complement. -/
def splitAt {W Q : Type} [DecidableEq W] (T : Finset W) :
    (W → Q) ≃ (({w // w ∈ T} → Q) × ({w // w ∉ T} → Q)) :=
  Equiv.piEquivPiSubtypeProd (fun w => w ∈ T) fun _ => Q

/-- `O` is supported on the sites `T`: `O = o_T ⊗ I_{T^c}`. -/
def IsSupportedOn {W Q : Type} [Fintype W] [DecidableEq W] [Fintype Q] [DecidableEq Q]
    (O : Matrix (W → Q) (W → Q) ℂ) (T : Finset W) : Prop :=
  ∃ o : Matrix ({w // w ∈ T} → Q) ({w // w ∈ T} → Q) ℂ,
    O = Matrix.reindex (splitAt T).symm (splitAt T).symm (Matrix.kronecker o 1)

/-- Partial trace over the sites `T`: an operator on the complementary sites. -/
def traceOut {W Q : Type} [Fintype W] [DecidableEq W] [Fintype Q] [DecidableEq Q]
    (T : Finset W) (M : Matrix (W → Q) (W → Q) ℂ) :
    Matrix ({w // w ∉ T} → Q) ({w // w ∉ T} → Q) ℂ :=
  WildeQIT.partialTraceLeft (Matrix.reindex (splitAt T) (splitAt T) M)

end ManyBodyChirality


