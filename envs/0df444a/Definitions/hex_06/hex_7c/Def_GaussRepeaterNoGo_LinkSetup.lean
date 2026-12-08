-- Prove2me | Definitions.hex_06.hex_7c.Def_GaussRepeaterNoGo_LinkSetup
-- name    : GaussRepeaterNoGo_LinkSetup
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T08:44:01.177906+00:00
-- url     : https://prove2.me/theorems/067caf9d-4843-56f6-b929-8de999b288fe
-- title:
--   Lemma 6 set-up: link states sent through $\mathcal A_{\gamma_k}$, and Gaussian CP maps separable across the repeater nodes (QCM level)
-- statement:
--   There are $s+1$ repeater nodes ($r=s+1$). For each link $\ell<s$ (the paper's $k=\ell+1$), node $\ell$ prepares a Gaussian state with QCM $V_\ell$ on $A_{k+1,k}A_{k+1,k+1}$ (any numbers of modes $n_\ell$, $m_\ell$) and sends $A_{k+1,k+1}$ to node $\ell+1$ through $\mathcal A_{\gamma_\ell}$. The QCM of all link modes is $\bigoplus_\ell(\mathrm{id}\otimes\mathcal A_{\gamma_\ell})(V_\ell)$; a kept mode of link $\ell$ belongs to node $\ell$, a received one to node $\ell+1$.
--   A Gaussian CP map separable across the nodes acts on the QCM by finitely many steps, each one of: a Gaussian channel $(X,Y)$ (complete positivity condition as for one party) whose $X$ and $Y$ are block diagonal with respect to the nodes owning the input and output modes, i.e. a product of node-local Gaussian channels; a homodyne measurement of one mode; a Gaussian CP map whose Choi QCM satisfies $\Gamma\ge\bigoplus_k\Gamma_k$ for node-local QCMs $\Gamma_k$ (Werner–Wolf, Appendix A), acting by $\tilde\Gamma_{O'}-\tilde\Gamma_{O'O}(V+\tilde\Gamma_O)^{+}\tilde\Gamma_{OO'}$. Each output mode has an owner. `nodePairQCM own p q W` is the QCM of the modes of node $p$ (first party) and node $q$ (second party).
--
--   **Formalization Note** Link modes form the dependent sum `Σ ℓ, Fin (n ℓ) ⊕ Fin (m ℓ)`; the block-diagonal QCM is Mathlib's `blockDiagonal'`. $\Gamma\ge\bigoplus_k\Gamma_k$ is "there is a QCM $\Gamma_{\rm loc}$ vanishing between modes of different nodes with $\Gamma-\Gamma_{\rm loc}$ positive semidefinite" (a block-diagonal real symmetric matrix is $\ge i\Omega$ exactly when each block is). Node-local Gaussian unitaries have no finite Choi QCM, so products of local channels are a separate step. Every branch of a multipartite GLOCC protocol is a composition of these steps.
-- source:
--   arXiv:2606.05097v2, p. 4 (set-up before Lemma 6, Fig. 2) and Appendix A, p. 6

import Mathlib
import Definitions.hex_a7.hex_df.Def_GaussEITomo_Phase
import Definitions.hex_2e.hex_8b.Def_GaussRepeaterNoGo_PhaseSpace
import Definitions.hex_e8.hex_a2.Def_GaussRepeaterNoGo_GaussOpQCM

open scoped MatrixOrder ComplexOrder
open QAlgorithms.Papers.Independent.Support50.P14 (InterleavedQuadrature OscillatorCovariance)
open GaussEITomo (Omega IsValidCov zflip)

/-!
# The repeater link set-up of Lemma 6 and Gaussian CP maps separable across the nodes

Ahmed, Smith, arXiv:2606.05097v2, p. 4 (set-up before Lemma 6, Fig. 2) and Appendix A, p. 6.

There are `s + 1` repeater nodes `R_1, …, R_{s+1}` (the paper's `r = s + 1 ≥ 2` when `s ≥ 1`),
indexed by `Fin (s + 1)` (node `k` here is the paper's `R_{k+1}`). For each link `ℓ : Fin s`
(the paper's `k = ℓ + 1`), node `ℓ` prepares a Gaussian state with QCM `V ℓ` on
`A_{k+1,k} A_{k+1,k+1}` — `n ℓ` modes kept (`Sum.inl`) and `m ℓ` modes sent (`Sum.inr`), any
numbers — and sends `A_{k+1,k+1}` to node `ℓ + 1` through the attenuation channel
`A_{γ_{k+1}}` (`γ ℓ` here). The resulting QCM on all link modes is the direct sum
`⊕_ℓ (id ⊗ A_{γ ℓ})(V ℓ)` (`linkQCM`); a kept mode of link `ℓ` belongs to node `ℓ`, a sent one to
node `ℓ + 1` (`linkOwner`).

A Gaussian CP map separable across the nodes acts, at QCM level, by finitely many steps
(`SepReach`), each of which is one of
* a Gaussian channel `(X, Y)` that is a tensor product of node-local Gaussian channels: `X` and `Y`
  are block diagonal with respect to the owners of the input and output modes (this contains every
  node-local Gaussian unitary, ancilla, partial trace and attenuation, and products of them);
* a homodyne measurement of one mode (by the node holding it; QCM outcome-independent);
* a Gaussian CP map whose Choi QCM `Γ` satisfies `Γ ≥ ⊕_k Γ_k` with node-local QCMs `Γ_k`
  (Werner–Wolf [39], Appendix A: "the QCM of its associated Choi operator satisfies
  `Γ_{AA'} ≥ ⊕_k Γ_{(AA')_k}`"); `Γ − Γ_loc` is positive semidefinite where `Γ_loc` is a QCM that
  vanishes between modes of different nodes.
Modes may be created and destroyed at every step; each output mode has an owner. Every branch of
a multipartite GLOCC protocol is such a composition.
-/

namespace GaussRepeaterNoGo

/-- The link modes: for each link `ℓ`, `n ℓ` modes kept by node `ℓ` (`Sum.inl`) and `m ℓ` modes
sent to node `ℓ + 1` (`Sum.inr`). -/
abbrev LinkMode (s : ℕ) (n m : Fin s → ℕ) : Type := Σ ℓ : Fin s, (Fin (n ℓ) ⊕ Fin (m ℓ))

/-- The node holding a link mode after the transmission: node `ℓ` holds the kept modes of link
`ℓ`, node `ℓ + 1` the received ones. -/
def linkOwner {s : ℕ} {n m : Fin s → ℕ} : LinkMode s n m → Fin (s + 1)
  | ⟨ℓ, Sum.inl _⟩ => ℓ.castSucc
  | ⟨ℓ, Sum.inr _⟩ => ℓ.succ

/-- The QCM of all link modes after the transmissions: the direct sum over the links of
`(id ⊗ A_{γ ℓ})(V ℓ)`, the attenuation acting on the sent modes of each link. -/
noncomputable def linkQCM {s : ℕ} {n m : Fin s → ℕ} (γ : Fin s → ℝ)
    (V : ∀ ℓ, OscillatorCovariance (Fin (n ℓ) ⊕ Fin (m ℓ))) :
    OscillatorCovariance (LinkMode s n m) :=
  (Matrix.blockDiagonal' (fun ℓ => attenB (γ ℓ) (V ℓ))).submatrix
    (fun a => ⟨a.1.1, (a.1.2, a.2)⟩) (fun a => ⟨a.1.1, (a.1.2, a.2)⟩)

/-- QCM image of a Gaussian channel `(X, Y)` on the whole system: `X V Xᵀ + Y`. -/
def channelAll {O O' : Type} [Fintype O]
    (X : Matrix (O' × Fin 2) (O × Fin 2) ℝ) (Y : OscillatorCovariance O')
    (V : OscillatorCovariance O) : OscillatorCovariance O' :=
  X * V * X.transpose + Y

/-- Post-measurement QCM after homodyne detection of the position quadrature of the mode `o₀`:
the mode is removed and `V'_{ab} = V_{ab} − V_{a,x} V_{x,b} / V_{x,x}`, `x = (o₀, 0)`. -/
noncomputable def homodyneAll {O : Type} [DecidableEq O] (o₀ : O)
    (V : OscillatorCovariance O) : OscillatorCovariance {o // o ≠ o₀} :=
  fun a c =>
    V (a.1.1, a.2) (c.1.1, c.2) -
      V (a.1.1, a.2) (o₀, 0) * V (o₀, 0) (c.1.1, c.2) / V (o₀, 0) (o₀, 0)

/-- Output QCM of the Gaussian CP map `O → O'` with Choi QCM `Γ` (Giedke–Cirac [17]; Appendix A,
`V'_{A'} = (V_A + Γ̃_{AA'})/(V_A + Γ̃_A)`): `Γ̃_{O'} − Γ̃_{O'O} (V + Γ̃_O)^{+} Γ̃_{OO'}`, with
`Γ̃ = (Λ_O ⊕ I_{O'}) Γ (Λ_O ⊕ I_{O'})` and the inverse taken on the support. -/
noncomputable def choiAll {O O' : Type} [Fintype O] [DecidableEq O] [Fintype O'] [DecidableEq O']
    (Γ : OscillatorCovariance (O ⊕ O')) (V : OscillatorCovariance O) : OscillatorCovariance O' :=
  let G := choiTilde Γ
  let P : OscillatorCovariance O' := fun a c => G (Sum.inr a.1, a.2) (Sum.inr c.1, c.2)
  let C : Matrix (O' × Fin 2) (O × Fin 2) ℝ := fun a b => G (Sum.inr a.1, a.2) (Sum.inl b.1, b.2)
  let D : OscillatorCovariance O := fun b c => V b c + G (Sum.inl b.1, b.2) (Sum.inl c.1, c.2)
  P - C * pinvSym D * C.transpose

/-- `Γ` (a matrix on the quadratures of modes with owners `own`) dominates a node-local QCM:
there is a QCM `Γ_loc` vanishing between modes of different nodes (i.e. `Γ_loc = ⊕_k Γ_k` with
`Γ_k ≥ iΩ`) such that `Γ − Γ_loc` is positive semidefinite (`Γ ≥ ⊕_k Γ_k`, Werner–Wolf [39]). -/
def IsSeparableChoi {J P : Type} [Fintype J] [DecidableEq J] (own : J → P)
    (Γ : OscillatorCovariance J) : Prop :=
  ∃ Γloc : OscillatorCovariance J, IsValidCov Γloc ∧
    (∀ a b : J × Fin 2, own a.1 ≠ own b.1 → Γloc a b = 0) ∧ (Γ - Γloc).PosSemidef

/-- `W` (on modes `O` with owners `own`) is the QCM, after some outcome branch, of a Gaussian CP
map separable across the `s + 1` nodes applied to a state with QCM `V₀` on modes `I` with owners
`own₀`: finitely many steps, each a product of node-local Gaussian channels, a homodyne
measurement of one mode, or a Gaussian CP map whose Choi QCM dominates a node-local QCM. -/
inductive SepReach {s : ℕ} {I : Type} [Fintype I] [DecidableEq I] (own₀ : I → Fin (s + 1))
    (V₀ : OscillatorCovariance I) :
    (O : Type) → [Fintype O] → [DecidableEq O] → (O → Fin (s + 1)) → OscillatorCovariance O → Prop
  | refl : SepReach own₀ V₀ I own₀ V₀
  | channel {O₁ O₂ : Type} [Fintype O₁] [DecidableEq O₁] [Fintype O₂] [DecidableEq O₂]
      {own₁ : O₁ → Fin (s + 1)} {W : OscillatorCovariance O₁} (own₂ : O₂ → Fin (s + 1))
      (X : Matrix (O₂ × Fin 2) (O₁ × Fin 2) ℝ) (Y : OscillatorCovariance O₂) :
      SepReach own₀ V₀ O₁ own₁ W → IsPhysicalChannel X Y →
      (∀ a b, own₂ a.1 ≠ own₁ b.1 → X a b = 0) → (∀ a b, own₂ a.1 ≠ own₂ b.1 → Y a b = 0) →
      SepReach own₀ V₀ O₂ own₂ (channelAll X Y W)
  | homodyne {O₁ : Type} [Fintype O₁] [DecidableEq O₁] {own₁ : O₁ → Fin (s + 1)}
      {W : OscillatorCovariance O₁} (o₀ : O₁) :
      SepReach own₀ V₀ O₁ own₁ W →
      SepReach own₀ V₀ {o // o ≠ o₀} (fun o => own₁ o.1) (homodyneAll o₀ W)
  | choi {O₁ O₂ : Type} [Fintype O₁] [DecidableEq O₁] [Fintype O₂] [DecidableEq O₂]
      {own₁ : O₁ → Fin (s + 1)} {W : OscillatorCovariance O₁} (own₂ : O₂ → Fin (s + 1))
      (Γ : OscillatorCovariance (O₁ ⊕ O₂)) :
      SepReach own₀ V₀ O₁ own₁ W → IsSeparableChoi (Sum.elim own₁ own₂) Γ →
      SepReach own₀ V₀ O₂ own₂ (choiAll Γ W)

/-- The QCM of the modes held by node `p` (first party) and node `q` (second party), as a
bipartite QCM on `{o // own o = p} ⊕ {o // own o = q}`. -/
def nodePairQCM {O P : Type} (own : O → P) (p q : P) (W : OscillatorCovariance O) :
    OscillatorCovariance ({o // own o = p} ⊕ {o // own o = q}) :=
  W.submatrix (fun a => (Sum.elim Subtype.val Subtype.val a.1, a.2))
    (fun a => (Sum.elim Subtype.val Subtype.val a.1, a.2))

end GaussRepeaterNoGo


