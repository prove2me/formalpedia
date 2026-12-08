-- Prove2me | Definitions.hex_4c.hex_bd.Def_KeylQIT_Coding_Basic
-- name    : KeylQIT_Coding_Basic
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T14:28:44.542122+00:00
-- url     : https://prove2.me/theorems/4cbd180e-8d6e-5bff-a67f-dbd3e63509fb
-- title:
--   The classical algebra C(X) of a finite alphabet, and achievable rates and capacities for an error quantity (Definition 6.1.1)
-- statement:
--   Definitions for Section 6.1 of Keyl, *Fundamentals of Quantum Information Theory*, as used in Section 6.2, on top of the shared capacity layer `KeylQIT.Capacity` (observable algebras `ObsAlg`, the cb-norm (6.1), `IsChannel`, tensor powers, `errorDelta` (6.2), `classicalAlg d` $=\mathcal C_d$ (6.4) and `classicalCapacity` $C_c(T)=C(T,\mathcal C_2)$ (6.11)).
--
--   - `diagAlg X`: the classical algebra $\mathcal C(X)$ of a finite alphabet $X$ (Subsection 6.2.1, p. 81), realized as the diagonal matrices in $\mathcal B(\mathbb C^X)$ (p. 88).
--   - `IsAchievableFor Δ c`, `capacityOf Δ`: Definition 6.1.1, p. 79, for an arbitrary family of error quantities $\Delta(M,N)$ in place of $\Delta(T^{\otimes M},\mathcal B^{\otimes N})$: $c\ge0$ is achievable if $\Delta(M_j,N_j)\to0$ for every pair of sequences with $M_j\to\infty$ and $\limsup_j N_j/M_j<c$; the capacity is the supremum of achievable rates in $[0,\infty]$.
--
--   **Formalization Note.** Section 6.2 uses Definition 6.1.1 three times with different error quantities ($C_c$, $C_{c,1}$, $C_e$); `capacityOf` factors it through $\Delta$, and `capacityOf (fun M N => errorDelta …)` is the shared `KeylQIT.Capacity.classicalCapacity`. A linear map on an observable algebra is represented by a linear map of the ambient matrix algebra; only its values on the algebra enter.
-- source:
--   Keyl, Fundamentals of Quantum Information Theory, arXiv:quant-ph/0202122v1, Subsection 2.1.1, Definition 2.3.1, Definition 6.1.1 and Equations (6.1), (6.2), (6.4), (6.11), Subsection 6.2.1, pp. 11, 20, 78–81

import Mathlib
import Definitions.hex_64.hex_bc.Def_KeylQIT_Capacity_Basic

open scoped Matrix Kronecker ENNReal NNReal ComplexOrder

/-!
# Channels, the cb-norm and capacities (Keyl, Chapter 6, Section 6.1), for Section 6.2

M. Keyl, *Fundamentals of Quantum Information Theory*, arXiv:quant-ph/0202122v1,
Subsection 2.1.1 (observable algebras, pp. 11–12), Definition 2.3.1 (channels, p. 20),
Section 6.1 (pp. 78–80) and Subsection 6.2.1 (classical algebras `C(X)`, p. 81).

This module builds on the shared capacity layer `KeylQIT.Capacity` (cb-norm, channels, tensor
powers, `Δ`, `C(T, 𝔅)`, `C_c(T) = KeylQIT.Capacity.classicalCapacity`). New here: the classical algebra `C(X)` on an arbitrary finite
alphabet `X` (`diagAlg X`), and the capacity `capacityOf Δ` of an arbitrary family of error
quantities `Δ(M, N)` (Definition 6.1.1 with `Δ(T^{⊗M}, 𝔅^{⊗N})` replaced by `Δ M N`), which
Section 6.2 instantiates three times (`C_c`, `C_{c,1}`, `C_e`).

* `ℂ^ι` is indexed by a finite type `ι`; `B(ℂ^ι)` is `Matrix ι ι ℂ` with the operator norm.
* An observable algebra is a `StarSubalgebra ℂ (Matrix ι ι ℂ)`; `B(ℂ^ι)` is `⊤`, the classical
  algebra `C(X)` is the algebra of diagonal matrices on `ℂ^X` (p. 88).
* Channels are in the Heisenberg picture: `T : A₁ → A₂` is a unital completely positive map,
  represented by a linear map on the ambient matrix algebras (only its values on `A₁` enter).
-/

noncomputable section

namespace KeylQIT.Coding

variable {ι ι₁ ι₂ κ₁ κ₂ : Type*}

/-- The **classical algebra** `C(X)` of a finite alphabet `X` (Subsection 6.2.1, p. 81),
realized as the diagonal matrices in `B(ℂ^X)` (p. 88). -/
def diagAlg (X : Type*) [Fintype X] [DecidableEq X] : KeylQIT.Capacity.ObsAlg X :=
  StarAlgebra.adjoin ℂ (Set.range (Matrix.diagonal : (X → ℂ) → Matrix X X ℂ))

variable [Fintype ι₁] [DecidableEq ι₁] [Fintype ι₂] [DecidableEq ι₂]
  [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]

/-- **Achievable rate** for a family of error quantities `Δ M N` (Definition 6.1.1, p. 79, where
`Δ M N = Δ(T^{⊗M}, 𝔅^{⊗N})`): `c ≥ 0` is achievable if for any pair of sequences `M_j, N_j` with
`M_j → ∞` and `limsup_j N_j / M_j < c` we have `lim_j Δ(M_j, N_j) = 0` (ratio in `[0, ∞]`). -/
def IsAchievableFor (Δ : ℕ → ℕ → ℝ≥0∞) (c : ℝ≥0) : Prop :=
  ∀ M N : ℕ → ℕ, Filter.Tendsto M Filter.atTop Filter.atTop →
    Filter.limsup (fun j => (N j : ℝ≥0∞) / (M j : ℝ≥0∞)) Filter.atTop < (c : ℝ≥0∞) →
    Filter.Tendsto (fun j => Δ (M j) (N j)) Filter.atTop (nhds 0)

/-- The **capacity** belonging to `Δ` (Definition 6.1.1, p. 79): the supremum of all achievable
rates, in `[0, ∞]`. -/
def capacityOf (Δ : ℕ → ℕ → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ (c : ℝ≥0) (_ : IsAchievableFor Δ c), (c : ℝ≥0∞)

end KeylQIT.Coding


