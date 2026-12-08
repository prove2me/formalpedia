-- Prove2me | Definitions.hex_fe.hex_79.Def_AtomicOrbitalSim_DecayClass
-- name    : AtomicOrbitalSim_DecayClass
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:06:17.116364+00:00
-- url     : https://prove2.me/theorems/fe798e13-1f27-5625-afc9-7b620bc96ae2
-- title:
--   Block Frobenius norms, the decay class $\mathcal D(\zeta,\beta,\delta)$ (Definition 12) and $c(\zeta,\delta,d)=2d!(6/(\delta\zeta))^d$
-- statement:
--   A block matrix with $L\times L$ blocks $S_{IJ}$, $I,J\in\{1,\dots,n\}$, is a matrix indexed by $[n]\times[L]$ with entries in $\mathbb R$ or $\mathbb C$.
--
--   - $\|S_{IJ}\|_F=\big(\sum_{i,j}|S_{(I,i),(J,j)}|^2\big)^{1/2}$, the Frobenius norm of a block.
--   - **Decay bound relative to points** $r_1,\dots,r_n\in\mathbb R^d$: $\|S_{IJ}\|_F\le L\beta e^{-\zeta|r_I-r_J|}$ for all $I,J$.
--   - **Decay class** $\mathcal D(\zeta,\beta,\delta)$ (Definition 12): $S$ belongs to it if there are $\delta$-separated points $r_1,\dots,r_n\in\mathbb R^d$ with this decay bound.
--   - $c(\zeta,\delta,d)=2\,d!\,(6/(\delta\zeta))^d$, the prefactor of Eq. (12).
--
--   **Formalization Note** `DecayBound r ζ β S` fixes the points; `InDecayClass d ζ β δ S` is Definition 12 verbatim (existential in the points). The lemmas are stated with `DecayBound` for given separated points, which implies the existential form.
-- source:
--   Günther, Harrow, Sublinear-Depth Quantum Simulation of Electrons with Atomic Orbitals, arXiv:2610.00950v1, Definition 12, p. 11

import Mathlib
import Definitions.hex_c1.hex_6f.Def_AtomicOrbitalSim_Basic

set_option autoImplicit false

/-!
The decay class `D(ζ, β, δ)` of block matrices (Definition 12) and the constant `c(ζ, δ, d)`
(Günther, Harrow, arXiv:2610.00950v1, p. 11).

A block matrix with `L × L` blocks `S_{IJ}`, `I, J ∈ {1, …, n}`, is a matrix indexed by
`Fin n × Fin L`; the block `S_{IJ}` has entries `S_{(I,i),(J,j)}`.
-/

namespace AtomicOrbitalSim

/-- The Frobenius norm `‖S_{IJ}‖_F = (Σ_{i,j} |S_{(I,i),(J,j)}|²)^{1/2}` of the `(I, J)` block of a
block matrix with `L × L` blocks (Definition 12, p. 11). -/
noncomputable def blockFrob {n L : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    (S : Matrix (Fin n × Fin L) (Fin n × Fin L) 𝕜) (I J : Fin n) : ℝ :=
  Real.sqrt (∑ i : Fin L, ∑ j : Fin L, ‖S (I, i) (J, j)‖ ^ 2)

/-- The decay estimate of Definition 12 (p. 11) relative to a given family of points
`r_1, …, r_n ∈ ℝ^d`: `‖S_{IJ}‖_F ≤ L β e^{−ζ|r_I − r_J|}` for all `I, J`. -/
def DecayBound {d n L : ℕ} {𝕜 : Type*} [RCLike 𝕜] (r : Fin n → EuclideanSpace ℝ (Fin d))
    (ζ β : ℝ) (S : Matrix (Fin n × Fin L) (Fin n × Fin L) 𝕜) : Prop :=
  ∀ I J : Fin n, blockFrob S I J ≤ (L : ℝ) * β * Real.exp (-ζ * ‖r I - r J‖)

/-- The decay class `D(ζ, β, δ)` (Definition 12, p. 11): `S` (with `L × L` blocks) is in it if there
exist points `r_1, …, r_n ∈ ℝ^d` with `min_{I ≠ J} |r_I − r_J| ≥ δ` and
`‖S_{IJ}‖_F ≤ L β e^{−ζ|r_I − r_J|}`. -/
def InDecayClass {n L : ℕ} {𝕜 : Type*} [RCLike 𝕜] (d : ℕ) (ζ β δ : ℝ)
    (S : Matrix (Fin n × Fin L) (Fin n × Fin L) 𝕜) : Prop :=
  ∃ r : Fin n → EuclideanSpace ℝ (Fin d), IsSeparated r δ ∧ DecayBound r ζ β S

/-- The prefactor of Eq. (12): `c(ζ, δ, d) = 2 d! (6/(δζ))^d` (p. 11). -/
noncomputable def cDecay (ζ δ : ℝ) (d : ℕ) : ℝ :=
  2 * (Nat.factorial d : ℝ) * (6 / (δ * ζ)) ^ d

end AtomicOrbitalSim


