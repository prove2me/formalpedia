-- Prove2me | Definitions.hex_f6.hex_1e.Def_StabPolytopeMagic_InducedMeasure
-- name    : StabPolytopeMagic_InducedMeasure
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:28:13.87097+00:00
-- url     : https://prove2.me/theorems/f61e9e9d-cb59-5fec-b382-28b0a15c0167
-- title:
--   Random induced states: the induced measure $\pi_{d,k}$
-- statement:
--   For a finite index set $\iota$ ($d=|\iota|$) and an integer $k$, let $|\Psi\rangle$ be a uniformly distributed (Haar-random) unit vector of $\mathbb C^\iota\otimes\mathbb C^k$, and let
--   $$\rho_{d,k}=\mathrm{Tr}_{\mathbb C^k}|\Psi\rangle\langle\Psi|,\qquad (\rho_{d,k})_{ab}=\sum_{j=1}^k\Psi_{(a,j)}\overline{\Psi_{(b,j)}}.$$
--   The **induced measure** $\pi_{d,k}$ is the law of $\rho_{d,k}$, a probability measure on $d\times d$ complex matrices (Eq. (8)).
--
--   **Formalization Note** $\mathbb C^\iota\otimes\mathbb C^k$ is written in real coordinates $\mathbb R^{\iota\times k\times 2}$ (real and imaginary parts of each amplitude). This identification is an isometry, so the uniform probability on the real unit sphere $S^{2dk-1}$ (the normalized surface measure `volume.toSphere`) is the unitarily invariant probability on unit vectors of $\mathbb C^d\otimes\mathbb C^k$. Appendix D uses the same real sphere. Matrices carry the product (Borel) σ-algebra of their entries, as a scoped instance. The map $\Psi\mapsto\rho$ is continuous, hence measurable. For $k\ge1$ the measure has total mass one.
-- source:
--   Z. Liu and Z.-W. Liu, arXiv:2609.03944v3, Sec. IV, Eq. (8), p. 3; App. D, p. 9

import Mathlib

/-!
Random induced states (Z. Liu and Z.-W. Liu, arXiv:2609.03944v3, Sec. IV, Eq. (8), p. 3; App. D,
p. 9): `π_{d,k}` is the law of `ρ = Tr_{ℂ^k} |Ψ⟩⟨Ψ|` for a Haar-random (uniformly distributed)
unit vector `|Ψ⟩ ∈ ℂ^d ⊗ ℂ^k`.

Encoding. `ℂ^ι ⊗ ℂ^k ≅ ℂ^{ι × Fin k}` is written in real coordinates
`EuclideanSpace ℝ (ι × Fin k × Fin 2)` (`v (a, j, 0)`, `v (a, j, 1)` the real and imaginary parts of
`Ψ_{(a,j)}`); this identification is an isometry, so the uniform probability on the real unit
sphere `S^{2dk−1}` is the Haar (unitarily invariant) probability on unit vectors of `ℂ^d ⊗ ℂ^k`
(App. D, p. 10 uses the same real sphere). The uniform probability is the normalized surface
measure `Measure.toSphere volume`. The partial trace over the environment (the right factor) is
`ρ_{ab} = Σ_j Ψ_{(a,j)} conj(Ψ_{(b,j)})`. Matrices carry the product σ-algebra of their entries
(the Borel σ-algebra of `ℂ^{ι×ι}`), declared as a scoped instance.
-/

namespace StabPolytopeMagic

open MeasureTheory
open scoped ComplexConjugate

/-- The σ-algebra on complex square matrices: the product (= Borel) σ-algebra of the entries. -/
noncomputable scoped instance matrixMeasurableSpace {ι : Type*} : MeasurableSpace (Matrix ι ι ℂ) :=
  MeasurableSpace.pi

/-- Real coordinates of `ℂ^ι ⊗ ℂ^k`: real and imaginary part of each amplitude. -/
abbrev PureSpace (ι : Type*) (k : ℕ) := EuclideanSpace ℝ (ι × Fin k × Fin 2)

/-- The amplitude `Ψ_{(a,j)} ∈ ℂ` of the vector with real coordinates `v`. -/
def amplitude {ι : Type*} {k : ℕ} (v : PureSpace ι k) (a : ι) (j : Fin k) : ℂ :=
  ⟨v.ofLp (a, j, 0), v.ofLp (a, j, 1)⟩

/-- The reduced state `Tr_{ℂ^k} |Ψ⟩⟨Ψ|`: `ρ_{ab} = Σ_j Ψ_{(a,j)} conj(Ψ_{(b,j)})`. -/
noncomputable def reducedState {ι : Type*} {k : ℕ} (v : PureSpace ι k) : Matrix ι ι ℂ :=
  Matrix.of fun a b => ∑ j : Fin k, amplitude v a j * conj (amplitude v b j)

/-- The uniform (rotation-invariant) probability measure on the unit sphere of a
finite-dimensional real inner product space: the surface measure `volume.toSphere`, normalized to
total mass one. -/
noncomputable def uniformSphere (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    Measure (Metric.sphere (0 : E) 1) :=
  ((volume : Measure E).toSphere Set.univ)⁻¹ • (volume : Measure E).toSphere

/-- The induced measure `π_{d,k}` (Eq. (8), p. 3), `d = card ι`: the law of the reduced state
`Tr_{ℂ^k} |Ψ⟩⟨Ψ|` of a uniformly random unit vector `Ψ ∈ ℂ^ι ⊗ ℂ^k`. -/
noncomputable def inducedMeasure (ι : Type*) [Fintype ι] (k : ℕ) : Measure (Matrix ι ι ℂ) :=
  (uniformSphere (PureSpace ι k)).map fun v : Metric.sphere (0 : PureSpace ι k) 1 => reducedState v.1

end StabPolytopeMagic


