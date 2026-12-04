-- Prove2me | Definitions.hex_af.hex_2d.Def_FractionalTorusHeatTrace_Lattice
-- name    : FractionalTorusHeatTrace_Lattice
-- status  : Definition
-- author  : @Shiv__0
-- created : 2026-12-01T08:14:44.532053+00:00
-- url     : https://prove2.me/theorems/af2d6ba3-280f-5476-b218-748c53cf33e5
-- title:
--   Lattice duality, stable subordinator measure, and scale-split trace definitions
-- statement:
--   Core definitions for the spectral-splitting framework on $d$-dimensional flat tori $\mathbb{T}^d = \mathbb{R}^d / \Lambda$.
--
--   For a $\mathbb{Z}$-submodule $\Lambda \subseteq \mathbb{R}^d$, this module defines the **dual lattice** $\Lambda^* = \{k \in \mathbb{R}^d : \langle k, v\rangle \in \mathbb{Z}\ \forall v \in \Lambda\}$, the **torus covolume** $\operatorname{vol}(\mathbb{T}^d) = \operatorname{covolume}(\Lambda)$, and the **shortest nonzero vector length** $\ell_{\min}(L) = \inf\{\|v\| : v \in L \setminus \{0\}\}$. It introduces the predicate `IsStableSubordinatorMeasure` characterizing a one-sided $(\alpha/2)$-stable subordinator probability measure $\mu_{\alpha/2}$ on $(0, \infty)$ via its Laplace transform $\int_{\mathbb{R}} e^{-\lambda u}\,d\mu_{\alpha/2}(u) = e^{-\lambda^{\alpha/2}}$ ($\lambda \ge 0$), together with the classical lattice theta trace $\Theta_{\Lambda^*}(s)$, the spatial-fractional heat trace $\mathcal{Z}_{\Lambda,\alpha}(t)$, the Weyl leading term $\operatorname{Weyl}_{\Lambda,\alpha}(t)$, the optimal scale-balancing cutoff $u_0^*(t)$, and the uniform Gaussian lattice remainder factors.
--
--   These definitions provide the shared geometric and measure-theoretic vocabulary used across all spatial-fractional and time-fractional trace theorems on flat tori.
--
--   **Formalization Note** The ambient space is `EuclideanSpace ℝ (Fin d)`, $\mu_{\alpha/2}$ is modeled via `MeasureTheory.Measure ℝ` with `IsProbabilityMeasure` and `μ (Set.Iic 0) = 0`, and $\operatorname{vol}(\mathbb{T}^d)$ uses Mathlib's `ZLattice.covolume Λ volume`.
-- source:
--   Bochner 1949 (doi:10.1073/pnas.35.7.368); Roncal-Stinga 2016 (arXiv:1209.6104)

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.LinearAlgebra.BilinearForm.DualLattice
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic

set_option autoImplicit false

open MeasureTheory
open scoped RealInnerProductSpace

namespace FractionalTorusHeatTrace

/-- The dual lattice `Λ* = {k ∈ ℝ^d : ∀ v ∈ Λ, ⟪k, v⟫ ∈ ℤ}` of a lattice
`Λ ⊆ EuclideanSpace ℝ (Fin d)` with respect to the Euclidean inner product. -/
noncomputable def dualLattice {d : ℕ}
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d))) :
    Submodule ℤ (EuclideanSpace ℝ (Fin d)) :=
  LinearMap.BilinForm.dualSubmodule (innerₗ (EuclideanSpace ℝ (Fin d))) Λ

/-- The covolume `vol(ℝ^d / Λ)` of the flat torus `T^d = ℝ^d / Λ` with respect to
the canonical Lebesgue/Haar volume on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def torusCovolume {d : ℕ}
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d))) : ℝ :=
  ZLattice.covolume Λ volume

/-- The shortest nonzero vector length `l_min(L) = inf { ‖v‖ : v ∈ L, v ≠ 0 }`
of a lattice `L ⊆ EuclideanSpace ℝ (Fin d)`. -/
noncomputable def shortestNonzeroLength {d : ℕ}
    (L : Submodule ℤ (EuclideanSpace ℝ (Fin d))) : ℝ :=
  sInf { r : ℝ | ∃ v ∈ L, v ≠ 0 ∧ r = ‖v‖ }

/-- Predicate characterizing a one-sided `(α/2)`-stable subordinator probability measure
`μ_{α/2}` on `(0, ∞)` via its Laplace transform `∫ exp(-λ u) dμ(u) = exp(-λ^(α/2))`. -/
structure IsStableSubordinatorMeasure (α : ℝ) (μ : Measure ℝ) : Prop where
  isProb : IsProbabilityMeasure μ
  supported_pos : μ (Set.Iic 0) = 0
  laplace : ∀ lam : ℝ, 0 ≤ lam →
    ∫ u : ℝ, Real.exp (-lam * u) ∂μ = Real.exp (-lam ^ (α / 2))

/-- The classical lattice theta trace `Θ_{Λ*}(s) = ∑_{k ∈ Λ*} exp(-4π² s ‖k‖²)`. -/
noncomputable def classicalThetaTrace {d : ℕ}
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d))) (s : ℝ) : ℝ :=
  ∑' k : dualLattice Λ,
    Real.exp (-4 * Real.pi ^ 2 * s * ‖(k : EuclideanSpace ℝ (Fin d))‖ ^ 2)

/-- The spatial-fractional heat trace `Z_{Λ,α}(t) = ∑_{k ∈ Λ*} exp(-t (2π ‖k‖)^α)`
of `(-Δ_{T^d})^(α/2)`. -/
noncomputable def fractionalHeatTrace {d : ℕ}
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d))) (α t : ℝ) : ℝ :=
  ∑' k : dualLattice Λ,
    Real.exp (-t * (2 * Real.pi * ‖(k : EuclideanSpace ℝ (Fin d))‖) ^ α)

/-- The nonzero dual-lattice spatial sum `∑_{n ∈ Λ \ {0}} exp(-‖n‖² / (4s))` appearing
in the Poisson-summed classical theta trace. -/
noncomputable def dualSpatialNonzeroSum {d : ℕ}
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d))) (s : ℝ) : ℝ :=
  ∑' n : { n : Λ // (n : EuclideanSpace ℝ (Fin d)) ≠ 0 },
    Real.exp (-‖(n : EuclideanSpace ℝ (Fin d))‖ ^ 2 / (4 * s))

/-- The nonzero spectral sum `∑_{k ∈ Λ* \ {0}} exp(-4π² s ‖k‖²)` of excited modes. -/
noncomputable def spectralNonzeroSum {d : ℕ}
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d))) (s : ℝ) : ℝ :=
  ∑' k : { k : dualLattice Λ // (k : EuclideanSpace ℝ (Fin d)) ≠ 0 },
    Real.exp (-4 * Real.pi ^ 2 * s * ‖(k : EuclideanSpace ℝ (Fin d))‖ ^ 2)

/-- The Weyl leading coefficient
`vol(T^d) * (2 Γ(d/α) / ((4π)^(d/2) α Γ(d/2)))`. -/
noncomputable def weylConstant (d : ℕ)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d))) (α : ℝ) : ℝ :=
  torusCovolume Λ *
    (2 * Real.Gamma ((d : ℝ) / α) /
      ((4 * Real.pi) ^ ((d : ℝ) / 2) * α * Real.Gamma ((d : ℝ) / 2)))

/-- The small-`t` Weyl leading term `Weyl_{Λ,α}(t) = weylConstant d Λ α * t^(-d/α)`. -/
noncomputable def weylLeadingTerm (d : ℕ)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d))) (α t : ℝ) : ℝ :=
  weylConstant d Λ α * t ^ (-((d : ℝ) / α))

/-- The optimal scale-balancing cutoff
`u₀*(t) = (l_min(Λ) / (4π l_min(Λ*))) * t^(-2/α)`. -/
noncomputable def optimalScaleCutoff {d : ℕ}
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d))) (α t : ℝ) : ℝ :=
  (shortestNonzeroLength Λ / (4 * Real.pi * shortestNonzeroLength (dualLattice Λ))) *
    t ^ (-(2 : ℝ) / α)

/-- Peak prefactor bounding `x^(d/2) exp(-c x)` relative to `exp(-c)` for `x ≥ 1`
and `c ≥ π l_min(Λ) l_min(Λ*)`. Equals `1` whenever `2π l_min(Λ) l_min(Λ*) ≥ d`. -/
noncomputable def spatialPeakFactor (d : ℕ)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d))) : ℝ :=
  max 1
    (((d : ℝ) /
      (2 * Real.exp 1 *
        (Real.pi * shortestNonzeroLength Λ * shortestNonzeroLength (dualLattice Λ)))) ^
      ((d : ℝ) / 2) * Real.exp ((d : ℝ) / 2))

/-- Uniform Gaussian-weighted spatial lattice sum after factoring out
`exp(-π l_min(Λ) l_min(Λ*))`. -/
noncomputable def spatialGaussianFactor {d : ℕ}
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d))) : ℝ :=
  ∑' n : { n : Λ // (n : EuclideanSpace ℝ (Fin d)) ≠ 0 },
    Real.exp (-Real.pi *
      (shortestNonzeroLength (dualLattice Λ) / shortestNonzeroLength Λ) *
      (‖(n : EuclideanSpace ℝ (Fin d))‖ ^ 2 - shortestNonzeroLength Λ ^ 2))

/-- Uniform Gaussian-weighted spectral lattice sum after factoring out
`exp(-π l_min(Λ) l_min(Λ*))`. -/
noncomputable def spectralGaussianFactor {d : ℕ}
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d))) : ℝ :=
  ∑' k : { k : dualLattice Λ // (k : EuclideanSpace ℝ (Fin d)) ≠ 0 },
    Real.exp (-Real.pi *
      (shortestNonzeroLength Λ / shortestNonzeroLength (dualLattice Λ)) *
      (‖(k : EuclideanSpace ℝ (Fin d))‖ ^ 2 -
        shortestNonzeroLength (dualLattice Λ) ^ 2))

end FractionalTorusHeatTrace


