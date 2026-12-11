-- Prove2me | Definitions.hex_0a.hex_5c.Def_SingularityLab_Scalar_ThetaExpansion
-- name    : SingularityLab_Scalar_ThetaExpansion
-- status  : Definition
-- author  : @He Wang
-- created : 2026-12-10T18:42:54.161102+00:00
-- url     : https://prove2.me/theorems/0a5c08d5-7e49-56c1-a36b-c1a119e91222
-- title:
--   Scalar expansion associated with an amplitude
-- statement:
--   For real $d$ and functions $W,W':\mathbb R\to\mathbb R$, define the scalar expansion by
--   $$\operatorname{expansion}(d,W,W')(t)=\frac{d\,W'(t)}{W(t)}.$$
--   This is a total real-valued Lean definition using real division. Statements that use it as a logarithmic derivative separately impose $W(t)\ne0$ (or positivity) and genuine derivative assumptions; the definition itself imposes no geometric interpretation.
-- source:
--   He Wang, Singularity Theorems Formalization, frozen development commit 071b0d4aa4cc20b1bb6f24ee28eb852815b1e4a7; SingularityLab/Scalar/ThetaBridge.lean, SingularityLab.Scalar.expansion, lines 31–32. Publication snapshot 71bfd054da07a745863f0e1afdb08415dc7d9966; verified original source link https://github.com/iphysresearch/singularity-theorems-formalization/blob/71bfd054da07a745863f0e1afdb08415dc7d9966/SingularityLab/Scalar/ThetaBridge.lean#L31-L32. The exact Lean statement and proof are supplied to Prove2Me.
--
--   Published software citation: He Wang, Singularity Theorems Formalization, version 0.1.0. GitHub v0.1.0: https://github.com/iphysresearch/singularity-theorems-formalization/tree/v0.1.0 . Versioned declaration source: https://github.com/iphysresearch/singularity-theorems-formalization/blob/v0.1.0/SingularityLab/Scalar/ThetaBridge.lean#L31-L32 . Zenodo DOI: https://doi.org/10.5281/zenodo.25089525 . ORCID: 0000-0002-1353-391X. License: Apache-2.0 for source code and documentation; CC BY 4.0 only for separately enumerated author-owned PDF appendices (none included in this software release).

import Mathlib


/-!
# SG-01 §2.3: scalar θ/W bridge

On the region `W > 0` put `θ = d W' / W` (`d > 0`; in the geometric reading `d = n - 1` for a
timelike and `d = n - 2` for a null congruence in `n` spacetime dimensions).  From genuine
second-order differentiability we prove the Riccati identity

`θ' + θ² / d = d W'' / W`.

With the frozen focusing convention `θ' = -θ²/d - ‖σ‖² - ℛ` (`ℛ` a Ricci focusing coefficient,
`‖σ‖² ≥ 0` the shear square) this is equivalent to `W'' = -((ℛ + ‖σ‖²)/d) W`.

**Status of the geometric bridge.**  Everything in this file is an identity / implication between
*scalar* equations.  The Raychaudhuri equation enters only as an explicit hypothesis on real
functions `σsq`, `R`; it is *not* derived here from a connection, a geodesic congruence or a
curvature tensor (no such objects exist in this project yet, see `notes/SG_00_ENV.md`).
Status: "scalar identity proved; geometric bridge pending" (SG-02).

The blow-up `θ → -∞` at the first zero of `W` proved here is a statement about scalar functions.
Only after a bridge identifying `W` with the geometric Jacobi/volume amplitude of a congruence, with
the appropriate boundary conditions, may it be read as a caustic or focal point.  Even then it is
**not** geodesic incompleteness: an individual geodesic can be continued through a caustic.
-/

namespace SingularityLab.Scalar

open Set Filter Topology intervalIntegral

/-- The expansion `θ = d W' / W` associated with a Jacobi-type amplitude `W`. -/
noncomputable def expansion (d : ℝ) (W W' : ℝ → ℝ) (t : ℝ) : ℝ := d * W' t / W t

section Bridge

variable {d : ℝ} {W W' W'' : ℝ → ℝ} {t : ℝ}











end Bridge

section Focusing

variable {d T κ : ℝ} {W W' W'' a σsq R : ℝ → ℝ}





end Focusing

end SingularityLab.Scalar


