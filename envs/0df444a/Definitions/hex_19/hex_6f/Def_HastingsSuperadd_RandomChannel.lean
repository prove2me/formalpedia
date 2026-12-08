-- Prove2me | Definitions.hex_19.hex_6f.Def_HastingsSuperadd_RandomChannel
-- name    : HastingsSuperadd_RandomChannel
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:30:10.579466+00:00
-- url     : https://prove2.me/theorems/196f6492-901d-56a8-b5ba-61c18e9865b1
-- title:
--   The law of the random channel: Haar unitaries $U_i$ and amplitudes $l_i$ with density $\propto l^{2N-1}e^{-NDl^2}$
-- statement:
--   A realization of the random channel is $(U_1,\dots,U_D;\,l_1,\dots,l_D)\in U(N)^D\times\mathbb R^D$. Its law is the product measure in which
--
--   - $U_1,\dots,U_D$ are independent and Haar distributed on $U(N)$;
--   - $l_1,\dots,l_D$ are independent, with density
--   $$P(l)=\frac{l^{2N-1}e^{-NDl^2}}{Z}\ \text{ on }[0,\infty),\qquad Z=\int_0^\infty l^{2N-1}e^{-NDl^2}\,dl=\frac{\Gamma(N)}{2(ND)^N},$$
--   and density $0$ on $(-\infty,0)$;
--   - the unitaries are independent of the amplitudes.
--
--   This is the law of the length of a Gaussian vector in $N$ complex dimensions (Eq. (15)).
--
--   **Formalization Note** The Haar measure is the published `QAdvFew.PoQOracle.Supplement.haarU`. The normalizer $Z$ is written as the integral above. For $N,D\ge1$ it is finite and positive, so the law is a probability measure. At $N=0$ or $D=0$ the integral diverges, and the definition then returns the zero measure; no statement in this mission uses those values.
-- source:
--   M. B. Hastings, Superadditivity of communication capacity using entangled inputs, arXiv:0809.3972v4, p. 2 (below Eq. (6)); p. 4, Eq. (15)

import Mathlib
import Definitions.hex_98.hex_ef.Def_QAdvFew_PoQOracle_Supplement_haarU

/-!
# The law of the random channel: Haar unitaries and the amplitudes `lᵢ`

Hastings, *Superadditivity of communication capacity using entangled inputs*, arXiv:0809.3972v4,
p. 2 (below Eq. (6)) and p. 4, Eq. (15) (PDF pp. 2, 4).

* `amplitudeDensity N D l = l^{2N−1} exp(−N D l²)` on `[0, ∞)` and `0` on `(−∞, 0)`, the unnormalized
  density of Eq. (15); `amplitudeNormalizer N D = ∫₀^∞ l^{2N−1} exp(−N D l²) dl` (equal to
  `Γ(N)/(2(ND)^N)`), so that the law integrates to one, as the page requires.
* `amplitudeLaw N D`, the probability law `ν_{N,D}` of one amplitude `lᵢ`.
* `Sample N D = U(N)^D × ℝ^D`, a realization `(U₁, …, U_D, l₁, …, l_D)`.
* `channelLaw N D = Haar^{⊗D} ⊗ ν_{N,D}^{⊗D}`: the `Uᵢ` independent Haar-distributed on `U(N)`
  (published `QAdvFew.PoQOracle.Supplement.haarU`), the `lᵢ` independent with law `ν_{N,D}`, and
  the unitaries independent of the amplitudes.
-/

noncomputable section

open MeasureTheory

namespace HastingsSuperadd

/-- The unnormalized density `l^{2N−1} exp(−N D l²)` of one amplitude `lᵢ ≥ 0` (Eq. (15),
arXiv:0809.3972v4, p. 4), and `0` for `l < 0`. -/
def amplitudeDensity (N D : ℕ) (l : ℝ) : ℝ :=
  if 0 ≤ l then l ^ (2 * N - 1) * Real.exp (-((N : ℝ) * D) * l ^ 2) else 0

/-- The proportionality constant of Eq. (15): `∫₀^∞ l^{2N−1} exp(−N D l²) dl`, so that
`P(l) = amplitudeDensity N D l / amplitudeNormalizer N D` integrates to one. -/
def amplitudeNormalizer (N D : ℕ) : ℝ :=
  ∫ l in Set.Ioi (0 : ℝ), l ^ (2 * N - 1) * Real.exp (-((N : ℝ) * D) * l ^ 2)

/-- The law `ν_{N,D}` of one amplitude: `P(l) dl` with `P(l) ∝ l^{2N−1} exp(−N D l²)` on `[0, ∞)`,
normalized (Eq. (15), arXiv:0809.3972v4, p. 4); the law of the length of a Gaussian vector in `N`
complex dimensions with variance `1/(ND)` per complex coordinate.

**Formalization Note** For `N, D ≥ 1` the normalizer is finite and positive and this is a
probability measure; at `N = 0` or `D = 0` the integral diverges and the placeholder is the zero
measure, which no statement uses (every statement has `N > D ≥ 1` or `N, D` beyond a threshold the
statement lets one choose). -/
def amplitudeLaw (N D : ℕ) : Measure ℝ :=
  volume.withDensity fun l => ENNReal.ofReal (amplitudeDensity N D l / amplitudeNormalizer N D)

/-- A realization `(U₁, …, U_D; l₁, …, l_D)` of the random channel: `D` unitaries on `ℂ^N` and `D`
real amplitudes. -/
abbrev Sample (N D : ℕ) := (Fin D → Matrix.unitaryGroup (Fin N) ℂ) × (Fin D → ℝ)

/-- The law of the random channel (arXiv:0809.3972v4, p. 2 below Eq. (6), and p. 4, Eq. (15)):
`U₁, …, U_D` independent Haar-distributed on `U(N)`, `l₁, …, l_D` independent with law `ν_{N,D}`,
and the unitaries independent of the amplitudes. -/
def channelLaw (N D : ℕ) : Measure (Sample N D) :=
  (Measure.pi fun _ : Fin D => QAdvFew.PoQOracle.Supplement.haarU (Fin N)).prod
    (Measure.pi fun _ : Fin D => amplitudeLaw N D)

end HastingsSuperadd


