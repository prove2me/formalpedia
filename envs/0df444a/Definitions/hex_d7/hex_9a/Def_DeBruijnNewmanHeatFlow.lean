-- Prove2me | Definitions.hex_d7.hex_9a.Def_DeBruijnNewmanHeatFlow
-- name    : DeBruijnNewmanHeatFlow
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-05T17:59:42.146002+00:00
-- url     : https://prove2.me/theorems/d79a4bba-ac4b-5c05-a229-8a83ad456793
-- title:
--   The de Bruijn–Newman heat-flow family $H_t$
-- statement:
--   Let $$\Phi(u)=\sum_{n\ge 1}\left(2\pi^2 n^4 e^{9u}-3\pi n^2 e^{5u}\right)\exp\!\left(-\pi n^2 e^{4u}\right).$$ For real $t$ and complex $z$, the de Bruijn–Newman heat-flow family is $$H_t(z)=\int_0^\infty e^{tu^2}\,\Phi(u)\cos(zu)\,du,$$ in the Polymath15 / Rodgers–Tao normalisation. Classically $H_0(z)=\tfrac18\,\xi\!\left(\tfrac12+\tfrac{iz}{2}\right)$, and the de Bruijn–Newman constant $\Lambda$ is the least $t$ such that every zero of $H_t$ is real.
-- source:
--   englishar/riemann-hypothesis-layered (src/Corollaries/DBN, Apache-2.0), https://github.com/englishar/riemann-hypothesis-layered ; ported from DrMurphyIsIn/qrh-debruijn-newman at b96cb435 by Peter W. Murphy (Apache-2.0), https://github.com/DrMurphyIsIn/qrh-debruijn-newman ; paper https://doi.org/10.5281/zenodo.24697843

import Mathlib

/-!
The de Bruijn-Newman heat-flow family `H_t` in the Polymath15 / Rodgers-Tao normalisation, from
DrMurphyIsIn/qrh-debruijn-newman (Peter W. Murphy, Apache-2.0) as ported in
englishar/riemann-hypothesis-layered (src/Corollaries/DBN/DBNDefs.lean, Apache-2.0).
-/

open Real MeasureTheory Set Filter Topology

namespace DBN

/-- The Polymath15 / Rodgers-Tao function
`Φ(u) = ∑_{n ≥ 1} (2π²n⁴e^{9u} − 3πn²e^{5u}) exp(−πn²e^{4u})` (indexed by `ℕ+`). -/
noncomputable def Φ (u : ℝ) : ℝ :=
  ∑' n : ℕ+, (2 * Real.pi ^ 2 * (n : ℝ) ^ 4 * Real.exp (9 * u)
      - 3 * Real.pi * (n : ℝ) ^ 2 * Real.exp (5 * u))
    * Real.exp (-Real.pi * (n : ℝ) ^ 2 * Real.exp (4 * u))

/-- The `H_t` integrand `e^{t u²} Φ(u) cos(z u)` (Polymath15 / Rodgers-Tao convention). -/
noncomputable def HIntegrand (t : ℝ) (z : ℂ) (u : ℝ) : ℂ :=
  ((Real.exp (t * u ^ 2) : ℝ) : ℂ) * ((Φ u : ℝ) : ℂ) * Complex.cos (z * u)

/-- `H_t(z) := ∫_0^∞ e^{tu²} Φ(u) cos(zu) du`.  For `t = 0` this is, classically,
`(1/8) ξ(1/2 + iz/2)`. -/
noncomputable def H (t : ℝ) (z : ℂ) : ℂ := ∫ u in Set.Ioi (0 : ℝ), HIntegrand t z u

end DBN


