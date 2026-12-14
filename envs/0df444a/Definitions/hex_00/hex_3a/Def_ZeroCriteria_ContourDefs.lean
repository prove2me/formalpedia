-- Prove2me | Definitions.hex_00.hex_3a.Def_ZeroCriteria_ContourDefs
-- name    : ZeroCriteria_ContourDefs
-- status  : Definition
-- author  : @Meshaal Alenezi
-- created : 2026-12-14T07:25:13.587491+00:00
-- url     : https://prove2.me/theorems/003adbd0-11fe-5b6b-b53e-c1c12ee5fe37
-- title:
--   Boundary sets, admissible rectangles and finite zero counts
-- statement:
--   Definitions for contour zero counts:
--
--   1. `ParameterBoundary a b T` $=\{z:\operatorname{Re}z=a\ \text{or}\ \operatorname{Re}z=b\ \text{or}\ |\operatorname{Im}z|=T\}$, a superset of the boundary of the rectangle $[a,b]\times[-T,T]$;
--   2. `Strip (ε, T)` $=\{z:\tfrac12+\varepsilon<\operatorname{Re}z<1-\varepsilon,\ |\operatorname{Im}z|<T\}$;
--   3. an **admissible rectangle** for $f$ at $(\varepsilon,T)$ packages $0<\varepsilon<\tfrac14$, $T>0$, and $f(z)\ne0$ on `ParameterBoundary` $(\tfrac12+\varepsilon,1-\varepsilon,T)$;
--   4. `multiplicity f ρ` is the natural-number order of vanishing of $f$ at $\rho$ (Mathlib's `analyticOrderNatAt`, which is $0$ when the order is infinite);
--   5. `zeroCount S f` $=\sum_{\rho\in S}$ `multiplicity f ρ` for a finite set $S$.
--
--   **Formalization Note** Declared in the namespace `ZeroCriteria`.
-- source:
--   mfala22ss, prime-endings proof route, package 3 (2026), project https://github.com/mfala22ss/prime-endings, file results/rh-zero-criteria/ContourCount.lean, definitions

import Mathlib

namespace ZeroCriteria

open Filter Set
open scoped Topology

/-- A safe boundary superset for the strip rectangle. Nonvanishing on this
larger set is sufficient: no root-data tolerance is being hidden here. -/
def ParameterBoundary (a b T : ℝ) : Set ℂ :=
  {z | z.re = a ∨ z.re = b ∨ |z.im| = T}

/-- An appropriate strip for the right half critical-line argument. -/
def Strip (ε_T : ℝ × ℝ) : Set ℂ :=
  let ε := ε_T.1
  let T := ε_T.2
  {z | 1 / 2 + ε < z.re ∧ z.re < 1 - ε ∧ |z.im| < T}

/-- The two conditions normally packaged as an admissible contour: endpoint
values in the required range and no zero of the function on its boundary. -/
structure AdmissibleRectangle (f : ℂ → ℂ) (ε T : ℝ) where
  eps_pos : 0 < ε
  eps_lt_quarter : ε < 1 / 4
  vertical_height : 0 < T
  boundary_ne_zero : ∀ z, z ∈ ParameterBoundary (1 / 2 + ε) (1 - ε) T → f z ≠ 0

/-- The natural-valued order of vanishing. -/
noncomputable def multiplicity (f : ℂ → ℂ) (ρ : ℂ) : ℕ :=
  analyticOrderNatAt f ρ

/-- A finite sum of orders at a specified finite list of points. -/
noncomputable def zeroCount (S : Finset ℂ) (f : ℂ → ℂ) : ℕ :=
  ∑ ρ ∈ S, multiplicity f ρ

end ZeroCriteria


