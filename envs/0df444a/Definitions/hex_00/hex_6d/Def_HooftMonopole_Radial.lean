-- Prove2me | Definitions.hex_00.hex_6d.Def_HooftMonopole_Radial
-- name    : HooftMonopole_Radial
-- status  : Definition
-- author  : @steinfurt
-- created : 2026-12-11T14:36:28.792502+00:00
-- url     : https://prove2.me/theorems/006d6a4a-f668-541e-a7bc-92c70146267b
-- title:
--   The radial energy, asymptotic profiles and radial monopole of the 't Hooft (1974) hedgehog ansatz
-- statement:
--   **The radial reduction of the hedgehog ansatz for the 't Hooft--Polyakov monopole.**
--
--   Let $e>0$ be the gauge coupling, $\lambda>0$ the Higgs self-coupling and $F>0$ the vacuum expectation value; physical space and isospin space are both $\mathbb R^3$. For radial profiles $q,w:\mathbb R\to\mathbb R$ the spherically symmetric (hedgehog) configuration of eq. (2.8) is
--
--   $$
--   Q_a(x)=x_a\,q(|x|),\qquad W^a_{\ i}(x)=\varepsilon_{iab}\,x_b\,w(|x|).
--   $$
--
--   This definition packages four properties of a pair $(q,w)$:
--
--   1. **Regularity.** The fields $Q=\mathrm{hedgehogHiggs}(q)$ and $W=\mathrm{hedgehogGauge}(w)$ are $C^\infty$ on $\mathbb R^3$; in particular the profiles are smooth and satisfy the parity conditions at the origin under which $Q_a(x)=x_aq(|x|)$ and $W^a_{\ i}(x)=\varepsilon_{iab}x_bw(|x|)$ are smooth there.
--   2. **Finite reduced energy.** The function $r\mapsto r^2\,\mathcal E_{\mathrm{rad}}(r)$ is integrable on $(0,\infty)$, where $\mathcal E_{\mathrm{rad}}$ is the radial energy integrand of eq. (2.9); the total energy is
--   $$
--   E=4\pi\int_0^\infty r^2\,\mathcal E_{\mathrm{rad}}(r)\,dr=\mathrm{radialEnergy}(e,\lambda,F,q,w).
--   $$
--   3. **Radial stationarity.** For every $C^\infty$ pair of variations $(\delta q,\delta w)$ with compact support contained in $r>0$,
--   $$
--   \left.\frac{d}{dt}\right|_{t=0}\mathrm{radialEnergy}(e,\lambda,F,q+t\delta q,w+t\delta w)=0 .
--   $$
--   These are the Euler--Lagrange equations (2.12)--(2.13) of the reduced one-dimensional problem.
--   4. **Far field.** The profiles approach the power laws (2.14)--(2.15), $Q(r)\sim F/r$ and $W(r)\sim -1/(e r^2)$, with exponentially small corrections to the profiles and to their first derivatives.
--
--   The predicate separates the one-dimensional radial content of the monopole problem (smoothness of the fields, finite energy, criticality of the reduced functional, and the far-field profile) from the three-dimensional statements that the ansatz is a genuine static solution and that its gauge-invariant field is that of a magnetic monopole.
--
--   **Formalization Note** $\mathbb R^3$ is `EuclideanSpace ℝ (Fin 3)`; derivatives are Fréchet derivatives; the `deriv` in the asymptotic conditions is the one-dimensional derivative of the profiles. `HasCompactSupport` plus `tsupport δq ⊆ Set.Ioi 0` encodes that profile variations vanish in a neighbourhood of the origin.
-- source:
--   G. 't Hooft, Magnetic monopoles in unified gauge theories, Nucl. Phys. B79 (1974) 276-284, https://doi.org/10.1016/0550-3213(74)90486-6, Sect. 2 eqs. (2.8), (2.9), (2.12)-(2.15)

import Mathlib
import Definitions.hex_7c.hex_b8.Def_HooftMonopole_Defs

/-!
# 't Hooft (1974): the radial reduction of the hedgehog ansatz

This file packages the objects that the spherically symmetric monopole ansatz (2.8) of
G. 't Hooft, *Magnetic monopoles in unified gauge theories*, Nucl. Phys. B79 (1974) 276-284,
is phrased in: the reduced radial energy functional, the asymptotic (power-law) profiles of
eqs. (2.14)-(2.15), and the predicate "`(q, w)` is a radial monopole".
-/

namespace HooftMonopole

open MeasureTheory Filter Topology Real

noncomputable section

/-- The reduced radial energy of the hedgehog ansatz (2.8), i.e. the total static energy of
the configuration with profiles `q = Q` and `w = W`:
`E = 4π ∫₀^∞ r² · radialEnergyIntegrand e λ F w q r dr`
(see eq. (2.9); the factor `4π` is the solid angle). -/
def radialEnergy (e lam F : ℝ) (q w : ℝ → ℝ) : ℝ :=
  4 * π * ∫ r in Set.Ioi (0 : ℝ), r ^ 2 * radialEnergyIntegrand e lam F w q r

/-- The asymptotic profiles of eqs. (2.14)-(2.15): `Q(r) = F/r` and `W(r) = -1/(e r²)`, with
exponentially small corrections for both the profiles and their first derivatives. This is the
far-field behaviour of the regular monopole, whose deviations from the power laws decay
exponentially with the vector-meson mass `eF`. -/
def asymptoticProfiles (e F : ℝ) (q w : ℝ → ℝ) : Prop :=
  ∃ C κ : ℝ, 0 < C ∧ 0 < κ ∧ ∀ r : ℝ, 1 ≤ r →
    |q r - F / r| ≤ C * Real.exp (-(κ * r)) ∧
    |deriv q r + F / r ^ 2| ≤ C * Real.exp (-(κ * r)) ∧
    |w r + 1 / (e * r ^ 2)| ≤ C * Real.exp (-(κ * r)) ∧
    |deriv w r - 2 / (e * r ^ 3)| ≤ C * Real.exp (-(κ * r))

/-- `(q, w)` is a **radial monopole** of the static Georgi-Glashow model with parameters
`e, λ, F`: a pair of radial profiles whose hedgehog fields (2.8) are smooth and of finite
energy, which is a critical point of the reduced radial energy `radialEnergy` under every
smooth compactly supported variation of the profiles supported away from `r = 0`, and which
has the asymptotic power-law behaviour (2.14)-(2.15) with exponentially small corrections.

Stationarity is required only along profile variations (i.e. inside the ansatz), not along
arbitrary variations of the fields: passing from the reduced equations to the full field
equations is a separate statement. -/
def IsRadialMonopole (e lam F : ℝ) (q w : ℝ → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) (hedgehogHiggs q) ∧
  (∀ i : Fin 3, ContDiff ℝ (⊤ : ℕ∞) (hedgehogGauge w i)) ∧
  IntegrableOn (fun r : ℝ => r ^ 2 * radialEnergyIntegrand e lam F w q r) (Set.Ioi 0) ∧
  (∀ (δq δw : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) δq → HasCompactSupport δq →
      tsupport δq ⊆ Set.Ioi 0 →
      ContDiff ℝ (⊤ : ℕ∞) δw → HasCompactSupport δw →
      tsupport δw ⊆ Set.Ioi 0 →
      HasDerivAt (fun t : ℝ => radialEnergy e lam F (fun r => q r + t * δq r)
        (fun r => w r + t * δw r)) 0 0) ∧
  asymptoticProfiles e F q w

end

end HooftMonopole


