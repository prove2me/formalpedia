-- Prove2me | Definitions.hex_54.hex_95.Def_StandardModelLagrangian_GaugeTrafo
-- name    : StandardModelLagrangian_GaugeTrafo
-- status  : Definition
-- author  : @LG
-- created : 2026-11-28T12:32:47.852051+00:00
-- url     : https://prove2.me/theorems/5495f682-2e72-5689-88b5-413d88c08821
-- title:
--   Gauge transformations of eqs. (28)–(30)
-- statement:
--   The gauge transformations acting on the raw field data. `trafoEW` is the $U(1)\otimes SU(2)$ transformation of eqs. (28)–(29) with spacetime-dependent gauge function $u$ (valued in unitary $2\times 2$ matrices of determinant $1$) and real phase $\theta$: $B_\mu \mapsto B_\mu + \frac{2}{g_1}\partial_\mu\theta$; $W_\mu \mapsto u W_\mu u^\dagger - \frac{2i}{g_2} u\,\partial_\mu(u^\dagger)$; $\varphi \mapsto e^{-i\theta} u\varphi$; the lepton doublet $\mapsto e^{i\theta} u(\nu_L, e_L)$; $e_R \mapsto e^{2i\theta} e_R$; $\nu_R$ invariant; the quark doublet $\mapsto e^{-i\theta/3} u(u_L, d_L)$; $u_R \mapsto e^{-4i\theta/3} u_R$; $d_R \mapsto e^{2i\theta/3} d_R$. `trafoS` is the $SU(3)$ transformation of eq. (30) with gauge function $V$ (valued in unitary $3\times 3$ matrices of determinant $1$): $G_\mu \mapsto V G_\mu V^\dagger - \frac{i}{g} V\,\partial_\mu(V^\dagger)$, quarks mixed by $V$ on the color index, all other fields invariant. The unitarity and determinant conditions on $u$ and $V$ are hypotheses on the invariance theorem, not part of the data.
-- source:
--   J. Shifflett, *Standard Model Lagrangian (including neutrino mass terms)*, http://einstein-schrodinger.com/Standard_Model.pdf (archived: https://perma.cc/QDL7-VQZZ); extract from W. N. Cottingham, D. A. Greenwood, *An Introduction to the Standard Model of Particle Physics*, 2nd ed., Cambridge University Press, 2007, with PDG 2014/2015 constants. eqs. (28), (29) and (30);

import Mathlib
import Definitions.hex_71.hex_0d.Def_StandardModelLagrangian_Data

/-!
# Standard Model Lagrangian — gauge transformations

The `U(1) ⊗ SU(2)` transformation of eqs. (28)–(29) and the `SU(3)`
transformation of eq. (30), acting on the raw field data. The gauge
parameters `U, θ, V` are spacetime-dependent; `U⁻¹ = U†` with `det U = 1`
and `V⁻¹ = V†` with `det V = 1` are imposed as hypotheses where needed.
-/

noncomputable section
namespace StandardModelLagrangian

open scoped Matrix

/-- The `U(1) ⊗ SU(2)` gauge transformation of eqs. (28)–(29), with gauge
function `u` (valued in unitary `2×2` matrices of determinant `1`) and real
phase `θ`, both spacetime-dependent. -/
def trafoEW (u : Spacetime → Matrix (Fin 2) (Fin 2) ℂ) (theta : Spacetime → ℝ)
    (g1 g2 : ℝ) (d : SMFieldData) : SMFieldData where
  B := fun x μ => d.B x μ + 2 / g1 * partialDerivR μ theta x
  W := fun x μ => u x * d.W x μ * (u x)ᴴ
      - (2 * Complex.I / g2) • (u x * partialDerivMat μ (fun y => (u y)ᴴ) x)
  G := d.G
  phi := fun x A => Complex.exp (-Complex.I * theta x) * ∑ B : Fin 2, u x A B * d.phi x B
  leptonL := fun x gen A a =>
    Complex.exp (Complex.I * theta x) * ∑ B : Fin 2, u x A B * d.leptonL x gen B a
  eR := fun x gen a => Complex.exp (2 * Complex.I * theta x) * d.eR x gen a
  nuR := d.nuR
  quarkL := fun x gen A a c =>
    Complex.exp (-Complex.I * theta x / 3) * ∑ B : Fin 2, u x A B * d.quarkL x gen B a c
  uR := fun x gen a c => Complex.exp (-4 * Complex.I * theta x / 3) * d.uR x gen a c
  dR := fun x gen a c => Complex.exp (2 * Complex.I * theta x / 3) * d.dR x gen a c

/-- The `SU(3)` gauge transformation of eq. (30), with gauge function `V`
(valued in unitary `3×3` matrices of determinant `1`). -/
def trafoS (V : Spacetime → Matrix (Fin 3) (Fin 3) ℂ) (g3 : ℝ)
    (d : SMFieldData) : SMFieldData where
  B := d.B
  W := d.W
  G := fun x μ => V x * d.G x μ * (V x)ᴴ
      - (Complex.I / g3) • (V x * partialDerivMat μ (fun y => (V y)ᴴ) x)
  phi := d.phi
  leptonL := d.leptonL
  eR := d.eR
  nuR := d.nuR
  quarkL := fun x gen A a c => ∑ c' : Fin 3, V x c c' * d.quarkL x gen A a c'
  uR := fun x gen a c => ∑ c' : Fin 3, V x c c' * d.uR x gen a c'
  dR := fun x gen a c => ∑ c' : Fin 3, V x c c' * d.dR x gen a c'

end StandardModelLagrangian
end


