-- Prove2me | Definitions.hex_4c.hex_be.Def_StandardModelLagrangian_Covariant
-- name    : StandardModelLagrangian_Covariant
-- status  : Definition
-- author  : @LG
-- created : 2026-11-28T12:21:01.83605+00:00
-- url     : https://prove2.me/theorems/4cbe1ba7-a5ad-54d3-b399-472e37dc26c1
-- title:
--   Covariant derivatives and the quadratic Higgs form at the vacuum
-- statement:
--   The covariant derivatives of eqs. (2)–(4), acting componentwise on the field data: $D_\mu(\nu_L, e_L) = [\partial_\mu - (i g_1/2) B_\mu + (i g_2/2) W_\mu](\nu_L, e_L)$; $D_\mu(u_L, d_L) = [\partial_\mu + (i g_1/6) B_\mu + (i g_2/2) W_\mu + i g\, G_\mu](u_L, d_L)$; $D_\mu e_R = (\partial_\mu - i g_1 B_\mu) e_R$; $D_\mu\nu_R = \partial_\mu\nu_R$; $D_\mu u_R = [\partial_\mu + (2 i g_1/3) B_\mu + i g\, G_\mu] u_R$; $D_\mu d_R = [\partial_\mu - (i g_1/3) B_\mu + i g\, G_\mu] d_R$; and $D_\mu\varphi = [\partial_\mu + (i g_1/2) B_\mu + (i g_2/2) W_\mu]\varphi$, all with $W_\mu$ acting on the doublet index and $G_\mu$ on the color index. `derivVac` is the covariant derivative of the unitary-gauge vacuum $\langle\varphi\rangle_0 = (0, v/\sqrt{2})$ of eq. (5), and `massQuadraticHiggs` the quadratic boson form $\sum_{\mu\nu}\eta^{\mu\nu}\sum_A \overline{(D_\mu\langle\varphi\rangle_0)_A}(D_\nu\langle\varphi\rangle_0)_A$ read off the Higgs dynamical term at the vacuum, whose evaluation is eq. (14).
-- source:
--   J. Shifflett, *Standard Model Lagrangian (including neutrino mass terms)*, http://einstein-schrodinger.com/Standard_Model.pdf (archived: https://perma.cc/QDL7-VQZZ); extract from W. N. Cottingham, D. A. Greenwood, *An Introduction to the Standard Model of Particle Physics*, 2nd ed., Cambridge University Press, 2007, with PDG 2014/2015 constants. eqs. (2), (3), (4), (5) and (14) context;

import Mathlib
import Definitions.hex_71.hex_0d.Def_StandardModelLagrangian_Data
import Definitions.hex_50.hex_9f.Def_StandardModelLagrangian_Weyl

/-!
# Standard Model Lagrangian — covariant derivatives

The derivative operators of eqs. (2)–(4), the unitary-gauge vacuum of
eq. (5), and the covariant derivative of the vacuum whose evaluation is
eq. (13).
-/

noncomputable section
namespace StandardModelLagrangian

open scoped Matrix

/-- `D_μ (ν_L, e_L) = [∂_μ - (i g₁/2) B_μ + (i g₂/2) W_μ] (ν_L, e_L)` of
eq. (2): the `W_μ` term acts on the doublet index. -/
def derivLeptonL (d : SMFieldData) (p : SMParameters) (μ : Fin 4) (x : Spacetime) (gen : Fin 3) (A a : Fin 2) : ℂ :=
  partialDeriv μ (fun y => d.leptonL y gen A a) x
    - (Complex.I * p.g1 / 2 * d.B x μ) * d.leptonL x gen A a
    + (Complex.I * p.g2 / 2) * ∑ B : Fin 2, d.W x μ A B * d.leptonL x gen B a

/-- `D_μ (u_L, d_L) = [∂_μ + (i g₁/6) B_μ + (i g₂/2) W_μ + i g G_μ] (u_L, d_L)`
of eq. (2): the `W_μ` term acts on the doublet index, the `G_μ` term on the
color index. -/
def derivQuarkL (d : SMFieldData) (p : SMParameters) (μ : Fin 4) (x : Spacetime) (gen : Fin 3) (A a : Fin 2) (c : Fin 3) : ℂ :=
  partialDeriv μ (fun y => d.quarkL y gen A a c) x
    + (Complex.I * p.g1 / 6 * d.B x μ) * d.quarkL x gen A a c
    + (Complex.I * p.g2 / 2) * ∑ B : Fin 2, d.W x μ A B * d.quarkL x gen B a c
    + Complex.I * p.g3 * ∑ c' : Fin 3, d.G x μ c c' * d.quarkL x gen A a c'

/-- `D_μ e_R = (∂_μ - i g₁ B_μ) e_R` (eq. (3)). -/
def derivER (d : SMFieldData) (p : SMParameters) (μ : Fin 4) (x : Spacetime) (gen : Fin 3) (a : Fin 2) : ℂ :=
  partialDeriv μ (fun y => d.eR y gen a) x - Complex.I * p.g1 * d.B x μ * d.eR x gen a

/-- `D_μ ν_R = ∂_μ ν_R` (eq. (3)). -/
def derivNuR (d : SMFieldData) (_p : SMParameters) (μ : Fin 4) (x : Spacetime) (gen : Fin 3) (a : Fin 2) : ℂ :=
  partialDeriv μ (fun y => d.nuR y gen a) x

/-- `D_μ u_R = [∂_μ + (i 2 g₁/3) B_μ + i g G_μ] u_R` (eq. (3)). -/
def derivUR (d : SMFieldData) (p : SMParameters) (μ : Fin 4) (x : Spacetime) (gen : Fin 3) (a : Fin 2) (c : Fin 3) : ℂ :=
  partialDeriv μ (fun y => d.uR y gen a c) x
    + (Complex.I * 2 * p.g1 / 3 * d.B x μ) * d.uR x gen a c
    + Complex.I * p.g3 * ∑ c' : Fin 3, d.G x μ c c' * d.uR x gen a c'

/-- `D_μ d_R = [∂_μ - (i g₁/3) B_μ + i g G_μ] d_R` (eq. (3)). -/
def derivDR (d : SMFieldData) (p : SMParameters) (μ : Fin 4) (x : Spacetime) (gen : Fin 3) (a : Fin 2) (c : Fin 3) : ℂ :=
  partialDeriv μ (fun y => d.dR y gen a c) x
    - (Complex.I * p.g1 / 3 * d.B x μ) * d.dR x gen a c
    + Complex.I * p.g3 * ∑ c' : Fin 3, d.G x μ c c' * d.dR x gen a c'

/-- `D_μ φ = [∂_μ + (i g₁/2) B_μ + (i g₂/2) W_μ] φ` (eq. (4)). -/
def derivPhi (d : SMFieldData) (p : SMParameters) (μ : Fin 4) (x : Spacetime) (A : Fin 2) : ℂ :=
  partialDeriv μ (fun y => d.phi y A) x
    + (Complex.I * p.g1 / 2 * d.B x μ) * d.phi x A
    + (Complex.I * p.g2 / 2) * ∑ B : Fin 2, d.W x μ A B * d.phi x B

/-- The covariant derivative of the unitary-gauge vacuum `<φ>_0 = (0, v)/√2`
of eq. (5): the vacuum is spacetime-independent, so only the gauge terms
survive. -/
def derivVac (d : SMFieldData) (p : SMParameters) (μ : Fin 4) (x : Spacetime) (A : Fin 2) : ℂ :=
  (Complex.I * p.g1 / 2 * d.B x μ) * vev p A
    + (Complex.I * p.g2 / 2) * ∑ B : Fin 2, d.W x μ A B * vev p B

/-- The quadratic boson form read off the Higgs dynamical term
`overline{(D_μ φ)} D^μ φ` at the vacuum: `∑_{μν} g^{μν} ∑_A conj(D_μ⟨φ⟩₀)_A (D_ν⟨φ⟩₀)_A`.
Its evaluation is eq. (14). -/
def massQuadraticHiggs (d : SMFieldData) (p : SMParameters) (x : Spacetime) : ℂ :=
  ∑ μ : Fin 4, ∑ ν : Fin 4, eta μ ν * ∑ A : Fin 2, star (derivVac d p μ x A) * derivVac d p ν x A

end StandardModelLagrangian
end


