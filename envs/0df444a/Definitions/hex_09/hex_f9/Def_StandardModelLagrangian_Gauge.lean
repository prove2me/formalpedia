-- Prove2me | Definitions.hex_09.hex_f9.Def_StandardModelLagrangian_Gauge
-- name    : StandardModelLagrangian_Gauge
-- status  : Definition
-- author  : @LG
-- created : 2026-11-28T12:14:32.824735+00:00
-- url     : https://prove2.me/theorems/09f92d7c-3057-5dca-a2dd-9a0f9151cba4
-- title:
--   Gauge field strengths and photon/Z/W mixing
-- statement:
--   The gauge field strengths of eq. (6): $B_{\mu\nu} = \partial_\mu B_\nu - \partial_\nu B_\mu$; $W_{\mu\nu} = \partial_\mu W_\nu - \partial_\nu W_\mu + (i g_2/2)(W_\mu W_\nu - W_\nu W_\mu)$ (the source's second term $\partial_i W_\mu$ is a typo for $\partial_\nu W_\mu$); $G_{\mu\nu} = \partial_\mu G_\nu - \partial_\nu G_\mu + i g\,(G_\mu G_\nu - G_\nu G_\mu)$. The mixtures of eqs. (7)–(8): $A_\mu = W_{11}\sin\theta_w + B_\mu\cos\theta_w$, $Z_\mu = W_{11}\cos\theta_w - B_\mu\sin\theta_w$, $W^+_\mu = W^-{}^*_\mu = W_{12}/\sqrt{2}$, using the Hermiticity of $W_\mu$ to read the real combinations off the matrix entries. Also the coupling $e = g_2\sin\theta_w$ of eq. (10), the charged-boson covariant derivative $D_\mu W^+_\nu = (\partial_\mu + i e A_\mu) W^+_\nu$ of eq. (12), the kinetic contractions $B_{\mu\nu}B^{\mu\nu}$, $\operatorname{tr}(W_{\mu\nu}W^{\mu\nu})$, $\operatorname{tr}(G_{\mu\nu}G^{\mu\nu})$, $A_{\mu\nu}A^{\mu\nu}$, $Z_{\mu\nu}Z^{\mu\nu}$, $\mathcal{W}^-_{\mu\nu}\mathcal{W}^{+\mu\nu}$, the combination $-\frac14 B_{\mu\nu}B^{\mu\nu} - \frac18\operatorname{tr}(W_{\mu\nu}W^{\mu\nu})$, and the explicit cubic and quartic remainder `higherOrderGauge` of eq. (11).
-- source:
--   J. Shifflett, *Standard Model Lagrangian (including neutrino mass terms)*, http://einstein-schrodinger.com/Standard_Model.pdf (archived: https://perma.cc/QDL7-VQZZ); extract from W. N. Cottingham, D. A. Greenwood, *An Introduction to the Standard Model of Particle Physics*, 2nd ed., Cambridge University Press, 2007, with PDG 2014/2015 constants. eqs. (6), (7), (8), (10), (11) and (12);

import Mathlib
import Definitions.hex_50.hex_9f.Def_StandardModelLagrangian_Weyl
import Definitions.hex_71.hex_0d.Def_StandardModelLagrangian_Data

/-!
# Standard Model Lagrangian — field strengths and boson mixing

The field strength tensors of eq. (6) and the photon, `Z` and charged `W`
boson mixtures of eqs. (7)–(8), in the matrix-entry convention where the
source's one-based entries `W_11, W_12, W_22` are `(W x μ 0 0)`, `(W x μ 0 1)`,
`(W x μ 1 1)`.
-/

noncomputable section
namespace StandardModelLagrangian

open scoped Matrix

/-- `B_μν = ∂_μ B_ν - ∂_ν B_μ` (eq. (6)). -/
def fieldStrengthB (d : SMFieldData) (_p : SMParameters) (μ ν : Fin 4) (x : Spacetime) : ℝ :=
  partialDerivR μ (fun y => d.B y ν) x - partialDerivR ν (fun y => d.B y μ) x

/-- `W_μν = ∂_μ W_ν - ∂_ν W_μ + (i g₂/2)(W_μ W_ν - W_ν W_μ)` (eq. (6); the
source's second term `∂_i W_μ` is a typo for `∂_ν W_μ`). -/
def fieldStrengthW (d : SMFieldData) (p : SMParameters) (μ ν : Fin 4) (x : Spacetime) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  partialDerivMat μ (fun y => d.W y ν) x - partialDerivMat ν (fun y => d.W y μ) x
    + (Complex.I * p.g2 / 2) • (d.W x μ * d.W x ν - d.W x ν * d.W x μ)

/-- `G_μν = ∂_μ G_ν - ∂_ν G_μ + i g (G_μ G_ν - G_ν G_μ)` (eq. (6)). -/
def fieldStrengthG (d : SMFieldData) (p : SMParameters) (μ ν : Fin 4) (x : Spacetime) :
    Matrix (Fin 3) (Fin 3) ℂ :=
  partialDerivMat μ (fun y => d.G y ν) x - partialDerivMat ν (fun y => d.G y μ) x
    + (Complex.I * p.g3) • (d.G x μ * d.G x ν - d.G x ν * d.G x μ)

/-- `e = √(4παħc) = √(4π/137)` in natural units; from eq. (10),
`e = g₂ sin θ_w = g₁ cos θ_w`. -/
def emCoupling (p : SMParameters) : ℝ := p.g2 * Real.sin p.thetaW

/-- `A_μ = W_11μ sin θ_w + B_μ cos θ_w` (eq. (7)); `W_11μ` is real by
Hermiticity, so `A_μ` is the real mixture. -/
def Amu (d : SMFieldData) (p : SMParameters) (μ : Fin 4) (x : Spacetime) : ℝ :=
  (d.W x μ 0 0).re * Real.sin p.thetaW + d.B x μ * Real.cos p.thetaW

/-- `Z_μ = W_11μ cos θ_w - B_μ sin θ_w` (eq. (7)). -/
def Zmu (d : SMFieldData) (p : SMParameters) (μ : Fin 4) (x : Spacetime) : ℝ :=
  (d.W x μ 0 0).re * Real.cos p.thetaW - d.B x μ * Real.sin p.thetaW

/-- `W⁺_μ = W⁻*_μ = W_12μ/√2` (eq. (7)); the source's one-based entry
`W_12μ` is `(W x μ 0 1)`. -/
def Wplus (d : SMFieldData) (_p : SMParameters) (μ : Fin 4) (x : Spacetime) : ℂ :=
  d.W x μ 0 1 / √2

/-- `W⁻_μ = W⁺*_μ` (eq. (7)). -/
def Wminus (d : SMFieldData) (p : SMParameters) (μ : Fin 4) (x : Spacetime) : ℂ :=
  star (Wplus d p μ x)

/-- The free (abelian) part `∂_μ W_ν - ∂_ν W_μ` of `W_μν`. -/
def freeFieldStrengthW (d : SMFieldData) (_p : SMParameters) (μ ν : Fin 4) (x : Spacetime) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  partialDerivMat μ (fun y => d.W y ν) x - partialDerivMat ν (fun y => d.W y μ) x

/-- `A_μν = ∂_μ A_ν - ∂_ν A_μ` (eq. (12)). -/
def fieldStrengthA (d : SMFieldData) (p : SMParameters) (μ ν : Fin 4) (x : Spacetime) : ℝ :=
  partialDerivR μ (fun y => Amu d p ν y) x - partialDerivR ν (fun y => Amu d p μ y) x

/-- `Z_μν = ∂_μ Z_ν - ∂_ν Z_μ` (eq. (12)). -/
def fieldStrengthZ (d : SMFieldData) (p : SMParameters) (μ ν : Fin 4) (x : Spacetime) : ℝ :=
  partialDerivR μ (fun y => Zmu d p ν y) x - partialDerivR ν (fun y => Zmu d p μ y) x

/-- `D_μ W⁺_ν = (∂_μ + i e A_μ) W⁺_ν` (eq. (12)). -/
def derivWplus (d : SMFieldData) (p : SMParameters) (μ ν : Fin 4) (x : Spacetime) : ℂ :=
  partialDeriv μ (fun y => Wplus d p ν y) x
    + Complex.I * emCoupling p * (Amu d p μ x : ℂ) * Wplus d p ν x

/-- `𝒲⁺_μν = D_μ W⁺_ν - D_ν W⁺_μ` (eq. (12)). -/
def fieldStrengthWplus (d : SMFieldData) (p : SMParameters) (μ ν : Fin 4) (x : Spacetime) : ℂ :=
  derivWplus d p μ ν x - derivWplus d p ν μ x

/-- `𝒲⁻_μν = D_μ W⁻_ν - D_ν W⁻_μ` (eq. (12)). -/
def fieldStrengthWminus (d : SMFieldData) (p : SMParameters) (μ ν : Fin 4) (x : Spacetime) : ℂ :=
  star (fieldStrengthWplus d p μ ν x)

/-- The contraction `B_μν B^μν`. -/
def bTerm (d : SMFieldData) (p : SMParameters) (x : Spacetime) : ℂ :=
  ∑ μ : Fin 4, ∑ ν : Fin 4,
    (fieldStrengthB d p μ ν x : ℂ) * raiseIdx2 (fun a b => (fieldStrengthB d p a b x : ℂ)) μ ν

/-- The contraction `tr(W_μν W^μν)`. -/
def wTerm (d : SMFieldData) (p : SMParameters) (x : Spacetime) : ℂ :=
  ∑ μ : Fin 4, ∑ ν : Fin 4,
    (fieldStrengthW d p μ ν x * raiseMat2 (fun a b => fieldStrengthW d p a b x) μ ν).trace

/-- The contraction `tr(G_μν G^μν)`. -/
def gTerm (d : SMFieldData) (p : SMParameters) (x : Spacetime) : ℂ :=
  ∑ μ : Fin 4, ∑ ν : Fin 4,
    (fieldStrengthG d p μ ν x * raiseMat2 (fun a b => fieldStrengthG d p a b x) μ ν).trace

/-- The contraction `A_μν A^μν`. -/
def aTerm (d : SMFieldData) (p : SMParameters) (x : Spacetime) : ℂ :=
  ∑ μ : Fin 4, ∑ ν : Fin 4,
    (fieldStrengthA d p μ ν x : ℂ) * raiseIdx2 (fun a b => (fieldStrengthA d p a b x : ℂ)) μ ν

/-- The contraction `Z_μν Z^μν`. -/
def zTerm (d : SMFieldData) (p : SMParameters) (x : Spacetime) : ℂ :=
  ∑ μ : Fin 4, ∑ ν : Fin 4,
    (fieldStrengthZ d p μ ν x : ℂ) * raiseIdx2 (fun a b => (fieldStrengthZ d p a b x : ℂ)) μ ν

/-- The contraction `𝒲⁻_μν 𝒲^{+μν}`. -/
def wpmTerm (d : SMFieldData) (p : SMParameters) (x : Spacetime) : ℂ :=
  ∑ μ : Fin 4, ∑ ν : Fin 4,
    fieldStrengthWminus d p μ ν x * raiseIdx2 (fun a b => fieldStrengthWplus d p a b x) μ ν

/-- The `U(1)` and `SU(2)` gauge kinetic terms of eq. (1):
`-¼ B_μν B^μν - ⅛ tr(W_μν W^μν)`. -/
def gaugeKineticBW (d : SMFieldData) (p : SMParameters) (x : Spacetime) : ℂ :=
  -1/4 * bTerm d p x - 1/8 * wTerm d p x

/-- The commutator piece `(W_μ W_ν - W_ν W_μ)` of `W_μν`. -/
def commW (d : SMFieldData) (_p : SMParameters) (μ ν : Fin 4) (x : Spacetime) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  d.W x μ * d.W x ν - d.W x ν * d.W x μ

/-- The higher-order (cubic and quartic in the gauge potentials) remainder of
eq. (11): the non-quadratic terms of `-⅛ tr(W_μν W^μν)` once the quadratic
part is rewritten in terms of `A_μν, Z_μν, 𝒲^±_μν`. -/
def higherOrderGauge (d : SMFieldData) (p : SMParameters) (x : Spacetime) : ℂ :=
  -(1/8) * ∑ μ : Fin 4, ∑ ν : Fin 4,
    ((Complex.I * p.g2 / 2) * ((commW d p μ ν x
          * raiseMat2 (fun a b => freeFieldStrengthW d p a b x) μ ν).trace
        + (freeFieldStrengthW d p μ ν x * raiseMat2 (fun a b => commW d p a b x) μ ν).trace)
      + (Complex.I * p.g2 / 2) ^ 2
        * (commW d p μ ν x * raiseMat2 (fun a b => commW d p a b x) μ ν).trace)

end StandardModelLagrangian
end


