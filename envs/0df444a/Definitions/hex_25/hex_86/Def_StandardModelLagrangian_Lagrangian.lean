-- Prove2me | Definitions.hex_25.hex_86.Def_StandardModelLagrangian_Lagrangian
-- name    : StandardModelLagrangian_Lagrangian
-- status  : Definition
-- author  : @LG
-- created : 2026-11-28T12:27:14.191719+00:00
-- url     : https://prove2.me/theorems/2586a07e-d22a-4007-9064-ab9229b935c5
-- title:
--   The Standard Model Lagrangian of eq. (1)
-- statement:
--   The full Standard Model Lagrangian with neutrino mass terms, eq. (1), transcribed term by term with the source's conventions ($\overline{\psi} = \psi^\dagger$, implicit sums over generation, doublet, spinor and color indices made explicit, $g^{\mu\nu} = \mathrm{diag}(1,-1,-1,-1)$): the gauge kinetic term $-\frac14 B_{\mu\nu}B^{\mu\nu} - \frac18\operatorname{tr}(W_{\mu\nu}W^{\mu\nu}) - \frac12\operatorname{tr}(G_{\mu\nu}G^{\mu\nu})$; the lepton and quark dynamical terms $(\overline{\nu}_L, \overline{e}_L)\tilde\sigma^\mu i D_\mu(\nu_L, e_L) + \overline{e}_R\sigma^\mu i D_\mu e_R + \overline{\nu}_R\sigma^\mu i D_\mu\nu_R$ and their quark analogues, each without its Hermitian conjugate (added separately); the charged-lepton, neutrino, up- and down-quark Yukawa mass terms of the form $-(\sqrt{2}/v)[\cdots M \psi_R + \overline{\psi}_R \overline{M}\cdots]$, the neutrino and up-type terms with the source's flipped doublet ordering $(-\overline{e}_L, \overline{\nu}_L)\varphi^* M^\nu \nu_R$ and $(-\overline{d}_L, \overline{u}_L)\varphi^* M^u u_R$; and the Higgs term $\overline{(D_\mu\varphi)}D^\mu\varphi - m_h^2[\overline{\varphi}\varphi - v^2/2]^2/(2v^2)$. `lagrangian` is the sum of all seven term groups.
-- source:
--   J. Shifflett, *Standard Model Lagrangian (including neutrino mass terms)*, http://einstein-schrodinger.com/Standard_Model.pdf (archived: https://perma.cc/QDL7-VQZZ); extract from W. N. Cottingham, D. A. Greenwood, *An Introduction to the Standard Model of Particle Physics*, 2nd ed., Cambridge University Press, 2007, with PDG 2014/2015 constants. eq. (1);

import Mathlib
import Definitions.hex_4c.hex_be.Def_StandardModelLagrangian_Covariant
import Definitions.hex_09.hex_f9.Def_StandardModelLagrangian_Gauge
import Definitions.hex_71.hex_0d.Def_StandardModelLagrangian_Data
import Definitions.hex_50.hex_9f.Def_StandardModelLagrangian_Weyl

/-!
# Standard Model Lagrangian — the Lagrangian of eq. (1)

The full Standard Model Lagrangian with neutrino mass terms, transcribed
term by term from eq. (1) of the source with the source's conventions:
`overline{ψ} = ψ†`, implicit sums over generation, doublet, spinor and color
indices, and `g^{μν} = diag(1, -1, -1, -1)` raising spacetime indices.
-/

noncomputable section
namespace StandardModelLagrangian

open scoped Matrix

/-- The spinor bilinear `χ̄ M ψ = ∑_{a b} conj(χ_a) M_{ab} ψ_b`. -/
def spinorBilinear (M : Matrix (Fin 2) (Fin 2) ℂ) (chi psi : Fin 2 → ℂ) : ℂ :=
  ∑ a, ∑ b, star (chi a) * M a b * psi b

/-- The `U(1), SU(2)` and `SU(3)` gauge terms, the first line of eq. (1):
`-¼ B_μν B^μν - ⅛ tr(W_μν W^μν) - ½ tr(G_μν G^μν)`. -/
def gaugeKinetic (d : SMFieldData) (p : SMParameters) (x : Spacetime) : ℂ :=
  -1/4 * (∑ μ : Fin 4, ∑ ν : Fin 4, (fieldStrengthB d p μ ν x : ℂ) * raiseIdx2 (fun μ' ν' => ((fieldStrengthB d p μ' ν' x : ℂ))) μ ν)
    - 1/8 * (∑ μ : Fin 4, ∑ ν : Fin 4, (fieldStrengthW d p μ ν x * raiseMat2 (fun μ' ν' => fieldStrengthW d p μ' ν' x) μ ν).trace)
    - 1/2 * (∑ μ : Fin 4, ∑ ν : Fin 4, (fieldStrengthG d p μ ν x * raiseMat2 (fun μ' ν' => fieldStrengthG d p μ' ν' x) μ ν).trace)

/-- The lepton dynamical term of eq. (1), without its Hermitian conjugate:
`(ν̄_L, ē_L) σ̃^μ i D_μ (ν_L, e_L) + ē_R σ^μ i D_μ e_R + ν̄_R σ^μ i D_μ ν_R`,
summed over generation and color-free spinor indices. -/
def leptonDynamical (d : SMFieldData) (p : SMParameters) (x : Spacetime) : ℂ :=
  ∑ gen : Fin 3,
    (∑ μ : Fin 4, Complex.I * (spinorBilinear (sigmaTildeMu μ) (d.leptonL x gen 0)
          (derivLeptonL d p μ x gen 0)
        + spinorBilinear (sigmaTildeMu μ) (d.leptonL x gen 1) (derivLeptonL d p μ x gen 1))
      + ∑ μ : Fin 4, (Complex.I * spinorBilinear (sigmaMu μ) (d.eR x gen) (derivER d p μ x gen)
        + Complex.I * spinorBilinear (sigmaMu μ) (d.nuR x gen) (derivNuR d p μ x gen)))

/-- The electron, muon and tauon mass term of eq. (1):
`-(√2/v)[(ν̄_L, ē_L) φ M^e e_R + ē_R M̄^e φ̄ (ν_L, e_L)ᵀ]`. -/
def leptonMassTerm (d : SMFieldData) (p : SMParameters) (x : Spacetime) : ℂ :=
  -(√2 / p.v) * (∑ gen : Fin 3, ∑ gen' : Fin 3, ∑ A : Fin 2, ∑ a : Fin 2,
      star (d.leptonL x gen A a) * d.phi x A * p.Me gen gen' * d.eR x gen' a
    + ∑ gen : Fin 3, ∑ gen' : Fin 3, ∑ A : Fin 2, ∑ a : Fin 2,
      star (d.eR x gen a) * (p.Me)ᴴ gen gen' * star (d.phi x A) * d.leptonL x gen' A a)

/-- The neutrino mass term of eq. (1):
`-(√2/v)[(-ē_L, ν̄_L) φ* M^ν ν_R + ν̄_R M̄^ν φᵀ (-e_L, ν_L)ᵀ]`, with the
flipped doublet ordering of the source. -/
def neutrinoMassTerm (d : SMFieldData) (p : SMParameters) (x : Spacetime) : ℂ :=
  -(√2 / p.v) * (∑ gen : Fin 3, ∑ gen' : Fin 3, ∑ a : Fin 2,
      (-star (d.leptonL x gen 1 a) * star (d.phi x 0) + star (d.leptonL x gen 0 a) * star (d.phi x 1))
        * p.Mnu gen gen' * d.nuR x gen' a
    + ∑ gen : Fin 3, ∑ gen' : Fin 3, ∑ a : Fin 2,
      star (d.nuR x gen a) * (p.Mnu)ᴴ gen gen'
        * (d.phi x 0 * (-d.leptonL x gen' 1 a) + d.phi x 1 * d.leptonL x gen' 0 a))

/-- The quark dynamical term of eq. (1), without its Hermitian conjugate:
`(ū_L, d̄_L) σ̃^μ i D_μ (u_L, d_L) + ū_R σ^μ i D_μ u_R + d̄_R σ^μ i D_μ d_R`,
summed over generation and color indices. -/
def quarkDynamical (d : SMFieldData) (p : SMParameters) (x : Spacetime) : ℂ :=
  ∑ gen : Fin 3, ∑ c : Fin 3,
    (∑ μ : Fin 4, Complex.I * (spinorBilinear (sigmaTildeMu μ) (fun a => d.quarkL x gen 0 a c)
          (fun a => derivQuarkL d p μ x gen 0 a c)
        + spinorBilinear (sigmaTildeMu μ) (fun a => d.quarkL x gen 1 a c) (fun a => derivQuarkL d p μ x gen 1 a c))
      + ∑ μ : Fin 4, (Complex.I * spinorBilinear (sigmaMu μ) (fun a => d.uR x gen a c) (fun a => derivUR d p μ x gen a c)
        + Complex.I * spinorBilinear (sigmaMu μ) (fun a => d.dR x gen a c) (fun a => derivDR d p μ x gen a c)))

/-- The down, strange and bottom mass term of eq. (1):
`-(√2/v)[(ū_L, d̄_L) φ M^d d_R + d̄_R M̄^d φ̄ (u_L, d_L)ᵀ]`, summed over
generation and color indices. -/
def quarkDownMassTerm (d : SMFieldData) (p : SMParameters) (x : Spacetime) : ℂ :=
  -(√2 / p.v) * (∑ gen : Fin 3, ∑ gen' : Fin 3, ∑ c : Fin 3, ∑ A : Fin 2, ∑ a : Fin 2,
      star (d.quarkL x gen A a c) * d.phi x A * p.Md gen gen' * d.dR x gen' a c
    + ∑ gen : Fin 3, ∑ gen' : Fin 3, ∑ c : Fin 3, ∑ A : Fin 2, ∑ a : Fin 2,
      star (d.dR x gen a c) * (p.Md)ᴴ gen gen' * star (d.phi x A) * d.quarkL x gen' A a c)

/-- The up, charmed and top mass term of eq. (1):
`-(√2/v)[(-d̄_L, ū_L) φ* M^u u_R + ū_R M̄^u φᵀ (-d_L, u_L)ᵀ]`, with the
flipped doublet ordering of the source. -/
def quarkUpMassTerm (d : SMFieldData) (p : SMParameters) (x : Spacetime) : ℂ :=
  -(√2 / p.v) * (∑ gen : Fin 3, ∑ gen' : Fin 3, ∑ c : Fin 3, ∑ a : Fin 2,
      (-star (d.quarkL x gen 1 a c) * star (d.phi x 0) + star (d.quarkL x gen 0 a c) * star (d.phi x 1))
        * p.Mu gen gen' * d.uR x gen' a c
    + ∑ gen : Fin 3, ∑ gen' : Fin 3, ∑ c : Fin 3, ∑ a : Fin 2,
      star (d.uR x gen a c) * (p.Mu)ᴴ gen gen'
        * (d.phi x 0 * (-d.quarkL x gen' 1 a c) + d.phi x 1 * d.quarkL x gen' 0 a c))

/-- The Higgs dynamical and mass term of eq. (1):
`overline{(D_μ φ)} D^μ φ - m_h²[φ̄φ - v²/2]²/2v²`. -/
def higgsTerm (d : SMFieldData) (p : SMParameters) (x : Spacetime) : ℂ :=
  ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ A : Fin 2,
      star (derivPhi d p μ x A) * eta μ ν * derivPhi d p ν x A
    - p.mh ^ 2 * ((∑ A : Fin 2, star (d.phi x A) * d.phi x A) - p.v ^ 2 / 2) ^ 2
        / (2 * p.v ^ 2)

/-- The full Standard Model Lagrangian with neutrino mass terms, eq. (1):
the sum of all seven term groups above. -/
def lagrangian (d : SMFieldData) (p : SMParameters) (x : Spacetime) : ℂ :=
  gaugeKinetic d p x
    + leptonDynamical d p x + star (leptonDynamical d p x)
    + leptonMassTerm d p x
    + neutrinoMassTerm d p x
    + quarkDynamical d p x + star (quarkDynamical d p x)
    + quarkDownMassTerm d p x
    + quarkUpMassTerm d p x
    + higgsTerm d p x

end StandardModelLagrangian
end


