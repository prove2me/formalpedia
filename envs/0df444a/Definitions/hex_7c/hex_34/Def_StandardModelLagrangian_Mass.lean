-- Prove2me | Definitions.hex_7c.hex_34.Def_StandardModelLagrangian_Mass
-- name    : StandardModelLagrangian_Mass
-- status  : Definition
-- author  : @LG
-- created : 2026-11-28T12:43:41.841707+00:00
-- url     : https://prove2.me/theorems/7c34a28c-da5e-54b5-a669-b412e6d652a1
-- title:
--   Fermion mass matrices, rotations and the standard mixing parameterization
-- statement:
--   The fermion mass and mixing structure of eqs. (19)–(25). `FermionRotations` bundles the eight $3\times 3$ unitary matrices $U^e_L, U^e_R, U^\nu_L, U^\nu_R, U^u_L, U^u_R, U^d_L, U^d_R$ rotating the fermion fields into the mass eigenbasis. The mass matrices of eq. (19) are $M^e = U^{e\dagger}_L\,\mathrm{diag}(m_e, m_\mu, m_\tau)\,U^e_R$, $M^\nu = U^{\nu\dagger}_L\,\mathrm{diag}(m_{\nu e}, m_{\nu\mu}, m_{\nu\tau})\,U^\nu_R$ (the source's trailing $U^u_R$ in the $M^\nu$ slot is a typo for $U^\nu_R$), and analogously $M^u, M^d$. The rotated ("primed") fields of eq. (23) are $e'_L = U^e_L e_L$, $\nu'_L = U^\nu_L\nu_L$, $u'_L = U^u_L u_L$, $d'_L = U^d_L d_L$, and the inverse rotations of eq. (24) recover the original fields. The mixing matrices are $V^q = U^u_L U^{d\dagger}_L$ (CKM, `ckmMatrix`) and $V^l = U^\nu_L U^{e\dagger}_L$ (PMNS, `pmnsMatrix`). `cFactor s = \sqrt{1 - s^2}` and `paramV δ s₁₂ s₁₃ s₂₃` is the standard parameterization of eq. (25) of a mixing matrix from the phase $\delta$ and the sines $s_{12}, s_{13}, s_{23}$.
-- source:
--   J. Shifflett, *Standard Model Lagrangian (including neutrino mass terms)*, http://einstein-schrodinger.com/Standard_Model.pdf (archived: https://perma.cc/QDL7-VQZZ); extract from W. N. Cottingham, D. A. Greenwood, *An Introduction to the Standard Model of Particle Physics*, 2nd ed., Cambridge University Press, 2007, with PDG 2014/2015 constants. eqs. (19), (23), (24) and (25);

import Mathlib

/-!
# Standard Model Lagrangian — fermion mass matrices and mixing

The mass matrices of eq. (19), the rotated ("primed") fermions of
eqs. (23)–(24), the Cabibbo–Kobayashi–Maskawa and
Pontecorvo–Maki–Nakagawa–Sakata matrices `V^q = U_L^u U_L^{d†}`,
`V^l = U_L^ν U_L^{e†}`, and the standard parameterization of eq. (25).
-/

noncomputable section
namespace StandardModelLagrangian

open scoped Matrix

/-- The eight `3×3` unitary matrices rotating the fermion fields into the
mass eigenbasis (the `U`s of eq. (19)). -/
structure FermionRotations where
  /-- `U_L^e`. -/
  ULe : Matrix (Fin 3) (Fin 3) ℂ
  /-- `U_R^e`. -/
  URe : Matrix (Fin 3) (Fin 3) ℂ
  /-- `U_L^ν`. -/
  ULnu : Matrix (Fin 3) (Fin 3) ℂ
  /-- `U_R^ν`. -/
  URnu : Matrix (Fin 3) (Fin 3) ℂ
  /-- `U_L^u`. -/
  ULu : Matrix (Fin 3) (Fin 3) ℂ
  /-- `U_R^u`. -/
  URu : Matrix (Fin 3) (Fin 3) ℂ
  /-- `U_L^d`. -/
  ULd : Matrix (Fin 3) (Fin 3) ℂ
  /-- `U_R^d`. -/
  URd : Matrix (Fin 3) (Fin 3) ℂ

/-- The charged-lepton mass matrix of eq. (19):
`M^e = U_L^{e†} diag(m_e, m_μ, m_τ) U_R^e`. -/
def massMatrixE (r : FermionRotations) (me mmu mta : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  (r.ULe)ᴴ * Matrix.diagonal ![(me : ℂ), (mmu : ℂ), (mta : ℂ)] * r.URe

/-- The neutrino mass matrix of eq. (19):
`M^ν = U_L^{ν†} diag(m_νe, m_νμ, m_ντ) U_R^ν` (the source's trailing
`U_R^u` in the `M^ν` slot of eq. (19) is a typo for `U_R^ν`). -/
def massMatrixNu (r : FermionRotations) (m1 m2 m3 : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  (r.ULnu)ᴴ * Matrix.diagonal ![(m1 : ℂ), (m2 : ℂ), (m3 : ℂ)] * r.URnu

/-- The up-type quark mass matrix of eq. (19):
`M^u = U_L^{u†} diag(m_u, m_c, m_t) U_R^u`. -/
def massMatrixU (r : FermionRotations) (mu mc mt : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  (r.ULu)ᴴ * Matrix.diagonal ![(mu : ℂ), (mc : ℂ), (mt : ℂ)] * r.URu

/-- The down-type quark mass matrix of eq. (19):
`M^d = U_L^{d†} diag(m_d, m_s, m_b) U_R^d`. -/
def massMatrixD (r : FermionRotations) (md ms mb : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  (r.ULd)ᴴ * Matrix.diagonal ![(md : ℂ), (ms : ℂ), (mb : ℂ)] * r.URd

/-- The primed left-handed charged-lepton field `e'_L = U_L^e e_L` of
eq. (23). -/
def rotatedEL (r : FermionRotations) (eL : Fin 3 → Fin 2 → ℂ)
    (gen : Fin 3) (a : Fin 2) : ℂ := ∑ gen' : Fin 3, r.ULe gen gen' * eL gen' a

/-- The primed left-handed neutrino field `ν'_L = U_L^ν ν_L` of eq. (23). -/
def rotatedNuL (r : FermionRotations) (nuL : Fin 3 → Fin 2 → ℂ)
    (gen : Fin 3) (a : Fin 2) : ℂ := ∑ gen' : Fin 3, r.ULnu gen gen' * nuL gen' a

/-- The primed left-handed up field `u'_L = U_L^u u_L` of eq. (23). -/
def rotatedUL (r : FermionRotations) (uL : Fin 3 → Fin 2 → Fin 3 → ℂ)
    (gen : Fin 3) (a : Fin 2) (c : Fin 3) : ℂ := ∑ gen' : Fin 3, r.ULu gen gen' * uL gen' a c

/-- The primed left-handed down field `d'_L = U_L^d d_L` of eq. (23). -/
def rotatedDL (r : FermionRotations) (dL : Fin 3 → Fin 2 → Fin 3 → ℂ)
    (gen : Fin 3) (a : Fin 2) (c : Fin 3) : ℂ := ∑ gen' : Fin 3, r.ULd gen gen' * dL gen' a c

/-- The inverse rotations of eq. (24): `e_L = U_L^{e†} e'_L`. -/
def unrotatedEL (r : FermionRotations) (eL' : Fin 3 → Fin 2 → ℂ)
    (gen : Fin 3) (a : Fin 2) : ℂ := ∑ gen' : Fin 3, star (r.ULe gen' gen) * eL' gen' a

/-- The Cabibbo–Kobayashi–Maskawa matrix `V^q = U_L^u U_L^{d†}`. -/
def ckmMatrix (r : FermionRotations) : Matrix (Fin 3) (Fin 3) ℂ :=
  r.ULu * (r.ULd)ᴴ

/-- The Pontecorvo–Maki–Nakagawa–Sakata matrix `V^l = U_L^ν U_L^{e†}`. -/
def pmnsMatrix (r : FermionRotations) : Matrix (Fin 3) (Fin 3) ℂ :=
  r.ULnu * (r.ULe)ᴴ

/-- The cosine factor `c_j = √(1 - s_j²)` of eq. (25). -/
def cFactor (s : ℝ) : ℝ := √(1 - s ^ 2)

/-- The standard parameterization of eq. (25) of a quark- or lepton-mixing
matrix, from the phase `δ` and the sines `s₁₂, s₁₃, s₂₃`, with
`c_j = √(1 - s_j²)`. -/
def paramV (δ s12 s13 s23 : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![(1 : ℂ), 0, 0; 0, (cFactor s23 : ℂ), (s23 : ℂ); 0, (-s23 : ℂ), cFactor s23]
    * !![Complex.exp (-Complex.I * δ / 2), 0, 0; 0, 1, 0; 0, 0, Complex.exp (Complex.I * δ / 2)]
    * !![(cFactor s13 : ℂ), 0, (s13 : ℂ); 0, 1, 0; (-s13 : ℂ), 0, cFactor s13]
    * !![Complex.exp (Complex.I * δ / 2), 0, 0; 0, 1, 0; 0, 0, Complex.exp (-Complex.I * δ / 2)]
    * !![(cFactor s12 : ℂ), (s12 : ℂ), 0; (-s12 : ℂ), cFactor s12, 0; 0, 0, 1]


end StandardModelLagrangian
end


