-- Prove2me | Definitions.hex_71.hex_0d.Def_StandardModelLagrangian_Data
-- name    : StandardModelLagrangian_Data
-- status  : Definition
-- author  : @LG
-- created : 2026-11-28T12:07:38.699923+00:00
-- url     : https://prove2.me/theorems/710d616c-e290-40e9-98c3-ea467bda10be
-- title:
--   Field data, parameters and partial derivatives
-- statement:
--   The field-data layer of the Standard Model Lagrangian of eq. (1). `Spacetime := EuclideanSpace ℝ (Fin 4)` is spacetime; $\partial_\mu$ is the Fréchet derivative along the $\mu$-th coordinate direction, given as `partialDeriv` for $\mathbb{C}$-valued fields, `partialDerivR` for $\mathbb{R}$-valued fields and `partialDerivMat` entrywise for matrix-valued fields. `SMFieldData` bundles the gauge potentials $B_\mu$ (real), $W_\mu$ ($2\times 2$ complex) and $G_\mu$ ($3\times 3$ complex), the Higgs doublet $\varphi$, and the three generations of fermions — the lepton doublet $(\nu_L, e_L)$, the singlets $e_R, \nu_R$, the quark doublet $(u_L, d_L)$ and the singlets $u_R, d_R$ — each with generation and spinor indices, quarks additionally with a color index. `SMParameters` bundles the couplings $g_1, g_2, g_3$, the weak mixing angle $\theta_w$, the Higgs vev $v$ and mass $m_h$, and the fermion mass matrices $M^e, M^\nu, M^u, M^d$ of eq. (19). `vev p A` is the unitary-gauge vacuum of eq. (5), $\langle\varphi\rangle_0 = (0, v/\sqrt{2})$, a constant Higgs field.
-- source:
--   J. Shifflett, *Standard Model Lagrangian (including neutrino mass terms)*, http://einstein-schrodinger.com/Standard_Model.pdf (archived: https://perma.cc/QDL7-VQZZ); extract from W. N. Cottingham, D. A. Greenwood, *An Introduction to the Standard Model of Particle Physics*, 2nd ed., Cambridge University Press, 2007, with PDG 2014/2015 constants. eqs. (1), (2)–(4) preamble, (5) and (19);

import Mathlib

/-!
# Standard Model Lagrangian — field data and parameters

The fields of the Standard Model Lagrangian (eq. (1) of the source) with the
source's implicit indices: every fermion carries a generation index
(`e_i = (e, μ, τ)`, `ν_i = (ν_e, ν_μ, ν_τ)`, `u_i = (u, c, t)`,
`d_i = (d, s, b)`), a two-component spinor index contracting into the
Pauli matrices, and — for quarks — a three-component color index.

The model's well-posedness conditions — `W_μ` and `G_μ` traceless Hermitian
(eq. (6) preamble) — are hypotheses on the theorems that need them, not
fields of the data record.
-/

namespace StandardModelLagrangian

/-- Spacetime points, modelled as vectors of `ℝ^4`. -/
abbrev Spacetime := EuclideanSpace ℝ (Fin 4)

/-- The spacetime partial derivative `∂_μ` of a complex-valued field at a
point, as the Fréchet derivative along the `μ`-th coordinate direction. -/
noncomputable def partialDeriv (μ : Fin 4) (f : Spacetime → ℂ) (x : Spacetime) : ℂ :=
  fderiv ℝ f x (EuclideanSpace.single μ 1)

/-- The spacetime partial derivative `∂_μ` of a real-valued field. -/
noncomputable def partialDerivR (μ : Fin 4) (f : Spacetime → ℝ) (x : Spacetime) : ℝ :=
  fderiv ℝ f x (EuclideanSpace.single μ 1)

/-- The spacetime partial derivative `∂_μ` of a matrix-valued field,
entrywise. -/
noncomputable def partialDerivMat {m n : Type*} [DecidableEq m] [DecidableEq n] [Fintype m]
    [Fintype n] (μ : Fin 4) (f : Spacetime → Matrix m n ℂ) (x : Spacetime) :
    Matrix m n ℂ :=
  Matrix.of fun a b => fderiv ℝ (fun y => f y a b) x (EuclideanSpace.single μ 1)

/-- The gauge potentials `B_μ, W_μ, G_μ`, the Higgs doublet `φ`, and the
fermion fields of eq. (1). -/
structure SMFieldData where
  /-- `B_μ` — the `U(1)` gauge potential. -/
  B : Spacetime → Fin 4 → ℝ
  /-- `W_μ` — the `SU(2)` gauge potential. -/
  W : Spacetime → Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  /-- `G_μ` — the `SU(3)` gauge potential. -/
  G : Spacetime → Fin 4 → Matrix (Fin 3) (Fin 3) ℂ
  /-- `φ` — the two-component complex Higgs field. -/
  phi : Spacetime → Fin 2 → ℂ
  /-- The lepton doublet `(ν_L, e_L)`: generation, doublet and spinor indices. -/
  leptonL : Spacetime → Fin 3 → Fin 2 → Fin 2 → ℂ
  /-- `e_R`. -/
  eR : Spacetime → Fin 3 → Fin 2 → ℂ
  /-- `ν_R`. -/
  nuR : Spacetime → Fin 3 → Fin 2 → ℂ
  /-- The quark doublet `(u_L, d_L)`: generation, doublet, spinor and color indices. -/
  quarkL : Spacetime → Fin 3 → Fin 2 → Fin 2 → Fin 3 → ℂ
  /-- `u_R`. -/
  uR : Spacetime → Fin 3 → Fin 2 → Fin 3 → ℂ
  /-- `d_R`. -/
  dR : Spacetime → Fin 3 → Fin 2 → Fin 3 → ℂ

/-- The couplings, the Higgs vacuum expectation value and Higgs mass, and the
`3×3` fermion mass matrices `M^e, M^ν, M^u, M^d` of eq. (19). -/
structure SMParameters where
  /-- `g₁ = e / cos θ_w`. -/
  g1 : ℝ
  /-- `g₂ = e / sin θ_w`. -/
  g2 : ℝ
  /-- `g` — the strong coupling. -/
  g3 : ℝ
  /-- `θ_w` — the weak mixing angle, `sin²θ_w = 0.2315(4)` (eq. (8)). -/
  thetaW : ℝ
  /-- `v` — the Higgs vacuum expectation value, `246 GeV` (PDG). -/
  v : ℝ
  /-- `m_h` — the Higgs mass, `125.02(30) GeV`. -/
  mh : ℝ
  /-- `M^e` — the charged-lepton mass matrix. -/
  Me : Matrix (Fin 3) (Fin 3) ℂ
  /-- `M^ν` — the neutrino mass matrix. -/
  Mnu : Matrix (Fin 3) (Fin 3) ℂ
  /-- `M^u` — the up-type quark mass matrix. -/
  Mu : Matrix (Fin 3) (Fin 3) ℂ
  /-- `M^d` — the down-type quark mass matrix. -/
  Md : Matrix (Fin 3) (Fin 3) ℂ

/-- The vacuum expectation value `<φ>_0 = (0, v)/√2` in the unitary gauge of
eq. (5): a constant Higgs field. -/
noncomputable def vev (p : SMParameters) (A : Fin 2) : ℂ := if A = 1 then p.v / √2 else 0

end StandardModelLagrangian


