-- Prove2me | Definitions.hex_84.hex_68.Def_PPN
-- name    : PPN
-- status  : Definition
-- author  : @LG
-- created : 2026-11-27T14:01:14.332796+00:00
-- url     : https://prove2.me/theorems/846877c4-9c11-5658-ac5f-f351b6e1773d
-- title:
--   The PPN parameter bookkeeping: the ten beta-delta parameters, the alpha-zeta transformation laws with ξ from the 3η identity, the metric components g00, g0i, gij, and the static isotropic coefficients
-- statement:
--   The parameter bookkeeping and metric-component algebra of the parameterized post-Newtonian (PPN) formalism as a concrete framework of real scalars.  Data: a structure PPNParameters of ten real fields gamma, beta, beta1, beta2, beta3, beta4, Delta1, Delta2, zeta, eta (the source's beta-delta notation), with the general-relativity point grPPN = <1,1,1,1,1,1,1,1,0,0> from the source's 'gamma=beta=beta1=beta2=beta3=beta4=Delta1=Delta2=1 and zeta=eta=0'.  The alpha-zeta transformation laws are defined exactly as displayed: alpha1 p = 7*Delta1 + Delta2 - 4*gamma - 4; alpha2 p = Delta2 + zeta - 1; alpha3 p = 4*beta1 - 2*gamma - 2 - zeta; zeta1 p = zeta; zeta2 p = 2*beta + 2*beta2 - 3*gamma - 1; zeta3 p = beta3 - 1; zeta4 p = beta4 - gamma; and xi from the source's '3 eta = 12 beta - 3 gamma - 9 + 10 xi - 3 alpha1 + 2 alpha2 - 2 zeta1 - zeta2'.  The metric potentials form a structure PPNPotentials of ten opaque real scalars U, PhiW, Phi1, Phi2, Phi3, Phi4, A, w2U, wiwjUij, wiVi (the source's ten potentials with the coordinate-velocity combinations pre-contracted as its formulas display them).  Metric components at the displayed order: g00 p Phi with the source's full coefficient pattern; g0i p V W wU wjUij with half-integer coefficients; gij p U i j = (1 + 2*gamma*U) * delta3 i j with delta3 the Kronecker delta (its three basic properties proven in the file); and the static isotropic coefficients A_static p u = 1 - 2*u + 2*(beta - gamma)*u and B_static p u = 1 + 2*gamma*u with u = GM/(c^2 r).
-- source:
--   Wikipedia, Parameterized post-Newtonian formalism, https://en.wikipedia.org/wiki/Parameterized_post-Newtonian_formalism (source of the quoted statements, reproduced verbatim in the definition file)

import Mathlib

/-!
The parameterized post-Newtonian (PPN) formalism — the ten PPN parameters, the
transformation between the beta-delta and alpha-zeta notations, the metric-potential
relationship, and the static isotropic example, formalized as a concrete algebraic
framework of real scalar parameters and metric components.

Source: Wikipedia, *Parameterized post-Newtonian formalism*,
https://en.wikipedia.org/wiki/Parameterized_post-Newtonian_formalism .  Exact source
statements:

"In physics, the parameterized post-Newtonian formalism or PPN formalism, is a version
of the post-Newtonian approximation to theory of general relativity which includes
adjustable parameters."  "The Parameterized post-Newtonian (PPN) formulation alters the
basic post-Newtonian equations by replacing the numerical coefficients with adjustable
parameters.  Different values of the parameters create different theories of gravity
suitable for different circumstances."  "Ten post-Newtonian parameters completely
characterize the weak-field behavior of the theory."

Beta-delta notation: "In this notation, general relativity has PPN parameters
\u03b3=\u03b2=\u03b21=\u03b22=\u03b23=\u03b24=\u03941=\u03942=1 and \u03b6=\u03b7=0."

Alpha-zeta notation (the transformation laws): "\u03b11=7\u03941+\u03942\u22124\u03b3\u22124",
"\u03b12=\u03942+\u03b6\u22121", "\u03b13=4\u03b21\u22122\u03b3\u22122\u2212\u03b6",
"\u03b61=\u03b6", "\u03b62=2\u03b2+2\u03b22\u22123\u03b3\u22121",
"\u03b63=\u03b23\u22121", "\u03b64=\u03b24\u2212\u03b3",
"3\u03b7=12\u03b2\u22123\u03b3\u22129+10\u03be\u22123\u03b11+2\u03b12\u22122\u03b61\u2212\u03b62";
"In this notation, general relativity has PPN parameters \u03b3=\u03b2=1 and
\u03b11=\u03b12=\u03b13=\u03b61=\u03b62=\u03b63=\u03b64=\u03be=0".

Metric-potential relationship: "The mathematical relationship between the metric, metric
potentials and PPN parameters for this notation is:" g00 = \u22121+2U\u22122\u03b2U\u00b2\u22122\u03be\u03a6_W +
(2\u03b3+2+\u03b13+\u03b61\u22122\u03be)\u03a6\u2081 + 2(3\u03b3\u22122\u03b2+1+\u03b22+\u03be)\u03a6\u2082 + 2(1+\u03b63)\u03a6\u2083 +
2(3\u03b3+3\u03b64\u22122\u03be)\u03a6\u2084 \u2212 (\u03b61\u22122\u03be)A \u2212 (\u03b11\u2212\u03b12\u2212\u03b13)w\u00b2U \u2212 \u03b12 w_i w_j U^ij +
(2\u03b13\u2212\u03b11)w_iV_i (+ O(\u03b5\u00b3)); g0i = \u2212\u00bd(4\u03b3+3+\u03b11\u2212\u03b12+\u03b61\u22122\u03be)V_i \u2212
\u00bd(1+\u03b12\u2212\u03b61+2\u03be)W_i \u2212 \u00bd(\u03b11\u22122\u03b12)w_iU \u2212 \u03b12 w_jU^ij (+ O(\u03b5^(5/2)));
gij = (1+2\u03b3U)\u03b4ij (+ O(\u03b5\u00b2)).  "There are ten metric potentials, U, Uij, \u03a6W, A,
\u03a61, \u03a62, \u03a63, \u03a64, Vi and Wi, one for each PPN parameter to ensure a unique
solution."  "wi is the velocity vector of the PPN coordinate system relative to the mean
rest-frame of the universe."

Static isotropic example: "This isotropic and static spacetime would have distances
known as proper time measured by the metric: ds\u00b2=\u2212A(r)dt\u00b2+B(r)dr\u00b2+r\u00b2d\u03a9\u00b2",
with "A(r)=1\u22122GMc\u207b\u00b2r\u207b\u00b9+2(\u03b2\u2212\u03b3)(GMc\u207b\u00b2r\u207b\u00b9)+\u2026" and
"B(r)=1+2\u03b3(GMc\u207b\u00b2r\u207b\u00b9)+\u2026".  "The parameters \u03b2 and \u03b3 are both equal to 1 in
Einstein gravity.  Solar System tests of general relativity match that value to better
than one part in ten thousand."

Scope (disclosed): the framework formalizes the parameter bookkeeping and the displayed
algebraic relationships at the order shown; the O(\u03b5\u1d4f) remainder terms of the
post-Newtonian expansion are not part of the formalization (the displayed identities are
taken at the stated order).  The metric potentials are opaque real scalars (the
coordinate-velocity combinations w\u00b2U, w_iw_jU^ij, w_iU, w_jU^ij, w_iV_i appear
pre-contracted as the source's formula displays them); their integral forms over the
matter distribution, the post-Newtonian expansion machinery, the field equations, the
nine-step application process, and the theory-comparison tables are out of scope.
-/

namespace PPN

/-- The ten PPN parameters in the beta-delta notation of Will (1971), Ni (1972) and
Misner et al. (1973): "\u03b3=\u03b2=\u03b21=\u03b22=\u03b23=\u03b24=\u03941=\u03942=1 and \u03b6=\u03b7=0"
for general relativity. -/
structure PPNParameters where
  gamma : ℝ
  beta : ℝ
  beta1 : ℝ
  beta2 : ℝ
  beta3 : ℝ
  beta4 : ℝ
  Delta1 : ℝ
  Delta2 : ℝ
  zeta : ℝ
  eta : ℝ

/-- General relativity's PPN parameter values in the beta-delta notation. -/
def grPPN : PPNParameters := ⟨1, 1, 1, 1, 1, 1, 1, 1, 0, 0⟩

/-- \u03b11 = 7\u03941 + \u03942 \u2212 4\u03b3 \u2212 4 (preferred-frame). -/
def alpha1 (p : PPNParameters) : ℝ := 7 * p.Delta1 + p.Delta2 - 4 * p.gamma - 4

/-- \u03b12 = \u03942 + \u03b6 \u2212 1 (preferred-frame). -/
def alpha2 (p : PPNParameters) : ℝ := p.Delta2 + p.zeta - 1

/-- \u03b13 = 4\u03b21 \u2212 2\u03b3 \u2212 2 \u2212 \u03b6 (preferred-frame and conservation). -/
def alpha3 (p : PPNParameters) : ℝ := 4 * p.beta1 - 2 * p.gamma - 2 - p.zeta

/-- \u03b61 = \u03b6 (conservation). -/
def zeta1 (p : PPNParameters) : ℝ := p.zeta

/-- \u03b62 = 2\u03b2 + 2\u03b22 \u2212 3\u03b3 \u2212 1 (conservation). -/
def zeta2 (p : PPNParameters) : ℝ := 2 * p.beta + 2 * p.beta2 - 3 * p.gamma - 1

/-- \u03b63 = \u03b23 \u2212 1 (conservation). -/
def zeta3 (p : PPNParameters) : ℝ := p.beta3 - 1

/-- \u03b64 = \u03b24 \u2212 \u03b3 (conservation). -/
def zeta4 (p : PPNParameters) : ℝ := p.beta4 - p.gamma

/-- \u03be, calculated from "3\u03b7=12\u03b2\u22123\u03b3\u22129+10\u03be\u22123\u03b11+2\u03b12\u22122\u03b61\u2212\u03b62". -/
noncomputable def xi (p : PPNParameters) : ℝ :=
  (3 * p.eta - 12 * p.beta + 3 * p.gamma + 9 + 3 * alpha1 p - 2 * alpha2 p
    + 2 * zeta1 p + zeta2 p) / 10

/-- The metric potentials of the displayed g00 component: the source's ten metric
potentials "U, Uij, \u03a6W, A, \u03a61, \u03a62, \u03a63, \u03a64, Vi and Wi" appear
pre-contracted as the formula displays them (U\u00b2, w\u00b2U, w_iw_jU^ij, w_iV_i). -/
structure PPNPotentials where
  U : ℝ
  PhiW : ℝ
  Phi1 : ℝ
  Phi2 : ℝ
  Phi3 : ℝ
  Phi4 : ℝ
  A : ℝ
  w2U : ℝ
  wiwjUij : ℝ
  wiVi : ℝ

/-- The PPN metric component g00 at the displayed order: "\u22121+2U\u22122\u03b2U\u00b2\u22122\u03be\u03a6_W+
(2\u03b3+2+\u03b13+\u03b61\u22122\u03be)\u03a6\u2081+2(3\u03b3\u22122\u03b2+1+\u03b22+\u03be)\u03a6\u2082
+2(1+\u03b63)\u03a6\u2083+2(3\u03b3+3\u03b64\u22122\u03be)\u03a6\u2084\u2212(\u03b61\u22122\u03be)A
\u2212(\u03b11\u2212\u03b12\u2212\u03b13)w\u00b2U\u2212\u03b12w_iw_jU^ij+(2\u03b13\u2212\u03b11)w_iV_i". -/
noncomputable def g00 (p : PPNParameters) (Φ : PPNPotentials) : ℝ :=
  -1 + 2 * Φ.U - 2 * p.beta * Φ.U ^ 2 - 2 * xi p * Φ.PhiW
    + (2 * p.gamma + 2 + alpha3 p + zeta1 p - 2 * xi p) * Φ.Phi1
    + 2 * (3 * p.gamma - 2 * p.beta + 1 + p.beta2 + xi p) * Φ.Phi2
    + 2 * (1 + zeta3 p) * Φ.Phi3
    + 2 * (3 * p.gamma + 3 * zeta4 p - 2 * xi p) * Φ.Phi4
    - (zeta1 p - 2 * xi p) * Φ.A
    - (alpha1 p - alpha2 p - alpha3 p) * Φ.w2U
    - alpha2 p * Φ.wiwjUij
    + (2 * alpha3 p - alpha1 p) * Φ.wiVi

/-- The PPN metric component g0i at the displayed order:
"\u2212\u00bd(4\u03b3+3+\u03b11\u2212\u03b12+\u03b61\u22122\u03be)V_i\u2212\u00bd(1+\u03b12\u2212\u03b61+2\u03be)W_i
\u2212\u00bd(\u03b11\u22122\u03b12)w_iU\u2212\u03b12w_jU^ij", with w_iU and w_jU^ij pre-contracted. -/
noncomputable def g0i (p : PPNParameters) (V W wU wjUij : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * (4 * p.gamma + 3 + alpha1 p - alpha2 p + zeta1 p - 2 * xi p) * V
    - (1 / 2 : ℝ) * (1 + alpha2 p - zeta1 p + 2 * xi p) * W
    - (1 / 2 : ℝ) * (alpha1 p - 2 * alpha2 p) * wU
    - alpha2 p * wjUij

/-- The Kronecker delta on the spatial indices: "\u03b4ij=1 if and only if i=j, 0
otherwise." -/
def delta3 (i j : Fin 3) : ℝ := if i = j then 1 else 0

lemma delta3_self (i : Fin 3) : delta3 i i = 1 := by simp [delta3]

lemma delta3_ne (i j : Fin 3) (h : i ≠ j) : delta3 i j = 0 := by simp [delta3, h]

lemma delta3_comm (i j : Fin 3) : delta3 i j = delta3 j i := by
  by_cases h : i = j
  · simp [h]
  · rw [delta3, delta3, if_neg h, if_neg (Ne.symm h)]

/-- The PPN spatial metric components at the displayed order: "gij=(1+2\u03b3U)\u03b4ij". -/
def gij (p : PPNParameters) (U : ℝ) (i j : Fin 3) : ℝ :=
  (1 + 2 * p.gamma * U) * delta3 i j

/-- The coefficient A of the static isotropic example at the displayed order:
"A(r)=1\u22122GMc\u207b\u00b2r\u207b\u00b9+2(\u03b2\u2212\u03b3)(GMc\u207b\u00b2r\u207b\u00b9)+\u2026", with
u = GM/(c\u00b2r) the source's small ratio of gravitational potential energy to rest
mass. -/
def A_static (p : PPNParameters) (u : ℝ) : ℝ := 1 - 2 * u + 2 * (p.beta - p.gamma) * u

/-- The coefficient B of the static isotropic example at the displayed order:
"B(r)=1+2\u03b3(GMc\u207b\u00b2r\u207b\u00b9)+\u2026". -/
def B_static (p : PPNParameters) (u : ℝ) : ℝ := 1 + 2 * p.gamma * u

end PPN


