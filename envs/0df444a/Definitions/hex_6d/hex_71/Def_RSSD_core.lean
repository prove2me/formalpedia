-- Prove2me | Definitions.hex_6d.hex_71.Def_RSSD_core
-- name    : RSSD_core
-- status  : Definition
-- author  : @もち
-- created : 2026-12-13T13:11:33.160129+00:00
-- url     : https://prove2.me/theorems/6d711379-274b-5158-9e75-9a8fa74b199f
-- title:
--   Auxiliary definitions for the uniqueness proof of the Dirichlet problem above a rough surface
-- statement:
--   Auxiliary definitions (Green-type kernels, strip and truncation sets, Rellich-type energy forms, Sommerfeld-type remainders) and a few elementary lemmas used internally to split the proof of dirichlet_unique_upper into verifiable nodes. All declarations live in the namespace RSSD.
-- source:
--   Internal decomposition of the proof of dirichlet_unique_upper (after Chandler-Wilde and Zhang, SIAM J. Appl. Math. 58 (1998)).

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

namespace RSSD
section

open MeasureTheory Filter Topology InnerProductSpace
open RoughSurfaceScattering

namespace RLM

noncomputable def sig (x : R2) : R2 := pt (x 0) (-(x 1))

lemma sig_sig (x : R2) : sig (sig x) = x := by
  ext i; fin_cases i <;> simp [sig, pt]


noncomputable def sLE : R2 ≃ₗ[ℝ] R2 where
  toFun := sig
  invFun := sig
  map_add' x y := by ext i; fin_cases i <;> simp [sig, pt] <;> ring
  map_smul' c x := by ext i; fin_cases i <;> simp [sig, pt]
  left_inv x := sig_sig x
  right_inv x := sig_sig x

lemma norm_sig (x : R2) : ‖sig x‖ = ‖x‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  simp [sig, pt]

noncomputable def sI : R2 ≃ₗᵢ[ℝ] R2 := { sLE with norm_map' := norm_sig }








end RLM

namespace RLM



/-- second-derivative notation -/
noncomputable def D2 (V : R2 → ℂ) (y u a : R2) : ℂ := fderiv ℝ (fderiv ℝ V) y u a




/-- Rellich field (vertical multiplier) -/
noncomputable def RP (V W : R2 → ℂ) (y : R2) : ℂ :=
  fderiv ℝ W y (pt 0 1) * fderiv ℝ V y (pt 1 0) + fderiv ℝ V y (pt 0 1) * fderiv ℝ W y (pt 1 0)

noncomputable def RQ (k : ℝ) (V W : R2 → ℂ) (y : R2) : ℂ :=
  fderiv ℝ W y (pt 0 1) * fderiv ℝ V y (pt 0 1) - fderiv ℝ W y (pt 1 0) * fderiv ℝ V y (pt 1 0) +
    (k : ℂ) ^ 2 * (W y * V y)

/-- Green flux `V ∂_u W - W ∂_u V` -/
noncomputable def GF (V W : R2 → ℂ) (u : R2) (y : R2) : ℂ :=
  V y * fderiv ℝ W y u - W y * fderiv ℝ V y u






end RLM

end

section

open ComplexConjugate

namespace RLM





open MeasureTheory Filter Topology
open RoughSurfaceScattering





noncomputable def arc (H R ψ : ℝ) : R2 := pt (R * Real.cos ψ) (H + R * Real.sin ψ)








variable {k : ℝ} {H : ℝ} {U : Set R2} {v : R2 → ℂ} {C : ℝ}





end RLM

end

section

open MeasureTheory Filter Topology InnerProductSpace
open MeasureTheory Metric Filter Topology
open MeasureTheory Metric Filter Topology InnerProductSpace
open RoughSurfaceScattering



noncomputable def Lam (w : R2) : ℝ := ‖w‖ ^ 2 * Real.log (‖w‖ ^ 2)

noncomputable def Lam' (w : R2) : R2 →L[ℝ] ℝ :=
  (Real.log (‖w‖ ^ 2) + 1) • (2 • innerSL ℝ w)

















/-- Coefficients of `J₀(x) = P_J((x/2)²)`. -/
noncomputable def cJ (m : ℕ) : ℝ := (-1 : ℝ) ^ m / ((m.factorial : ℝ) ^ 2)

/-- Coefficients of the series part of `Y₀`: `∑ (-1)^m H_{m+1} (x/2)^{2(m+1)}/((m+1)!)² =
t · P_S(t)` with `t = (x/2)²`. -/
noncomputable def cS (m : ℕ) : ℝ :=
  (-1 : ℝ) ^ m * (harmonic (m + 1) : ℝ) / (((m + 1).factorial : ℝ) ^ 2)

noncomputable def PJ (t : ℝ) : ℝ := ∑' m, cJ m * t ^ m
noncomputable def PS (t : ℝ) : ℝ := ∑' m, cS m * t ^ m






/-- `t = (k|y|/2)²`. -/
noncomputable def tq (k : ℝ) (y : R2) : ℝ := (k * ‖y‖ / 2) ^ 2

/-- Smooth factor in front of the logarithmic singularity: `a(y) = J₀(k|y|)`. -/
noncomputable def aF (k : ℝ) (y : R2) : ℂ := (PJ (tq k y) : ℂ)

/-- Smooth remainder `b(y)` of `Φ_k`. -/
noncomputable def bF (k : ℝ) (y : R2) : ℂ :=
  (Complex.I / 4 - (((Real.log (k / 2) + Real.eulerMascheroniConstant) / (2 * Real.pi) : ℝ) : ℂ)) *
    (PJ (tq k y) : ℂ) - (((1 / (2 * Real.pi)) * (tq k y * PS (tq k y)) : ℝ) : ℂ)








noncomputable def dJ (A B : ℝ) (m : ℕ) : ℝ := cJ (m + 1) * (A ^ (m + 1) - B ^ (m + 1))

noncomputable def qJ (A B : ℝ) (t : ℝ) : ℝ := ∑' m, dJ A B m * t ^ m



noncomputable def bG (k : ℝ) (w : R2) : ℂ := if k = 0 then 0 else bF k w







noncomputable def Pser (c : ℕ → ℝ) (s : ℝ) : ℝ := ∑' m, c m * s ^ m

def Entire (c : ℕ → ℝ) : Prop := ∀ r : ℝ, 0 ≤ r → Summable fun m => |c m| * r ^ m

def Dco (c : ℕ → ℝ) (m : ℕ) : ℝ := ((m : ℝ) + 1) * c (m + 1)

def Sh (c : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | m + 1 => c m














noncomputable def PJ1 : ℝ → ℝ := Pser (Dco cJ)
noncomputable def Qs : ℝ → ℝ := Pser (Sh cS)
noncomputable def Q1 : ℝ → ℝ := Pser (Dco (Sh cS))







/-- the real radial profiles -/
noncomputable def ell (t : ℝ) : ℝ := -(1 / (4 * Real.pi)) * Real.log t
noncomputable def ell1 (t : ℝ) : ℝ := -(1 / (4 * Real.pi)) * t⁻¹
noncomputable def Jt (A t : ℝ) : ℝ := PJ (A * t)
noncomputable def J1t (A t : ℝ) : ℝ := A * PJ1 (A * t)
noncomputable def Rt (A t : ℝ) : ℝ := Jt A t * ell t + -(1 / (2 * Real.pi)) * Qs (A * t)
noncomputable def R1t (A t : ℝ) : ℝ :=
  J1t A t * ell t + Jt A t * ell1 t + -(1 / (2 * Real.pi)) * (A * Q1 (A * t))




















noncomputable def Qp (k : ℝ) (t : ℝ) : ℂ :=
  (Rt (k ^ 2 / 4) t : ℂ) + (Complex.I / 4 -
    (((Real.log (k / 2) + Real.eulerMascheroniConstant) / (2 * Real.pi) : ℝ) : ℂ)) *
    (Jt (k ^ 2 / 4) t : ℂ)

noncomputable def Qp1 (k : ℝ) (t : ℝ) : ℂ :=
  (R1t (k ^ 2 / 4) t : ℂ) + (Complex.I / 4 -
    (((Real.log (k / 2) + Real.eulerMascheroniConstant) / (2 * Real.pi) : ℝ) : ℂ)) *
    (J1t (k ^ 2 / 4) t : ℂ)









open MeasureTheory Filter Topology InnerProductSpace
open RoughSurfaceScattering

namespace PDY

noncomputable def c4 (k : ℝ) : ℂ := ((k ^ 2 / 4 : ℝ) : ℂ)
noncomputable def Q2 (k t : ℝ) : ℂ := (-(1 : ℂ) * Qp1 k t - c4 k * Qp k t) / (t : ℂ)
noncomputable def Q3 (k t : ℝ) : ℂ := (-(2 : ℂ) * Q2 k t - c4 k * Qp1 k t) / (t : ℂ)
noncomputable def Q4 (k t : ℝ) : ℂ := (-(3 : ℂ) * Q3 k t - c4 k * Q2 k t) / (t : ℂ)









end PDY


open MeasureTheory Filter Topology InnerProductSpace
open RoughSurfaceScattering

namespace PDY

def DR (p : R2 → ℝ) (y : R2) (vp : R2 → ℝ) : Prop :=
  ∃ L : R2 →L[ℝ] ℝ, HasFDerivAt p L y ∧ ∀ c, L c = vp c

def DC (f : R2 → ℂ) (y : R2) (v : R2 → ℂ) : Prop :=
  ∃ L : R2 →L[ℝ] ℂ, HasFDerivAt f L y ∧ ∀ c, L c = v c









section
variable (k : ℝ) (e : R2)

noncomputable def L0 (y : R2) : ℂ := ((2 * inner ℝ e y : ℝ) : ℂ) * Qp1 k (‖y‖ ^ 2)
noncomputable def L1 (y b : R2) : ℂ := ((2 * inner ℝ e b : ℝ) : ℂ) * Qp1 k (‖y‖ ^ 2) +
  ((4 * inner ℝ e y * inner ℝ b y : ℝ) : ℂ) * Q2 k (‖y‖ ^ 2)
noncomputable def L2 (y a b : R2) : ℂ :=
  ((4 * inner ℝ e b * inner ℝ a y + 4 * inner ℝ e a * inner ℝ b y +
    4 * inner ℝ e y * inner ℝ b a : ℝ) : ℂ) * Q2 k (‖y‖ ^ 2) +
  ((8 * inner ℝ e y * inner ℝ b y * inner ℝ a y : ℝ) : ℂ) * Q3 k (‖y‖ ^ 2)
noncomputable def L3 (y c a b : R2) : ℂ :=
  ((4 * inner ℝ e b * inner ℝ a c + 4 * inner ℝ e a * inner ℝ b c +
    4 * inner ℝ e c * inner ℝ b a : ℝ) : ℂ) * Q2 k (‖y‖ ^ 2) +
  (((4 * inner ℝ e b * inner ℝ a y + 4 * inner ℝ e a * inner ℝ b y +
    4 * inner ℝ e y * inner ℝ b a) * (2 * inner ℝ c y) +
    8 * (inner ℝ e c * inner ℝ b y * inner ℝ a y + inner ℝ e y * inner ℝ b c * inner ℝ a y +
      inner ℝ e y * inner ℝ b y * inner ℝ a c) : ℝ) : ℂ) * Q3 k (‖y‖ ^ 2) +
  ((8 * inner ℝ e y * inner ℝ b y * inner ℝ a y * (2 * inner ℝ c y) : ℝ) : ℂ) * Q4 k (‖y‖ ^ 2)

variable {k e}




end

end PDY


open MeasureTheory Filter Topology InnerProductSpace
open RoughSurfaceScattering



open MeasureTheory Filter Topology InnerProductSpace
open RoughSurfaceScattering

namespace PFF
open PDY

noncomputable def f (k r : ℝ) : ℂ := 2 * Qp k (r ^ 2)
noncomputable def f1 (k r : ℝ) : ℂ := 4 * (r : ℂ) * Qp1 k (r ^ 2)
noncomputable def E (k r : ℝ) : ℂ := Complex.exp (-(Complex.I * k * r))
noncomputable def w (k r : ℝ) : ℂ := E k r * ((Real.sqrt r : ℝ) : ℂ) * f k r
noncomputable def w1 (k r : ℝ) : ℂ :=
  E k r * ((Real.sqrt r : ℝ) : ℂ) * (f1 k r + (1 / (2 * (r : ℂ)) - Complex.I * k) * f k r)
noncomputable def w2 (k r : ℝ) : ℂ := -2 * Complex.I * k * w1 k r - w k r / (4 * (r : ℂ) ^ 2)







end PFF


open MeasureTheory Filter Topology InnerProductSpace
open RoughSurfaceScattering

namespace PFF
open PDY

noncomputable def cL (k : ℝ) : ℂ := Complex.I / (2 * (Real.sqrt k : ℂ)) *
  (Real.sqrt (2 / Real.pi) : ℂ) * Complex.exp ((-(Real.pi / 4) : ℝ) * Complex.I)

noncomputable def Dh (x : ℝ) : ℂ := (Real.sqrt x : ℂ) * hankel01 x -
  (Real.sqrt (2 / Real.pi) : ℂ) * Complex.exp ((x - Real.pi / 4 : ℝ) * Complex.I)







noncomputable def Oh (x : ℝ) : ℂ := (Real.sqrt x : ℂ) * (deriv hankel01 x - Complex.I * hankel01 x)




end PFF


open MeasureTheory Filter Topology InnerProductSpace
open RoughSurfaceScattering

namespace PFF
open PDY


noncomputable def E2 (k r : ℝ) : ℂ := Complex.exp (2 * Complex.I * k * r)
noncomputable def Zb (k r : ℝ) : ℂ := E2 k r * (w1 k r + w k r / (8 * Complex.I * k * (r : ℂ) ^ 2))
noncomputable def Zb' (k r : ℝ) : ℂ :=
  E2 k r * (w1 k r / (8 * Complex.I * k * (r : ℂ) ^ 2) - w k r / (4 * Complex.I * k * (r : ℂ) ^ 3))








end PFF


open MeasureTheory Filter Topology InnerProductSpace
open RoughSurfaceScattering

namespace PFF
open PDY


noncomputable def m1 (k s : ℝ) : ℂ := Complex.I * k - 1 / 2 * ((s : ℂ) ^ (0 + 1))⁻¹
noncomputable def ph (k s : ℝ) : ℂ := Complex.exp (Complex.I * k * s) * (((Real.sqrt s : ℝ) : ℂ))⁻¹
noncomputable def w3 (k s : ℝ) : ℂ := -2 * Complex.I * k * w2 k s -
  1 / 4 * ((s : ℂ) ^ (1 + 1))⁻¹ * w1 k s + 1 / 2 * ((s : ℂ) ^ (2 + 1))⁻¹ * w k s
noncomputable def u (k s : ℝ) : ℂ := w k s - cL k
noncomputable def X1 (k s : ℝ) : ℂ := m1 k s * u k s + w1 k s
noncomputable def Y1 (k s : ℝ) : ℂ := 1 / 2 * ((s : ℂ) ^ (1 + 1))⁻¹ * u k s + m1 k s * w1 k s + w2 k s
noncomputable def Y2 (k s : ℝ) : ℂ := -((s : ℂ) ^ (2 + 1))⁻¹ * u k s + ((s : ℂ) ^ (1 + 1))⁻¹ * w1 k s +
  m1 k s * w2 k s + w3 k s
noncomputable def X2 (k s : ℝ) : ℂ := m1 k s * X1 k s + Y1 k s
noncomputable def X2d (k s : ℝ) : ℂ := 1 / 2 * ((s : ℂ) ^ (1 + 1))⁻¹ * X1 k s + m1 k s * Y1 k s + Y2 k s
noncomputable def X3 (k s : ℝ) : ℂ := m1 k s * X2 k s + X2d k s











end PFF


open MeasureTheory Filter Topology InnerProductSpace
open RoughSurfaceScattering

namespace PFF
open PDY

noncomputable def ρ0 (k s : ℝ) : ℂ := ph k s * u k s
noncomputable def ρ1 (k s : ℝ) : ℂ := ph k s * X1 k s
noncomputable def ρ2 (k s : ℝ) : ℂ := ph k s * X2 k s
noncomputable def ρ3 (k s : ℝ) : ℂ := ph k s * X3 k s
noncomputable def P1 (k s : ℝ) : ℂ := ρ1 k s * (s : ℂ)⁻¹
noncomputable def dP1 (k s : ℝ) : ℂ := ρ2 k s * (s : ℂ)⁻¹ - ρ1 k s * ((s : ℂ) ^ 2)⁻¹
noncomputable def P2 (k s : ℝ) : ℂ := dP1 k s * (s : ℂ)⁻¹
noncomputable def dP2 (k s : ℝ) : ℂ := ρ3 k s * ((s : ℂ) ^ 2)⁻¹ - 3 * ρ2 k s * ((s : ℂ) ^ 3)⁻¹ +
  3 * ρ1 k s * ((s : ℂ) ^ 4)⁻¹
noncomputable def P3 (k s : ℝ) : ℂ := dP2 k s * (s : ℂ)⁻¹






end PFF


open MeasureTheory Filter Topology InnerProductSpace
open RoughSurfaceScattering

namespace PFF
open PDY


noncomputable def M1 (k : ℝ) (y b : R2) : ℂ := ((inner ℝ b y : ℝ) : ℂ) * P1 k ‖y‖
noncomputable def M2 (k : ℝ) (y a b : R2) : ℂ := ((inner ℝ b a : ℝ) : ℂ) * P1 k ‖y‖ +
  ((inner ℝ b y * inner ℝ a y : ℝ) : ℂ) * P2 k ‖y‖
noncomputable def M3 (k : ℝ) (y c a b : R2) : ℂ := ((inner ℝ b a * inner ℝ c y : ℝ) : ℂ) * P2 k ‖y‖ +
  ((inner ℝ b c * inner ℝ a y + inner ℝ b y * inner ℝ a c : ℝ) : ℂ) * P2 k ‖y‖ +
  ((inner ℝ b y * inner ℝ a y * inner ℝ c y : ℝ) : ℂ) * P3 k ‖y‖







noncomputable def Af (k : ℝ) : R2 → ℂ := fun z => 2 * Phi k z 0 -
  (1 + Complex.I) / (2 * Real.sqrt (Real.pi * k)) *
    Complex.exp (Complex.I * k * ‖z‖) * ((‖z‖ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)




end PFF

end

section

open MeasureTheory Filter Topology
open RoughSurfaceScattering

namespace RLM




/-- the half-plane double-layer kernel `∂Φ/∂y₂(x,y)` in closed form -/
noncomputable def kap (k : ℝ) (y x : R2) : ℂ := 2 * (((y 1 - x 1 : ℝ)) : ℂ) * Qp1 k (‖x - y‖ ^ 2)

noncomputable def Dkap (k : ℝ) (y x : R2) : R2 →L[ℝ] ℂ :=
  (EuclideanSpace.proj (1 : Fin 2) : R2 →L[ℝ] ℝ).smulRight (-2 * Qp1 k (‖x - y‖ ^ 2)) +
    (innerSL ℝ (x - y)).smulRight (4 * (((y 1 - x 1 : ℝ)) : ℂ) * PDY.Q2 k (‖x - y‖ ^ 2))









end RLM

end

section

open MeasureTheory Complex
open scoped ContDiff
open RoughSurfaceScattering

namespace GCD

/-- weight `w(t) = t^{-1/2} / (t - 2i)^{1/2}` -/
noncomputable def w (t : ℝ) : ℂ :=
  ((t ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) / (((t : ℂ) - 2 * I) ^ (1 / 2 : ℂ))

noncomputable def F (k : ℝ) (n m : ℕ) (q : ℝ × ℝ) (t : ℝ) : ℂ :=
  w t * ((t ^ n : ℝ) : ℂ) * ((Real.exp (-k * q.1 * t) : ℝ) : ℂ) * (((t : ℂ) - I * q.2)⁻¹) ^ m

noncomputable def L (k : ℝ) (n m : ℕ) (q : ℝ × ℝ) : ℂ := ∫ t in Set.Ioi (0 : ℝ), F k n m q t







/-- the `q`-derivative of the integrand -/
noncomputable def F' (k : ℝ) (n m : ℕ) (q : ℝ × ℝ) (t : ℝ) : ℝ × ℝ →L[ℝ] ℂ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (-(k : ℂ) * F k (n + 1) m q t) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (I * m * F k n (m + 1) q t)













noncomputable def D (k : ℝ) (n m : ℕ) (q : ℝ × ℝ) : ℝ × ℝ →L[ℝ] ℂ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (-(k : ℂ) * L k (n + 1) m q) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (I * m * L k n (m + 1) q)





def Ω : Set (ℝ × ℝ) := {q | 0 < q.1 ∧ 0 < q.2}












/-- Coefficients of `J₀(x) = P_J((x/2)²)`. -/
noncomputable def cJ (m : ℕ) : ℝ := (-1 : ℝ) ^ m / ((m.factorial : ℝ) ^ 2)

/-- Coefficients of the series part of `Y₀`: `∑ (-1)^m H_{m+1} (x/2)^{2(m+1)}/((m+1)!)² =
t · P_S(t)` with `t = (x/2)²`. -/
noncomputable def cS (m : ℕ) : ℝ :=
  (-1 : ℝ) ^ m * (harmonic (m + 1) : ℝ) / (((m + 1).factorial : ℝ) ^ 2)

noncomputable def PJ (t : ℝ) : ℝ := ∑' m, cJ m * t ^ m
noncomputable def PS (t : ℝ) : ℝ := ∑' m, cS m * t ^ m






/-- `t = (k|y|/2)²`. -/
noncomputable def tq (k : ℝ) (y : R2) : ℝ := (k * ‖y‖ / 2) ^ 2

/-- Smooth factor in front of the logarithmic singularity: `a(y) = J₀(k|y|)`. -/
noncomputable def aF (k : ℝ) (y : R2) : ℂ := (PJ (tq k y) : ℂ)

/-- Smooth remainder `b(y)` of `Φ_k`. -/
noncomputable def bF (k : ℝ) (y : R2) : ℂ :=
  (Complex.I / 4 - (((Real.log (k / 2) + Real.eulerMascheroniConstant) / (2 * Real.pi) : ℝ) : ℂ)) *
    (PJ (tq k y) : ℂ) - (((1 / (2 * Real.pi)) * (tq k y * PS (tq k y)) : ℝ) : ℂ)







noncomputable def PhiZ (k : ℝ) (z : R2) : ℂ :=
  aF k z * (((1 / (2 * Real.pi) * Real.log (1 / ‖z‖)) : ℝ) : ℂ) + bF k z






end GCD


namespace GCD

noncomputable def flipv (z : R2) : R2 := pt (z 0) (-(z 1))





end GCD


end

section

open MeasureTheory
open RoughSurfaceScattering

noncomputable local instance instNACG_CLM2 : NormedAddCommGroup (R2 →L[ℝ] R2 →L[ℝ] ℂ) :=
  ContinuousLinearMap.toNormedAddCommGroup

namespace GIL

variable (K : R2 → ℝ → ℂ)

noncomputable def K1 (x : R2) (t : ℝ) : R2 →L[ℝ] ℂ := fderiv ℝ (fun x => K x t) x
noncomputable def K2 (x : R2) (t : ℝ) : R2 →L[ℝ] R2 →L[ℝ] ℂ := fderiv ℝ (fun x' => K1 K x' t) x

variable {K}

structure Hyp (K : R2 → ℝ → ℂ) (U : Set R2) : Prop where
  isOpen : IsOpen U
  cd : ∀ t, ∀ x ∈ U, ContDiffAt ℝ 2 (fun x => K x t) x
  m0 : ∀ x ∈ U, AEStronglyMeasurable (K x) volume
  m1 : ∀ x ∈ U, AEStronglyMeasurable (K1 K x) volume
  m2 : ∀ x ∈ U, AEStronglyMeasurable (K2 K x) volume
  bd : ∀ x0 ∈ U, ∃ r > 0, Metric.ball x0 r ⊆ U ∧ ∃ g : ℝ → ℝ, Integrable g ∧
    ∀ x ∈ Metric.ball x0 r, ∀ t, ‖K x t‖ ≤ g t ∧ ‖K1 K x t‖ ≤ g t ∧ ‖K2 K x t‖ ≤ g t

variable {U : Set R2}













end GIL

end

section

open MeasureTheory
open RoughSurfaceScattering
open scoped ContDiff

noncomputable local instance instNACG_CLM2' : NormedAddCommGroup (R2 →L[ℝ] R2 →L[ℝ] ℂ) :=
  ContinuousLinearMap.toNormedAddCommGroup

namespace LPG

noncomputable local instance instBS2 : IsBoundedSMul ℂ (R2 →L[ℝ] R2 →L[ℝ] ℂ) :=
  IsBoundedSMul.of_norm_smul_le fun c A => by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    rw [ContinuousLinearMap.smul_apply]
    have h1 : ‖c • A v‖ ≤ ‖c‖ * ‖A v‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
      rw [ContinuousLinearMap.smul_apply, smul_eq_mul, norm_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left ((A v).le_opNorm w) (norm_nonneg _)
    refine h1.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (A.le_opNorm v) (norm_nonneg _)



variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- first and second `x`-partials of `Φ`, as functions of `(x, p)` -/
noncomputable def P1 (Φ : R2 × P → ℂ) (q : R2 × P) : R2 →L[ℝ] ℂ :=
  fderiv ℝ (fun x' => Φ (x', q.2)) q.1
noncomputable def P2 (Φ : R2 × P → ℂ) (q : R2 × P) : R2 →L[ℝ] R2 →L[ℝ] ℂ :=
  fderiv ℝ (fun x' => P1 Φ (x', q.2)) q.1




noncomputable def wt (s t : ℝ) : ℝ := (1 + |s - t|) ^ (-(3 / 2 : ℝ))








end LPG

end

section

open MeasureTheory Filter Topology
open RoughSurfaceScattering

noncomputable local instance instNACG_CLM2R : NormedAddCommGroup (R2 →L[ℝ] R2 →L[ℝ] ℂ) :=
  ContinuousLinearMap.toNormedAddCommGroup

noncomputable local instance instBS2R : IsBoundedSMul ℂ (R2 →L[ℝ] R2 →L[ℝ] ℂ) :=
  IsBoundedSMul.of_norm_smul_le fun c A => by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    rw [ContinuousLinearMap.smul_apply]
    have h1 : ‖c • A v‖ ≤ ‖c‖ * ‖A v‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
      rw [ContinuousLinearMap.smul_apply, smul_eq_mul, norm_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left ((A v).le_opNorm w) (norm_nonneg _)
    refine h1.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (A.le_opNorm v) (norm_nonneg _)

namespace RLM



/-- joint kernel `(x, y) ↦ ∂Φ/∂y₂(x,y)` -/
noncomputable def kapJ (k : ℝ) (p : R2 × R2) : ℂ := kap k p.2 p.1










/-- truncated density weight -/
noncomputable def cT (A : ℝ) (φ : ℝ → ℂ) (t : ℝ) : ℂ := 2 * (Set.Icc (-A) A).indicator φ t

/-- the truncated upward-propagating field -/
noncomputable def vT (k h A : ℝ) (φ : ℝ → ℂ) (x : R2) : ℂ :=
  ∫ t, kapJ k (x, pt t h) * cT A φ t









end RLM

end

section

open MeasureTheory Filter Topology
open RoughSurfaceScattering ComplexConjugate

noncomputable local instance instNACG_CLM2R5 : NormedAddCommGroup (R2 →L[ℝ] R2 →L[ℝ] ℂ) :=
  ContinuousLinearMap.toNormedAddCommGroup


end


section

open MeasureTheory Filter Topology Set
open RoughSurfaceScattering ComplexConjugate

namespace RLM
























/-- Trace versions of the Rellich / Green fields for `V = conj w`, `W = w`, built from `Dw`. -/
noncomputable def RPt (Dw : R2 → (R2 →L[ℝ] ℂ)) (x : R2) : ℂ :=
  Dw x (pt 0 1) * conj (Dw x (pt 1 0)) + conj (Dw x (pt 0 1)) * Dw x (pt 1 0)

noncomputable def RQt (k : ℝ) (w : R2 → ℂ) (Dw : R2 → (R2 →L[ℝ] ℂ)) (x : R2) : ℂ :=
  Dw x (pt 0 1) * conj (Dw x (pt 0 1)) - Dw x (pt 1 0) * conj (Dw x (pt 1 0)) +
    (k : ℂ) ^ 2 * (w x * conj (w x))

noncomputable def GFt (w : R2 → ℂ) (Dw : R2 → (R2 →L[ℝ] ℂ)) (u : R2) (x : R2) : ℂ :=
  conj (w x) * Dw x u - w x * conj (Dw x u)


end RLM

end

section

open MeasureTheory Filter Topology Set
open RoughSurfaceScattering ComplexConjugate

namespace RLM

/-- Vector Sommerfeld condition with centre `pt 0 H`, valid above `Γ_H`. -/
def SommUp (k H C : ℝ) (V : R2 → ℂ) : Prop :=
  ∀ x : R2, H ≤ x 1 → 1 ≤ ‖x - pt 0 H‖ →
    ‖V x‖ ≤ C * ‖x - pt 0 H‖ ^ (-(1/2:ℝ)) ∧
    ∀ e : R2, ‖e‖ ≤ 1 → ‖fderiv ℝ V x e - Complex.I * k *
      ((inner ℝ (‖x - pt 0 H‖⁻¹ • (x - pt 0 H)) e : ℝ) : ℂ) * V x‖ ≤ C * ‖x - pt 0 H‖ ^ (-(3/2:ℝ))





abbrev R3 := EuclideanSpace ℝ (Fin 3)

noncomputable def prj : R3 →L[ℝ] R2 :=
  (EuclideanSpace.proj (0 : Fin 3)).smulRight (pt 1 0 : R2) +
    (EuclideanSpace.proj (1 : Fin 3)).smulRight (pt 0 1 : R2)


noncomputable def lft (e : R2) : R3 := !₂[e 0, e 1, 0]





end RLM

end


section

open MeasureTheory
open MeasureTheory Filter Topology InnerProductSpace
open MeasureTheory Filter Topology InnerProductSpace Set
open MeasureTheory Metric Filter Topology
open MeasureTheory Metric Filter Topology InnerProductSpace
open RoughSurfaceScattering
namespace RLU



noncomputable def Lam (w : R2) : ℝ := ‖w‖ ^ 2 * Real.log (‖w‖ ^ 2)

noncomputable def Lam' (w : R2) : R2 →L[ℝ] ℝ :=
  (Real.log (‖w‖ ^ 2) + 1) • (2 • innerSL ℝ w)

















/-- Coefficients of `J₀(x) = P_J((x/2)²)`. -/
noncomputable def cJ (m : ℕ) : ℝ := (-1 : ℝ) ^ m / ((m.factorial : ℝ) ^ 2)

/-- Coefficients of the series part of `Y₀`: `∑ (-1)^m H_{m+1} (x/2)^{2(m+1)}/((m+1)!)² =
t · P_S(t)` with `t = (x/2)²`. -/
noncomputable def cS (m : ℕ) : ℝ :=
  (-1 : ℝ) ^ m * (harmonic (m + 1) : ℝ) / (((m + 1).factorial : ℝ) ^ 2)

noncomputable def PJ (t : ℝ) : ℝ := ∑' m, cJ m * t ^ m
noncomputable def PS (t : ℝ) : ℝ := ∑' m, cS m * t ^ m






/-- `t = (k|y|/2)²`. -/
noncomputable def tq (k : ℝ) (y : R2) : ℝ := (k * ‖y‖ / 2) ^ 2

/-- Smooth factor in front of the logarithmic singularity: `a(y) = J₀(k|y|)`. -/
noncomputable def aF (k : ℝ) (y : R2) : ℂ := (PJ (tq k y) : ℂ)

/-- Smooth remainder `b(y)` of `Φ_k`. -/
noncomputable def bF (k : ℝ) (y : R2) : ℂ :=
  (Complex.I / 4 - (((Real.log (k / 2) + Real.eulerMascheroniConstant) / (2 * Real.pi) : ℝ) : ℂ)) *
    (PJ (tq k y) : ℂ) - (((1 / (2 * Real.pi)) * (tq k y * PS (tq k y)) : ℝ) : ℂ)








noncomputable def dJ (A B : ℝ) (m : ℕ) : ℝ := cJ (m + 1) * (A ^ (m + 1) - B ^ (m + 1))

noncomputable def qJ (A B : ℝ) (t : ℝ) : ℝ := ∑' m, dJ A B m * t ^ m



noncomputable def bG (k : ℝ) (w : R2) : ℂ := if k = 0 then 0 else bF k w







noncomputable def Pser (c : ℕ → ℝ) (s : ℝ) : ℝ := ∑' m, c m * s ^ m

def Entire (c : ℕ → ℝ) : Prop := ∀ r : ℝ, 0 ≤ r → Summable fun m => |c m| * r ^ m

def Dco (c : ℕ → ℝ) (m : ℕ) : ℝ := ((m : ℝ) + 1) * c (m + 1)

def Sh (c : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | m + 1 => c m














noncomputable def PJ1 : ℝ → ℝ := Pser (Dco cJ)
noncomputable def Qs : ℝ → ℝ := Pser (Sh cS)
noncomputable def Q1 : ℝ → ℝ := Pser (Dco (Sh cS))







/-- the real radial profiles -/
noncomputable def ell (t : ℝ) : ℝ := -(1 / (4 * Real.pi)) * Real.log t
noncomputable def ell1 (t : ℝ) : ℝ := -(1 / (4 * Real.pi)) * t⁻¹
noncomputable def Jt (A t : ℝ) : ℝ := PJ (A * t)
noncomputable def J1t (A t : ℝ) : ℝ := A * PJ1 (A * t)
noncomputable def Rt (A t : ℝ) : ℝ := Jt A t * ell t + -(1 / (2 * Real.pi)) * Qs (A * t)
noncomputable def R1t (A t : ℝ) : ℝ :=
  J1t A t * ell t + Jt A t * ell1 t + -(1 / (2 * Real.pi)) * (A * Q1 (A * t))




















noncomputable def Qp (k : ℝ) (t : ℝ) : ℂ :=
  (Rt (k ^ 2 / 4) t : ℂ) + (Complex.I / 4 -
    (((Real.log (k / 2) + Real.eulerMascheroniConstant) / (2 * Real.pi) : ℝ) : ℂ)) *
    (Jt (k ^ 2 / 4) t : ℂ)

noncomputable def Qp1 (k : ℝ) (t : ℝ) : ℂ :=
  (R1t (k ^ 2 / 4) t : ℂ) + (Complex.I / 4 -
    (((Real.log (k / 2) + Real.eulerMascheroniConstant) / (2 * Real.pi) : ℝ) : ℂ)) *
    (J1t (k ^ 2 / 4) t : ℂ)





















noncomputable def Qp2 (k : ℝ) (t : ℝ) : ℂ := deriv (Qp1 k) t






















end RLU

end



section

open MeasureTheory Filter Topology Set
open RoughSurfaceScattering ComplexConjugate

namespace RLM











/-- the full upward field generated by the density `φ` on `Γ_h` -/
noncomputable def Wf (k h : ℝ) (φ : ℝ → ℂ) (x : R2) : ℂ := ∫ t, kap k (pt t h) x * (2 * φ t)


end RLM

end




section

open MeasureTheory Filter Topology Set ENNReal

namespace RLG

noncomputable def kp (u : ℝ) : ℝ := (1 + |u|) ^ (-(3/2:ℝ))
noncomputable def rh (u : ℝ) : ℝ := (1 + |u|) ^ (-(1/2:ℝ))
noncomputable def Ke (u : ℝ) : ℝ≥0∞ := ENNReal.ofReal (kp u)














/-- the boundary weight `ω_A` -/
noncomputable def om (A t : ℝ) : ℝ := rh (t - A) + rh (t + A)








end RLG

end



section

open MeasureTheory Filter Topology Set ENNReal

namespace RLG

noncomputable def aa (g : ℝ → ℝ≥0∞) (A : ℝ) : ℝ≥0∞ := ∫⁻ t in Icc (-A) A, g t ^ 2
noncomputable def T1 (g : ℝ → ℝ≥0∞) (A : ℝ) : ℝ≥0∞ :=
  ∫⁻ s in (Icc (-A) A)ᶜ, (∫⁻ t in Icc (-A) A, Ke (s - t) * g t) ^ 2
noncomputable def T2 (g : ℝ → ℝ≥0∞) (A : ℝ) : ℝ≥0∞ :=
  ∫⁻ s in Icc (-A) A, (∫⁻ t in (Icc (-A) A)ᶜ, Ke (s - t) * g t) * ∫⁻ t, Ke (s - t) * g t








end RLG

end





section

open MeasureTheory Filter Topology Set
open RoughSurfaceScattering

namespace RLN

noncomputable def P0 (k : ℝ) (z : R2) : ℂ := Phi k z 0










end RLN

end

section

open MeasureTheory Filter Topology Set
open RoughSurfaceScattering

noncomputable local instance instNACG_CLM2n : NormedAddCommGroup (R2 →L[ℝ] R2 →L[ℝ] ℂ) :=
  ContinuousLinearMap.toNormedAddCommGroup

namespace RLN

noncomputable local instance instBS2n : IsBoundedSMul ℂ (R2 →L[ℝ] R2 →L[ℝ] ℂ) :=
  IsBoundedSMul.of_norm_smul_le fun c A => by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
    rw [ContinuousLinearMap.smul_apply]
    have h1 : ‖c • A v‖ ≤ ‖c‖ * ‖A v‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
      rw [ContinuousLinearMap.smul_apply, smul_eq_mul, norm_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left ((A v).le_opNorm w) (norm_nonneg _)
    refine h1.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (A.le_opNorm v) (norm_nonneg _)

/-- reflection in the horizontal line `x₂ = c₀` -/
noncomputable def rf (c0 : ℝ) (y : R2) : R2 := (y 0) • pt 1 0 + (2 * c0 - y 1) • pt 0 1




/-- joint reflected kernel -/
noncomputable def PJ (k c0 : ℝ) (q : R2 × R2) : ℂ := P0 k (q.1 - q.2) - P0 k (q.1 - rf c0 q.2)








/-- field generated by the reflected kernel with density `c` on `Γ` -/
noncomputable def V (k c0 : ℝ) (f : ℝ → ℝ) (c : ℝ → ℂ) (x : R2) : ℂ := ∫ s, PJ k c0 (x, gpt f s) * c s









end RLN

end

section

open MeasureTheory Filter Topology Set
open RoughSurfaceScattering ComplexConjugate


namespace RLN

noncomputable local instance instNACG_CLM2n3 : NormedAddCommGroup (R2 →L[ℝ] R2 →L[ℝ] ℂ) :=
  ContinuousLinearMap.toNormedAddCommGroup









end RLN

end













end RSSD


