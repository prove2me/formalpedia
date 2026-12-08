-- Prove2me | Definitions.hex_a7.hex_be.Def_RenyiGapFreeGirth_Filter
-- name    : RenyiGapFreeGirth_Filter
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:20:40.243613+00:00
-- url     : https://prove2.me/theorems/a7bebecc-3935-57e3-b429-8016618bcc87
-- title:
--   Spherical averages $\sigma_d,\nu_D$, parameters (108) and $N(r,p_0)$ (113), penalties $R_2,R_\infty$, filter $F$, channel $\Phi_{r,p_0}$; (128)-(129) $R_*,F_*,\Phi_*$; Section 8 parameters (133)-(134)
-- statement:
--   $\sigma_d$ is the normalized surface measure on $S^{d-1}_{\mathbb R}$ and $\nu_D$ on $S^{D-1}_{\mathbb C}$; the Hilbert–Schmidt unit sphere of $\mathcal A_D$ is identified with $S^{d-1}_{\mathbb R}$, $d=D(D-1)$, through an orthonormal basis (114). For $p_0>0$, $r\ge1$ (108): $D=2^{15r}$, $\theta=\min\{p_0,1/2\}$, $s=\max\{30r+16,\lceil(r+16)/\theta\rceil\}$, $\delta=2^{-s}$, $t=s+15r+3$, $h=\max\{\lceil(4d+t+3)/16\rceil,6(D-1)+t\}$, $m=64h$, and $N(r,p_0)=8r(72m-7)$ (113). With $J_r^2=(K+968)^r-K^r$, $\alpha_2=2^{4d+3}(9/10)^{2m}$, $\alpha_\infty=2^{6(D-1)}(2048/2079)^m$ and the branches (104):
--
--   $$R_2=\alpha_2\int T_m(T_A/J_r)^2\,d\sigma_d(A),\quad R_\infty=\alpha_\infty\int\Big(\frac{L_z^*L_z}{32^r}\Big)^m d\nu_D(z),\quad F=(I_n+R_2+R_\infty)^{-1/2}$$
--
--   (121), (122), (124), $T_m$ the Chebyshev polynomial of the first kind, and $\Phi_{r,p_0}=\Phi_F$ by (2). For (128): $D_*=256$, $d_*=256\cdot255$, $m_*=3(4d_*+53)=783519$, $\delta_*=2^{-40}$, $C_*=\sqrt{103/2}$, $J_*=\sqrt{50}$, $R_*=\alpha_*\int T_{m_*}(T_{*,A}/J_*)^2d\sigma_{d_*}(A)$, $\alpha_*=2^{4d_*+3}(8/9)^{2m_*}$, $F_*=(I+R_*)^{-1/2}$, $\Phi_*=\Phi_{F_*}$ with branches (105) at $m=m_*$ (129). Section 8: $r=\lceil2g\rceil$, $\ell=\lceil\frac54(6+g/\log2)\rceil$, $m_{SG}=4+\lceil\max\{(\ell+7)/\theta,17\ell+7\}\rceil+(17\ell+5)2^{34\ell-1}$ (134), $B^{SG}_{in}=\lceil16\ell(336m_{SG}-2+\log_23)\rceil$, $B^{SG}_{out}=17\ell$, $B^{ours}_{in}=N(r,p_0)$, $B^{ours}_{out}=15r$ (133).
--
--   **Formalization Note** $\sigma$ is Mathlib's `Measure.toSphere` of Lebesgue measure divided by its total mass; matrix integrals are entrywise Bochner integrals (the integrands are continuous on the compact sphere). The isometry $\mathbb R^d\to\mathcal A_D$ used is $A_{st}=((x_{st}+x_{ts})+i(x_{st}-x_{ts}))/2$ over ordered pairs $s\ne t$, an orthonormal basis of $\mathcal A_D$ other than (114); the uniform measure on the Hilbert–Schmidt sphere is the same for every orthonormal basis. $\mathbb C^D$ is identified with $\mathbb R^{2D}$ by real and imaginary parts, which carries $\sigma_{2D}$ to $\nu_D$. $(I+R)^{-1/2}$ is the continuous functional calculus of $x\mapsto x^{-1/2}$ at $I+R$. $F$ is computed as a complex matrix; the channel uses its entrywise real part (Proposition 6.3 states $F$ is real).
-- source:
--   Zhen, Chen, Wang, Closed-Form Arbitrary-Gap Rényi Nonadditivity Above Any Positive Order via Direct Products of Free Groups and High-Girth Graphs, arXiv:2610.06533v1, Section 3.6, pp. 11-12; Section 3.7, p. 12; Section 6.1, Eqs. (108), (113), pp. 28-29; Sections 6.2-6.4, Eqs. (114), (121), (122), (124), pp. 29-32; Section 6.6, Eqs. (128)-(129), p. 34; Section 8, Eqs. (133)-(134), p. 36

import Mathlib
import Definitions.hex_aa.hex_b2.Def_RenyiGapFreeGirth_Realization

open Matrix MeasureTheory
open scoped ComplexOrder

namespace RenyiGapFreeGirth

/-!
# Spherical averages, the parameters (108), the penalties and filters, the explicit channels

arXiv:2610.06533v1, Section 3.6 (spherical measures), pp. 11-12; Section 3.7 (Chebyshev
polynomials), p. 12; Section 6.1, Eqs. (108), (113), pp. 28-29; Sections 6.2-6.4, Eqs. (114),
(121), (122), (124), pp. 29-32; Section 6.6, Eqs. (128)-(129), p. 34; Section 8, Eqs. (133)-(134),
p. 36.

* `sphereMeasure ι` : the normalized surface measure `σ` on the unit sphere of `ℝ^ι`
  (Mathlib's `Measure.toSphere` of Lebesgue measure, divided by its total mass).
* `sphereAvg f = ∫ f dσ`, entrywise Bochner integral of a matrix-valued function.
* `OffDiag κ` : ordered pairs `(s, t)`, `s ≠ t`; `card = D(D − 1) = d`.
  `adOf x` is the isometry `ℝ^d → A_D`, `A_st = ((x_st + x_ts) + i(x_st − x_ts))/2`
  (`‖adOf x‖_HS = ‖x‖₂`); `σ_d` on the Hilbert–Schmidt unit sphere of `A_D` is the pushforward of
  `sphereMeasure (OffDiag κ)`.
* `zOf y` identifies `ℝ^{D × 2}` with `ℂ^D` (`z_s = y_{s,0} + i y_{s,1}`); `ν_D` on the complex
  unit sphere is the pushforward of `sphereMeasure (κ × Fin 2)`.
* Parameters (108): `Dpar r = 2^{15r}`, `dpar r = D(D−1)`, `thetaPar p₀ = min{p₀, 1/2}`,
  `sPar = max{30r + 16, ⌈(r+16)/θ⌉}`, `deltaPar = 2^{−s}`, `tPar = s + 15r + 3`,
  `hPar = max{⌈(4d + t + 3)/16⌉, 6(D − 1) + t}`, `mPar = 64h`; `Npar = 8r(72m − 7)` (113).
* `R2 = α₂ ∫ T_m(T_A/J_r)² dσ_d(A)`, `α₂ = 2^{4d+3}(9/10)^{2m}`, `J_r² = (K+968)^r − K^r` (121);
  `RInf = α_∞ ∫ (L_z^*L_z/32^r)^m dν_D(z)`, `α_∞ = 2^{6(D−1)}(2048/2079)^m` (122);
  `Rmain = R2 + RInf`, `Fmain = (Iₙ + R)^{−1/2}` (124); `PhiMain p₀ r = Φ_{r,p₀} = Φ_F` (2).
* (128)-(129): `D_* = 256`, `d_* = 256·255`, `m_* = 3(4d_* + 53)`, `δ_* = 2^{−40}`,
  `C_* = √(103/2)`, `J_* = √50`, `α_* = 2^{4d_*+3}(8/9)^{2m_*}`,
  `Rstar = α_* ∫ T_{m_*}(T_{*,A}/J_*)² dσ_{d_*}(A)`, `Fstar = (I + R_*)^{−1/2}`, `PhiStar = Φ_*`.
* Section 8: `rOf g = ⌈2g⌉`, `ellOf g = ⌈(5/4)(6 + g/log 2)⌉`, `mSG` (134), `BinSG`, `BinOurs`
  (133).

The filter `F` is computed as a complex matrix; Proposition 6.3 asserts it is real, and the channel
uses its real part `F.map Complex.re` in the real-filter form (2).
-/

noncomputable section

/-- The normalized surface measure on the unit sphere of `ℝ^ι`. -/
def sphereMeasure (ι : Type*) [Fintype ι] :
    Measure (Metric.sphere (0 : EuclideanSpace ℝ ι) 1) :=
  ((volume : Measure (EuclideanSpace ℝ ι)).toSphere Set.univ)⁻¹ •
    (volume : Measure (EuclideanSpace ℝ ι)).toSphere

/-- The spherical average `∫ f dσ` of a matrix-valued function, entrywise. -/
def sphereAvg {ι : Type*} [Fintype ι] {n : Type*}
    (f : EuclideanSpace ℝ ι → Matrix n n ℂ) : Matrix n n ℂ :=
  Matrix.of fun i j => ∫ x, f (x : EuclideanSpace ℝ ι) i j ∂(sphereMeasure ι)

/-- Ordered off-diagonal pairs `(s, t)`, `s ≠ t`. -/
def OffDiag (κ : Type*) : Type _ := {p : κ × κ // p.1 ≠ p.2}

instance {κ : Type*} [Fintype κ] [DecidableEq κ] : Fintype (OffDiag κ) := by
  unfold OffDiag; infer_instance

/-- The linear isometry `ℝ^d ≅ A_D`, `A_st = ((x_st + x_ts) + i (x_st − x_ts))/2`. -/
def adOf {κ : Type*} [DecidableEq κ] (x : EuclideanSpace ℝ (OffDiag κ)) : Matrix κ κ ℂ :=
  fun s t =>
    if h : s ≠ t then
      (((x.ofLp ⟨(s, t), h⟩ + x.ofLp ⟨(t, s), Ne.symm h⟩ : ℝ) : ℂ) +
        Complex.I * ((x.ofLp ⟨(s, t), h⟩ - x.ofLp ⟨(t, s), Ne.symm h⟩ : ℝ) : ℂ)) / 2
    else 0

/-- The isometry `ℝ^{D×2} ≅ ℂ^D`, `z_s = y_{s,0} + i y_{s,1}`. -/
def zOf {κ : Type*} (y : EuclideanSpace ℝ (κ × Fin 2)) : κ → ℂ :=
  fun s => (y.ofLp (s, 0) : ℂ) + Complex.I * (y.ofLp (s, 1) : ℂ)

/-- `D = 2^{15r}` (108). -/
def Dpar (r : ℕ) : ℕ := 2 ^ (15 * r)

/-- `d = D(D − 1)` (108). -/
def dpar (r : ℕ) : ℕ := Dpar r * (Dpar r - 1)

/-- `θ = min{p₀, 1/2}` (108). -/
def thetaPar (p0 : ℝ) : ℝ := min p0 (1 / 2)

/-- `s = max{30r + 16, ⌈(r + 16)/θ⌉}` (108). -/
def sPar (p0 : ℝ) (r : ℕ) : ℕ := max (30 * r + 16) ⌈((r : ℝ) + 16) / thetaPar p0⌉₊

/-- `δ = 2^{−s}` (108). -/
def deltaPar (p0 : ℝ) (r : ℕ) : ℝ := ((2 : ℝ) ^ sPar p0 r)⁻¹

/-- `t = s + 15r + 3` (108). -/
def tPar (p0 : ℝ) (r : ℕ) : ℕ := sPar p0 r + 15 * r + 3

/-- `h = max{⌈(4d + t + 3)/16⌉, 6(D − 1) + t}` (108). -/
def hPar (p0 : ℝ) (r : ℕ) : ℕ :=
  max ⌈(((4 * dpar r + tPar p0 r + 3 : ℕ) : ℝ) / 16)⌉₊ (6 * (Dpar r - 1) + tPar p0 r)

/-- `m = 64h` (108). -/
def mPar (p0 : ℝ) (r : ℕ) : ℕ := 64 * hPar p0 r

/-- `N(r, p₀) = 8r(72m − 7)` (113). -/
def Npar (p0 : ℝ) (r : ℕ) : ℕ := 8 * r * (72 * mPar p0 r - 7)

/-- `J_r = √((K + 968)^r − K^r)` (111), (121). -/
def Jr (r : ℕ) : ℝ := Real.sqrt ((Kmain + 968) ^ r - Kmain ^ r)

/-- `α₂ = 2^{4d+3} (9/10)^{2m}` (121). -/
def alpha2 (p0 : ℝ) (r : ℕ) : ℝ := 2 ^ (4 * dpar r + 3) * (9 / 10) ^ (2 * mPar p0 r)

/-- `α_∞ = 2^{6(D−1)} (2048/2079)^m` (122). -/
def alphaInf (p0 : ℝ) (r : ℕ) : ℝ := 2 ^ (6 * (Dpar r - 1)) * (2048 / 2079) ^ mPar p0 r

/-- The branch matrices (104) at the parameters (108). -/
def Wpar (p0 : ℝ) (r : ℕ) : Br 2048 8 r → Matrix (InMain (mPar p0 r) r) (InMain (mPar p0 r) r) ℝ :=
  WMain (mPar p0 r) r

/-- The real spherical Chebyshev penalty `R₂ = α₂ ∫ T_m(T_A/J_r)² dσ_d(A)` (121). -/
def R2 (p0 : ℝ) (r : ℕ) : Matrix (InMain (mPar p0 r) r) (InMain (mPar p0 r) r) ℂ :=
  (alpha2 p0 r : ℂ) • sphereAvg (ι := OffDiag (Br 2048 8 r)) fun x =>
    (Polynomial.aeval (((Jr r : ℂ))⁻¹ • testT (Wpar p0 r) (adOf x))
      (Polynomial.Chebyshev.T ℂ (mPar p0 r : ℤ))) ^ 2

/-- The complex spherical Gram penalty `R_∞ = α_∞ ∫ (L_z^*L_z/32^r)^m dν_D(z)` (122). -/
def RInf (p0 : ℝ) (r : ℕ) : Matrix (InMain (mPar p0 r) r) (InMain (mPar p0 r) r) ℂ :=
  (alphaInf p0 r : ℂ) • sphereAvg (ι := Br 2048 8 r × Fin 2) fun y =>
    ((((32 : ℂ) ^ r)⁻¹ • ((testL (Wpar p0 r) (zOf y))ᴴ * testL (Wpar p0 r) (zOf y))) ^ mPar p0 r)

/-- `R = R₂ + R_∞` (124). -/
def Rmain (p0 : ℝ) (r : ℕ) : Matrix (InMain (mPar p0 r) r) (InMain (mPar p0 r) r) ℂ :=
  R2 p0 r + RInf p0 r

/-- The filter `F = (Iₙ + R)^{−1/2}` (124). -/
def Fmain (p0 : ℝ) (r : ℕ) : Matrix (InMain (mPar p0 r) r) (InMain (mPar p0 r) r) ℂ :=
  cfc (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) (1 + Rmain p0 r)

/-- The channel `Φ_{r,p₀} = Φ_F` of Theorem 2.1: form (2) with branches (104), parameters (108)
and filter (124). -/
def PhiMain (p0 : ℝ) (r : ℕ) :
    Matrix (InMain (mPar p0 r) r) (InMain (mPar p0 r) r) ℂ → Matrix (Br 2048 8 r) (Br 2048 8 r) ℂ :=
  chanForm (Wpar p0 r) ((Fmain p0 r).map Complex.re)

/-- `D_* = 256` (128). -/
def Dstar : ℕ := 256

/-- `d_* = 256 · 255 = 65280` (128). -/
def dstar : ℕ := 256 * 255

/-- `m_* = 3(4d_* + 53) = 783519` (128). -/
def mstar : ℕ := 3 * (4 * dstar + 53)

/-- `δ_* = 2^{−40}` (128). -/
def deltaStar : ℝ := ((2 : ℝ) ^ 40)⁻¹

/-- `C_* = √(103/2)` (128). -/
def Cstar : ℝ := Real.sqrt (103 / 2)

/-- `J_* = √50` (128). -/
def Jstar : ℝ := Real.sqrt 50

/-- `α_* = 2^{4d_*+3} (8/9)^{2m_*}` (129). -/
def alphaStar : ℝ := 2 ^ (4 * dstar + 3) * (8 / 9) ^ (2 * mstar)

/-- `R_* = α_* ∫ T_{m_*}(T_{*,A}/J_*)² dσ_{d_*}(A)` (129), `T_{*,A} = ∑_{s≠t} A_st W̃_s^* W̃_t`. -/
def Rstar : Matrix (InVN mstar) (InVN mstar) ℂ :=
  (alphaStar : ℂ) • sphereAvg (ι := OffDiag (Br 64 2 1)) fun x =>
    (Polynomial.aeval (((Jstar : ℂ))⁻¹ • testT (WVN mstar) (adOf x))
      (Polynomial.Chebyshev.T ℂ (mstar : ℤ))) ^ 2

/-- `F_* = (I + R_*)^{−1/2}` (129). -/
def Fstar : Matrix (InVN mstar) (InVN mstar) ℂ :=
  cfc (fun x : ℝ => x ^ (-(1 / 2 : ℝ))) (1 + Rstar)

/-- `Φ_* = Φ_{F_*}` (2) with branches (105) at `m = m_*`. -/
def PhiStar : Matrix (InVN mstar) (InVN mstar) ℂ → Matrix (Br 64 2 1) (Br 64 2 1) ℂ :=
  chanForm (WVN mstar) (Fstar.map Complex.re)

/-- `r = ⌈2g⌉` (Theorem 2.1, Section 8). -/
def rOf (g : ℝ) : ℕ := ⌈2 * g⌉₊

/-- `ℓ = ⌈(5/4)(6 + g/log 2)⌉` (Section 8). -/
def ellOf (g : ℝ) : ℕ := ⌈(5 / 4) * (6 + g / Real.log 2)⌉₊

/-- `m_SG = 4 + ⌈max{(ℓ + 7)/θ, 17ℓ + 7}⌉ + (17ℓ + 5) 2^{34ℓ−1}` (134). -/
def mSG (g p0 : ℝ) : ℕ :=
  4 + ⌈max (((ellOf g : ℝ) + 7) / thetaPar p0) (17 * (ellOf g : ℝ) + 7)⌉₊ +
    (17 * ellOf g + 5) * 2 ^ (34 * ellOf g - 1)

/-- `B_in^SG = ⌈16ℓ(336 m_SG − 2 + log₂ 3)⌉` (133). -/
def BinSG (g p0 : ℝ) : ℕ :=
  ⌈16 * (ellOf g : ℝ) * (336 * (mSG g p0 : ℝ) - 2 + Real.logb 2 3)⌉₊

/-- `B_out^SG = 17ℓ` (133). -/
def BoutSG (g : ℝ) : ℕ := 17 * ellOf g

/-- `B_in^ours = N(r, p₀)` with `r = ⌈2g⌉` (133). -/
def BinOurs (g p0 : ℝ) : ℕ := Npar p0 (rOf g)

/-- `B_out^ours = 15r` (133). -/
def BoutOurs (g : ℝ) : ℕ := 15 * rOf g

end

end RenyiGapFreeGirth


