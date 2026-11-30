-- Prove2me | Definitions.hex_30.hex_00.Def_RecGaussColoring_Main_LD_Params
-- name    : RecGaussColoring_Main_LD_Params
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T19:49:39.873446+00:00
-- url     : https://prove2.me/theorems/30006c11-fe3d-4fb4-b709-a7ff3750781c
-- title:
--   Parameters for the explicit cover-composition bound (Lemma 2.5)
-- statement:
--   Auxiliary real-valued parameters used in an explicit, quantitative proof of the cover-composition lemma (Lemma 2.5 of Narang–Tang). All are elementary closed-form functions of real numbers; none of them carries any hypothesis.
--
--   Given $U,\sigma,\xi,c,\varepsilon,B,t,D,W\in\mathbb R$ define
--
--   1. $\bar u(U,\sigma)=\sqrt{U^2+\sigma}$ (`uu`), the inflated norm bound of the inner family;
--   2. $\varsigma(\xi,u)=(\sqrt3-\xi)/u$ (`vs`), the rescaled inner threshold;
--   3. $R(c,\xi)=\tfrac{3(1+c)}{2}+\xi$ (`RR`), the inflated log-cardinality exponent;
--   4. $G(c,\xi,u)=2R-\varsigma^2$ (`GG`);
--   5. $\tau(c,\xi,u)=2R/\varsigma$ (`tau`), so that the union-bound threshold of Lemma 2.4 is $T=\tau t$;
--   6. $K_0(c,\xi,u,\varepsilon)=\sqrt{2RG/\varsigma^2-\varepsilon}$ (`K0`), the quantile scale $\kappa=K_0t$;
--   7. $c_1(c,B)=9(1+c)/(B^2+1)$ (`c1`);
--   8. $\omega(c,B,\sigma,\varepsilon)=\dfrac{3(1+c)\,\varepsilon}{c_1\sigma}+\sqrt{6(1+c)/c_1}\;\sigma$ (`om`);
--   9. $a(\sigma,\xi)=\sqrt\sigma+\sqrt{2\xi}$ (`aa`) and $b(c,\sigma,\xi)=\sqrt{\sigma+(6+4c)\xi}$ (`bb`);
--   10. the threshold loss
--   $$V(c,B,\sigma,\xi,\varepsilon,D,W)=\frac{(\sqrt D+a)(\sqrt W+b)}{1-\omega}$$ (`VV`);
--   11. $K_c(c,B)=2\sqrt{2\pi}\,(3(1+c)+1)(B+1)$ (`Kc`) and $\varepsilon(t)=2\log(K_ct)/t^2$ (`epsF`).
--
--   In the proof of Lemma 2.5 one takes $\xi$ to be the sum of all normalised error terms, $\sigma=\xi^{1/4}$, $D=E-\lambda^2$, $W=U^2-1/(1+c)$; then $V\to\sqrt{DW}$, which is exactly the threshold loss in Lemma 2.5.
--
--   **Formalization Note** The definitions live in namespace `RecGaussColoring.Main.LD`; `Real.sqrt` and `Real.log` use Mathlib's junk values on negative arguments, which never occur where these quantities are used.
-- source:
--   Ijay Narang, Yukai Tang, STOC 2027 submission #295, proof of Lemma 2.5, pp. 8-11 (parameters of (2.4)-(2.10)). https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/295.pdf

import Definitions.hex_ef.hex_7a.Def_RecGaussColoring_Main_Gaussian

noncomputable section

namespace RecGaussColoring.Main.LD

/-- scale `ū = √(U²+σ)` -/
def uu (U σ : ℝ) : ℝ := Real.sqrt (U^2 + σ)
/-- `ς = (√3-ξ)/ū` (so the rescaled threshold is `s = ς t`) -/
def vs (ξ u : ℝ) : ℝ := (Real.sqrt 3 - ξ) / u
/-- `R = 3(1+c)/2 + ξ` -/
def RR (c ξ : ℝ) : ℝ := 3*(1+c)/2 + ξ
/-- `G = 2R - ς²` -/
def GG (c ξ u : ℝ) : ℝ := 2 * RR c ξ - (vs ξ u)^2
/-- `τ = 2R/ς` (so `T = τ t`) -/
def tau (c ξ u : ℝ) : ℝ := 2 * RR c ξ / vs ξ u
/-- `K₀ = √(2RG/ς² - ε)` (so `κ = K₀ t`) -/
def K0 (c ξ u ε : ℝ) : ℝ := Real.sqrt (2 * RR c ξ * GG c ξ u / (vs ξ u)^2 - ε)

/-- `c₁ = 9(1+c)/(B²+1)`, so that `2RG ≥ c₁ σ`. -/
def c1 (c B : ℝ) : ℝ := 9*(1+c)/(B^2+1)
/-- relative loss `ω` of the lower-tail exponent (with `ε` the quantile slack) -/
def om (c B σ ε : ℝ) : ℝ := ε * (3*(1+c)) / (c1 c B * σ) + Real.sqrt (6*(1+c)/c1 c B) * σ
/-- slack `a = √σ + √(2ξ)` attached to `√D` -/
def aa (σ ξ : ℝ) : ℝ := Real.sqrt σ + Real.sqrt (2*ξ)
/-- slack `b = √(σ + (6+4c)ξ)` attached to `√W` -/
def bb (c σ ξ : ℝ) : ℝ := Real.sqrt (σ + (6+4*c)*ξ)
/-- the chosen threshold loss `V` (in units of `t`) -/
def VV (c B σ ξ ε D W : ℝ) : ℝ :=
  (Real.sqrt D + aa σ ξ) * (Real.sqrt W + bb c σ ξ) / (1 - om c B σ ε)

/-- constant with `2√(2π)·T ≤ Kc·t` for the union-bound threshold `T = τ t` -/
def Kc (c B : ℝ) : ℝ := 2 * Real.sqrt (2*Real.pi) * ((3*(1+c)+1)*(B+1))
/-- quantile slack `ε(t) = 2 log(Kc t)/t²` -/
def epsF (c B t : ℝ) : ℝ := 2 * Real.log (Kc c B * t) / t^2

end RecGaussColoring.Main.LD


