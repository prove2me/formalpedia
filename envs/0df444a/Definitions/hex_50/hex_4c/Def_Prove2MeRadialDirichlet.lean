-- Prove2me | Definitions.hex_50.hex_4c.Def_Prove2MeRadialDirichlet
-- name    : Prove2MeRadialDirichlet
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T07:37:50.034538+00:00
-- url     : https://prove2.me/theorems/504ce85f-009a-5816-9898-02ebbfc87dd2
-- title:
--   Roos–Seiringer radial Dirichlet kernel positivity — definitions
-- statement:
--   The normalized radial kernel uses an arccoth-weighted sine-square integral over k>1 and the sine and cosine integrals from zero to twice the radius.
-- source:
--   Barbara Roos and Robert Seiringer, BCS Critical Temperature on Half-Spaces, §5 after Lemma 5.1, https://arxiv.org/pdf/2306.05824v4

import Mathlib

namespace Prove2MeRadialDirichlet

noncomputable def arccoth (k : ℝ) : ℝ := Real.log ((k+1)/(k-1))/2

noncomputable def J (x : ℝ) : ℝ :=
  ∫ k in Set.Ioi (1 : ℝ), (Real.sin (x*k))^2 / k * arccoth k

noncomputable def Si (y : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..y, Real.sin t / t

noncomputable def Cin (y : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..y, (1-Real.cos t) / t

noncomputable def radialKernel (x : ℝ) : ℝ :=
  4*J x/(Real.pi*x) - 2*(Real.sin x)^2/(Real.pi*x) -
    2*(Real.sin x)^2/x^2 + 4*Real.sin x/(Real.pi*x^2) *
      (Real.sin x*Si (2*x) - Real.cos x*Cin (2*x))

end Prove2MeRadialDirichlet


