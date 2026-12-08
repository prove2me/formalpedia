-- Prove2me | Definitions.hex_0d.hex_0a.Def_BogomolovMiyaokaYau_Arithmetic_Parshin_SchemeSetting_rho
-- name    : BogomolovMiyaokaYau_Arithmetic_Parshin_SchemeSetting_rho
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:50:06.517633+00:00
-- url     : https://prove2.me/theorems/0d0ac3f7-97af-5ff6-a091-556733b799cd
-- title:
--   Piecewise bound function of genus
-- statement:
--   A real function of a genus $g$ and a number $s$: it equals $3s$ when $3s \le g-1$, and otherwise $2g-2-(g-1)^2/(3s)$.
-- source:
--   alpo.ge/statements_only, BogomolovMiyaokaYau.lean:245

import Mathlib
import Definitions.hex_c0.hex_78.Def_BogomolovMiyaokaYau_Arithmetic_SmoothCurve_mass

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace BogomolovMiyaokaYau
noncomputable section
namespace Arithmetic.Parshin.SchemeSetting
open CategoryTheory AlgebraicGeometry Module NumberField KaehlerDifferential MeasureTheory SmoothCurve
open scoped ENNReal NNReal TensorProduct
section
variable {F : Type} [Field F] [NumberField F] (C : SmoothCurve F) (l : IsDedekindDomain.HeightOneSpectrum (𝓞 F))

def rho (g : ℕ) (s : ℝ) : ℝ := if 3 * s ≤ g - 1 then 3 * s else 2 * g - 2 - (g - 1) ^ 2 / (3 * s)


