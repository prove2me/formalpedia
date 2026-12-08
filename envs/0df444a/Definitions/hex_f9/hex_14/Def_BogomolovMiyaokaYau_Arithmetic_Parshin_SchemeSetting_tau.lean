-- Prove2me | Definitions.hex_f9.hex_14.Def_BogomolovMiyaokaYau_Arithmetic_Parshin_SchemeSetting_tau
-- name    : BogomolovMiyaokaYau_Arithmetic_Parshin_SchemeSetting_tau
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:54:42.494094+00:00
-- url     : https://prove2.me/theorems/f9143717-05ba-51de-a0b4-1bb7a65cc18b
-- title:
--   Infimum of node-based bounds
-- statement:
--   The infimum of $2g-2$ and the values of $\rho$ applied to the sum of reciprocal multiplicities of nodes over all models over the local ring.
-- source:
--   alpo.ge/statements_only, BogomolovMiyaokaYau.lean:247

import Mathlib
import Definitions.hex_a5.hex_d6.Def_BogomolovMiyaokaYau_Arithmetic_Parshin_SchemeSetting_nu
import Definitions.hex_0d.hex_0a.Def_BogomolovMiyaokaYau_Arithmetic_Parshin_SchemeSetting_rho
import Definitions.hex_22.hex_8a.Def_BogomolovMiyaokaYau_Arithmetic_SmoothCurve_genus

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

def tau : ℝ := sInf (insert (2 * C.genus - 2 : ℝ) {r | ∃ (𝒳 : Scheme.{0}) (f : 𝒳 ⟶ Spec (.of (Local l)))
  (i : C.X ⟶ 𝒳), IsModel C f i ∧ r = rho C.genus (∑ᶠ q : Node f (IsLocalRing.maximalIdeal _), (1 / q.1.2 : ℝ))})


