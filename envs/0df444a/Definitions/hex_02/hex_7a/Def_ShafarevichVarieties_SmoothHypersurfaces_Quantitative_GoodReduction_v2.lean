-- Prove2me | Definitions.hex_02.hex_7a.Def_ShafarevichVarieties_SmoothHypersurfaces_Quantitative_GoodReduction_v2
-- name    : ShafarevichVarieties_SmoothHypersurfaces_Quantitative_GoodReduction_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:41:29.201577+00:00
-- url     : https://prove2.me/theorems/027af605-d57d-5e8d-8008-8be02428f668
-- title:
--   Good reduction of a form at a place
-- statement:
--   A predicate that after scaling by a unit and a linear change of variables, the polynomial has coefficients in the valuation ring at the place and is smooth there.
-- source:
--   alpo.ge/statements_only, ShafarevichVarieties.lean:31

import Mathlib
import Definitions.hex_0b.hex_c4.Def_ShafarevichVarieties_SmoothHypersurfaces_IsSmoothForm_v2
import Definitions.hex_68.hex_90.Def_ShafarevichVarieties_SmoothHypersurfaces_subst_v2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace ShafarevichVarieties
noncomputable section
open MvPolynomial NumberField IsDedekindDomain
namespace SmoothHypersurfaces.Quantitative

def GoodReduction {n : ℕ} {K : Type} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))
    (F : MvPolynomial (Fin n) K) : Prop := ∃ (a : Kˣ) (g : GL (Fin n) K)
  (F₀ : MvPolynomial (Fin n) (v.valuation K).valuationSubring),
    map (v.valuation K).valuationSubring.subtype F₀ = C (a : K) * subst g.val F ∧ IsSmoothForm F₀


