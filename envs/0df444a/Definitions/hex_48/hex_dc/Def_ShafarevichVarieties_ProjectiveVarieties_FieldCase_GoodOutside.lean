-- Prove2me | Definitions.hex_48.hex_dc.Def_ShafarevichVarieties_ProjectiveVarieties_FieldCase_GoodOutside
-- name    : ShafarevichVarieties_ProjectiveVarieties_FieldCase_GoodOutside
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:44:13.31457+00:00
-- url     : https://prove2.me/theorems/48dcac29-f836-50f2-a614-8e89f2c9a375
-- title:
--   Good reduction outside a set of places
-- statement:
--   A predicate that at every place outside a finite set, a linear change of variables makes the ideal smooth after restriction to the valuation ring.
-- source:
--   alpo.ge/statements_only, ShafarevichVarieties.lean:160

import Mathlib
import Definitions.hex_d3.hex_9e.Def_ShafarevichVarieties_ProjectiveVarieties_FieldCase_Smooth
import Definitions.hex_67.hex_ce.Def_ShafarevichVarieties_ProjectiveVarieties_move
import Definitions.hex_02.hex_7a.Def_ShafarevichVarieties_SmoothHypersurfaces_Quantitative_GoodReduction_v2

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace ShafarevichVarieties
noncomputable section
open MvPolynomial NumberField IsDedekindDomain Module
namespace ProjectiveVarieties.FieldCase
variable {N : ℕ}

def GoodOutside {K : Type} [Field K] [NumberField K] (n : ℕ) (S : Finset (HeightOneSpectrum (𝓞 K)))
    (I : Ideal (MvPolynomial (Fin N) K)) : Prop :=
  ∀ v ∉ S, ∃ g : GL (Fin N) K, Smooth n ((move g I).comap (map (v.valuation K).valuationSubring.subtype))


