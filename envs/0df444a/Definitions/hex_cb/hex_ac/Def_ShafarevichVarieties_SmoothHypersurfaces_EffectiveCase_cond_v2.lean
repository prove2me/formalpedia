-- Prove2me | Definitions.hex_cb.hex_ac.Def_ShafarevichVarieties_SmoothHypersurfaces_EffectiveCase_cond_v2
-- name    : ShafarevichVarieties_SmoothHypersurfaces_EffectiveCase_cond_v2
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-12-08T11:39:09.966477+00:00
-- url     : https://prove2.me/theorems/cbac8c1d-b49c-5ca6-ba49-c49d212f8d56
-- title:
--   Conductor like size of a set of places
-- statement:
--   The real number $1$ plus the sum of log norms of places in a finite set plus the log of the absolute discriminant.
-- source:
--   alpo.ge/statements_only, ShafarevichVarieties.lean:46

import Mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3
namespace ShafarevichVarieties
noncomputable section
open MvPolynomial NumberField IsDedekindDomain Module
namespace SmoothHypersurfaces.EffectiveCase

def cond {K : Type} [Field K] [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K))) : ℝ :=
  1 + ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal) + Real.log |(discr K : ℝ)|


