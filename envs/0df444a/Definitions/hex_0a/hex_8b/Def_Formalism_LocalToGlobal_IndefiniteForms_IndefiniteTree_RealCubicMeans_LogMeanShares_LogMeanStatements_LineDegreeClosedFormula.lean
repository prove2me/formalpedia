-- Prove2me | Definitions.hex_0a.hex_8b.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LogMeanShares_LogMeanStatements_LineDegreeClosedFormula
-- name    : Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LogMeanShares_LogMeanStatements_LineDegreeClosedFormula
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T09:48:30.826397+00:00
-- url     : https://prove2.me/theorems/0a8b74be-0939-427d-87c3-bb97341acaec
-- title:
--   Line Degree Closed Formula
-- statement:
--   Definitions and structural lemmas for Line Degree Closed Formula, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteForms/IndefiniteTree/RealCubicMeans/LogMeanShares/LogMeanStatements/LineDegreeClosedFormula.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
namespace Formalism.NormVectorIdentities.Items
variable (K : Type) [Field K] [NumberField K]
def degLineS (nFin : HeightOneSpectrum (𝓞 K) → ℝ) (nInf : (K →+* ℂ) → ℝ) : ℝ :=
  -((∑ᶠ la, Real.log (nFin la)) + ∑ σ : K →+* ℂ, Real.log (nInf σ)) / (Module.finrank ℚ K : ℝ)
def LineDegreeClosedFormula (nFin : HeightOneSpectrum (𝓞 K) → ℝ) (nInf : (K →+* ℂ) → ℝ) (corr : ℝ) (p q : ℕ) (logOm dK rd : ℝ) :
    Prop :=
  degLineS K nFin nInf + corr = -(((p : ℝ) - q) / 2 * logOm + (q : ℝ) * (2 * Real.log (Real.sqrt dK) - Real.log rd))
end Formalism.NormVectorIdentities.Items


