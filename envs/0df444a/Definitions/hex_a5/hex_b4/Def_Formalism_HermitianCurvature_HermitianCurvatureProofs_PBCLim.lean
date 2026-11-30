-- Prove2me | Definitions.hex_a5.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBCLim
-- name    : Formalism_HermitianCurvature_HermitianCurvatureProofs_PBCLim
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T20:19:47.943622+00:00
-- url     : https://prove2.me/theorems/a5b4b072-b1b2-555c-bbe7-eef6ecdf71ea
-- title:
--   PBCLim
-- statement:
--   Definitions and structural lemmas for PBCLim, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/PBCLim.lean

import Definitions.hex_42.hex_6c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBCMean
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace Formalism.FourierDecayAlt.P.PBC
open Formalism.FourierDecayAlt Finset Filter Topology MeasureTheory
open scoped ComplexConjugate ComplexOrder
noncomputable section
open Classical
variable {H : Type} {f : ℕ}
def Hh (Y : Finset H) (κ : H → H → ℂ) (hat : Fin f → ℂ → H → H → ℂ) (σ : crystallineComparison.V f) : ℂ :=
  ∑ h ∈ Y, ∑ h' ∈ Y, κ h h' * ∏ v, hat v (σ v) h h'
section mean
variable (Λ : AddSubgroup (crystallineComparison.V f)) (LIM : (Λ → ℂ) → ℂ)
end mean
end
end Formalism.FourierDecayAlt.P.PBC


