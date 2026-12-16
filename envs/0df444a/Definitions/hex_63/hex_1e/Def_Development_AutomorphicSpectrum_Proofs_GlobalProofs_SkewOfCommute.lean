-- Prove2me | Definitions.hex_63.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_SkewOfCommute
-- name    : Development_AutomorphicSpectrum_Proofs_GlobalProofs_SkewOfCommute
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T07:42:23.710872+00:00
-- url     : https://prove2.me/theorems/631e3fa4-f22d-5e58-95b8-584dce265486
-- title:
--   Skew Of Commute
-- statement:
--   Definitions and structural lemmas for Skew Of Commute, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/SkewOfCommute.lean

import Mathlib
import Definitions.hex_59.hex_09.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HolomorphicDiscreteSeries
import Definitions.hex_d2.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__DiscreteSeriesClassificationIff_9075060b63dba916
import Definitions.hex_c7.hex_42.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_DiscreteSeriesLowestKTypeOfClassification
import Definitions.hex_93.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_DRepCEqDsigC
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.GKModule GlobalTheory.GKLie GlobalTheory.CompanionTheory.GKClosure GlobalTheory.CompanionTheory.Hypotheses₂
open GlobalTheory.SmoothGlob (lieSet)
open scoped InnerProductSpace
noncomputable section
namespace GlobalTheory.CompanionTheory.Hypotheses₂.KStable
variable {n : ℕ} {ε : Fin n → Bool}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
end GlobalTheory.CompanionTheory.Hypotheses₂.KStable
namespace GlobalTheory.CompanionTheory.Hypotheses₂
end GlobalTheory.CompanionTheory.Hypotheses₂
end


