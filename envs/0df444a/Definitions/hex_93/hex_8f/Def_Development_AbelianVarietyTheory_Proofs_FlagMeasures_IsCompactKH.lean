-- Prove2me | Definitions.hex_93.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsCompactKH
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsCompactKH
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T11:53:31.017475+00:00
-- url     : https://prove2.me/theorems/938f83b4-ac45-5087-86e9-3d4b9b21a806
-- title:
--   Is Compact KH
-- statement:
--   Definitions and structural lemmas for Is Compact KH, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsCompactKH.lean

import Mathlib
import Definitions.hex_65.hex_23.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusCoefficientMemLp_AmpOrbOfAmpDD
import Definitions.hex_f9.hex_c3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LowestKTypeMultiplicity
import Definitions.hex_1c.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselFrameTranslatedPerpOfIsFrame
import Definitions.hex_eb.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_Admissible
import Definitions.hex_45.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IntegralConjInnerMulInnerOfIsEmptyEquiv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology
noncomputable section
namespace GlobalTheory.KFinAvg
instance borelMat (n : ℕ) : BorelSpace (Matrix (Fin n) (Fin n) ℂ) :=
  inferInstanceAs (BorelSpace (Fin n → Fin n → ℂ))
def IsHaarKH (k r : ℕ) (μ : Measure (Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ)) : Prop :=
  IsProbabilityMeasure μ ∧ μ (GlobalTheory.ThA.KH k r)ᶜ = 0 ∧
    (∀ a ∈ GlobalTheory.ThA.KH k r, μ.map (fun g => a * g) = μ) ∧
    ∀ U : Set (Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ), IsOpen U → 1 ∈ U → 0 < μ U
def peak (n : ℕ) (g : Matrix (Fin n) (Fin n) ℂ) : ℝ := (1 + (Matrix.trace g).re / n) / 2
def peakN {n : ℕ} (μ : Measure (Matrix (Fin n) (Fin n) ℂ)) (m : ℕ) (g : Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  ((peak n g ^ m / ∫ h, peak n h ^ m ∂μ : ℝ) : ℂ)
end GlobalTheory.KFinAvg
namespace GlobalTheory.KFinAvg
open Matrix
end GlobalTheory.KFinAvg


