-- Prove2me | solution 1 for GlobalTheory.DegVol.TopLayer.IsBlock.anti
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T00:32:43.308217+00:00
-- url     : https://prove2.me/submissions/5ec30e3c-e7bc-41db-96d3-56f50a8c7e88

import Mathlib
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_d9.hex_95.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsFundOne
import Definitions.hex_90.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairNormalFormGeometrySummary
import Definitions.hex_38.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairCommonUnipotentStabiliserSummary
import Definitions.hex_8b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormalFormFlagLatticesNearUnderStabiliser
import Definitions.hex_d1.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CoordOfMemXa
import Definitions.hex_a0.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsBlockOfFrame

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp GlobalTheory.DegVol
open scoped Pointwise ENNReal Classical
open GlobalTheory GlobalTheory.DegVol GlobalTheory.DegVol.TopLayer
open Formalism.HermitianLatticeCounting.P GlobalTheory.DegCnt.NFGeom GlobalTheory.DegCnt.PosJ
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  {H : HermSpace K V} {r : ℕ} (N : NF H r)
variable {N}
namespace GlobalTheory.DegVol.TopLayer
namespace IsBlock
theorem _root_.solution {β : Fin r → ℕ} (h : IsBlock N β) {a b a' b' : Fin r} (h1 : pr N a b ≠ 0) (h2 : pr N a' b' ≠ 0)
    (hβ : β a = β a') (ha : a < a') : b' < b := by
  obtain ⟨_, _, h3, h4⟩ := h
  have hbb : β b = β b' := (h3 a b h1).symm.trans (hβ.trans (h3 a' b' h2))
  rcases lt_trichotomy b b' with hlt | heq | hgt
  · exact absurd (((h4 a b a' b' h1 h2 hbb).2 hlt).trans ha) (lt_irrefl _)
  · subst heq
    exact absurd ((h4 a b a' b h1 h2 hbb).1 rfl) (ne_of_lt ha)
  · exact hgt
end IsBlock
end GlobalTheory.DegVol.TopLayer
