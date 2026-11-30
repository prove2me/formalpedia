-- Prove2me | solution 1 for GlobalTheory.CellAmp.Model.gap_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:53:05.346649+00:00
-- url     : https://prove2.me/submissions/8fa8cf21-46c2-4a1d-ba11-99672d8ff8ab

import Mathlib
import Definitions.hex_c2.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_OnePlaceKF
import Definitions.hex_35.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellDecomposition
import Definitions.hex_da.hex_5e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SettingConstruction
import Definitions.hex_b7.hex_e1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_CellDataExists

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.CellAmp GlobalTheory.CellAmp.Model
open Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S
namespace GlobalTheory.CellAmp.Model
theorem _root_.solution (k r : ℕ) (hk : 1 ≤ k) : ∃ h : ℝ, Formalism.FourierDecayAlt.ThreeDimData.GapOK k r h ∧ GapCell k r h := by
  have hs : 0 < 8 * Real.sqrt (2 * ((r : ℝ) + 1)) := by positivity
  have ht : Filter.Tendsto (fun h : ℝ => Formalism.FourierDecayAlt.ThreeDimData.aOf r h) Filter.atTop Filter.atTop :=
    Filter.tendsto_id.atTop_div_const hs
  obtain ⟨h, h1, h2, h3, h4⟩ := ((Filter.eventually_ge_atTop (120 * ((2 * r + k + 1 : ℕ) : ℝ) ^ 3)).and
    ((ht.eventually_ge_atTop _).and ((ht.eventually_ge_atTop _).and (ht.eventually_ge_atTop _)))).exists
  exact ⟨h, ⟨hk, h1, h2, h3⟩, h4⟩
end GlobalTheory.CellAmp.Model
