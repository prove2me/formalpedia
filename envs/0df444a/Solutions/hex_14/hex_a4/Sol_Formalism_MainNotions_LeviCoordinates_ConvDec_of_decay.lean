-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.ConvDec_of_decay
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T21:27:37.420169+00:00
-- url     : https://prove2.me/submissions/e446c249-2582-4e49-9528-161c3984ef1c

import Definitions.hex_64.hex_e9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_KernelDiagonalOfAbsoluteConvergence
import Definitions.hex_c3.hex_8b.Def_Formalism_FlagUnipotentLattices_KappaAssemblyOf
import Definitions.hex_48.hex_b7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_KernelDiagonalOfDecayThreshold
import Theorems.hex_9f.hex_8f.Thm_Formalism_MainNotions_LeviCoordinates_rrk_Psi_supp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory NumberField Set TopologicalSpace
open scoped InnerProductSpace ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma
namespace Formalism.MainNotions.LeviCoordinates
theorem _root_.solution (X : CData) {n₀ : ℕ} {A : ℝ} (hX : X.HypB n₀ A) {q₀ : ℕ} {h' : ℝ} (h : ConvDecay X q₀ h') :
    ConvDec X q₀ h' := by
  obtain ⟨M, hM, hb⟩ := h
  exact ⟨M, hM, fun z => ⟨hb z, rrk_Psi_supp X hX.1.2.2.2.2.2.2.1.2.2.2.2.1 z⟩⟩
end Formalism.MainNotions.LeviCoordinates
