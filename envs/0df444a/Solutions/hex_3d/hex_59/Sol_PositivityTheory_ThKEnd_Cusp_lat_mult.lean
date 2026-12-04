-- Prove2me | solution 1 for PositivityTheory.ThKEnd.Cusp.lat_mult
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T12:51:11.18598+00:00
-- url     : https://prove2.me/submissions/54f641ee-845d-45d2-8789-a90599778669

import Definitions.hex_7c.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsGenericOfIsLocComp
import Definitions.hex_b6.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ColumnWhittakerTransformKeepsLaterLaw
import Definitions.hex_47.hex_92.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_SignatureSplitting_RightOfFd
import Definitions.hex_1e.hex_2c.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_AvgEqOfIsAv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Cusp
open NumberField IsDedekindDomain MeasureTheory Matrix GlobalTheory.CuspRep GlobalTheory.CuspGeneric GlobalTheory.CuspRep.Generic PositivityTheory.ThKEnd.Two
variable {E : Type} [Field E] [NumberField E] {a : ℕ} {ψ : AddChar (Ad E) ℂ}
variable {X : Type} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X] [LocallyCompactSpace X] [SecondCountableTopology X]
  [T2Space X] {Γ : AddSubgroup X}
namespace PositivityTheory.ThKEnd.Cusp
theorem _root_.solution (h : IsCoLat Γ) : Lat Γ.toSubgroup := by
  have := h.1
  haveI : SecondCountableTopology Γ := TopologicalSpace.Subtype.secondCountableTopology _
  have : Countable Γ := TopologicalSpace.separableSpace_iff_countable.1 inferInstance
  obtain ⟨K, a, b⟩ := h.2
  exact ⟨‹Countable Γ›, h.1, K, a, b⟩
end PositivityTheory.ThKEnd.Cusp
