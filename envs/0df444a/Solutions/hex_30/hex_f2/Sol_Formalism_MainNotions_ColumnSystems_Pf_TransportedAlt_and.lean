-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.TransportedAlt.and
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T07:33:42.994506+00:00
-- url     : https://prove2.me/submissions/295d0ed2-edfe-4d4a-93b7-01f8bc987c68

import Definitions.hex_85.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSystems
import Definitions.hex_d3.hex_9f.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_Transported

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G
namespace Formalism.MainNotions.ColumnSystems.Pf
namespace TransportedAlt
theorem _root_.solution {P P' : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop} (h : TransportedAlt P) (h' : TransportedAlt P') :
    TransportedAlt fun C0 CYb Cde Ck CD Cb CE1 CE2 Cm Cc =>
      P C0 CYb Cde Ck CD Cb CE1 CE2 Cm Cc ∧ P' C0 CYb Cde Ck CD Cb CE1 CE2 Cm Cc := by
  intro Cc hCc
  obtain ⟨T0, hT0, h0⟩ := h Cc hCc
  obtain ⟨T0', -, h0'⟩ := h' Cc hCc
  refine ⟨max T0 T0', lt_max_of_lt_left hT0, fun C0 hC0 => ?_⟩
  obtain ⟨T1, hT1, h1⟩ := h0 C0 ((le_max_left _ _).trans hC0)
  obtain ⟨T1', -, h1'⟩ := h0' C0 ((le_max_right _ _).trans hC0)
  refine ⟨max T1 T1', lt_max_of_lt_left hT1, fun CE1 CE2 Cm a1 a2 a3 => ?_⟩
  obtain ⟨T2, hT2, h2⟩ := h1 CE1 CE2 Cm ((le_max_left _ _).trans a1) ((le_max_left _ _).trans a2)
    ((le_max_left _ _).trans a3)
  obtain ⟨T2', -, h2'⟩ := h1' CE1 CE2 Cm ((le_max_right _ _).trans a1) ((le_max_right _ _).trans a2)
    ((le_max_right _ _).trans a3)
  refine ⟨max T2 T2', lt_max_of_lt_left hT2, fun CYb Cde Ck CD Cb b1 b2 b3 b4 b5 => ⟨?_, ?_⟩⟩
  · exact h2 CYb Cde Ck CD Cb ((le_max_left _ _).trans b1) ((le_max_left _ _).trans b2)
      ((le_max_left _ _).trans b3) ((le_max_left _ _).trans b4) ((le_max_left _ _).trans b5)
  · exact h2' CYb Cde Ck CD Cb ((le_max_right _ _).trans b1) ((le_max_right _ _).trans b2)
      ((le_max_right _ _).trans b3) ((le_max_right _ _).trans b4) ((le_max_right _ _).trans b5)
end TransportedAlt
end Formalism.MainNotions.ColumnSystems.Pf
