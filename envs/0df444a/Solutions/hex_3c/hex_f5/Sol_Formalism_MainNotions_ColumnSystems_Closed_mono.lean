-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Closed.mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T06:44:31.362082+00:00
-- url     : https://prove2.me/submissions/c08f70ad-10f4-4b9b-93e9-a03a51641d06

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b4.hex_40.Def_Formalism_SharpRestriction_GrowthBounds_ObjSeg
import Definitions.hex_42.hex_c2.Def_Formalism_SharpRestriction_GrowthBounds_ObjBridge
import Definitions.hex_a4.hex_a5.Def_Formalism_SharpRestriction_GrowthBounds_CovariantDegrees
import Definitions.hex_7e.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_StatementOfDegreeAndBound
import Definitions.hex_25.hex_d9.Def_Formalism_SharpRestriction_GrowthBounds_ConclusionA2
import Definitions.hex_85.hex_1a.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSystems

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems
open Formalism.MainNotions.G
namespace Formalism.MainNotions.ColumnSystems
namespace Closed
theorem _root_.solution {P P' : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → ℝ → Prop}
    (hP : ∀ C0 CYb Cde Ck CD Cb CE1 CE2 Cm Ckap Ct Cc Cs, P C0 CYb Cde Ck CD Cb CE1 CE2 Cm Ckap Ct Cc Cs →
      P' C0 CYb Cde Ck CD Cb CE1 CE2 Cm Ckap Ct Cc Cs) (h : Closed P) : Closed P' := by
  intro Cc hCc
  obtain ⟨T0, hT0, h0⟩ := h Cc hCc
  refine ⟨T0, hT0, fun C0 hC0 => ?_⟩
  obtain ⟨T1, hT1, h1⟩ := h0 C0 hC0
  refine ⟨T1, hT1, fun CE1 CE2 Cm a1 a2 a3 => ?_⟩
  obtain ⟨T2, hT2, h2⟩ := h1 CE1 CE2 Cm a1 a2 a3
  refine ⟨T2, hT2, fun CYb Cde Ck CD Cb b1 b2 b3 b4 b5 => ?_⟩
  obtain ⟨Ckap, Ct, Cs, c1, c2, c3, hx⟩ := h2 CYb Cde Ck CD Cb b1 b2 b3 b4 b5
  exact ⟨Ckap, Ct, Cs, c1, c2, c3, hP _ _ _ _ _ _ _ _ _ _ _ _ _ hx⟩
end Closed
end Formalism.MainNotions.ColumnSystems
