-- Prove2me | solution 1 for GlobalTheory.Fc.copies_frozen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T03:35:01.006611+00:00
-- url     : https://prove2.me/submissions/e3286686-0960-42af-ad5b-c28e1a180a00

import Mathlib
import Definitions.hex_09.hex_06.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_CountsIrreducibilityConstants
import Definitions.hex_c8.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_WorkingClassesFrozen
import Definitions.hex_ab.hex_03.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_DutySevenLibrary
import Definitions.hex_fd.hex_67.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_WorkingFamClassCopiesEqFrozen
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_63.hex_13.Thm_GlobalTheory_EX_DQ_duty_seven_library
import Theorems.hex_5c.hex_46.Thm_GlobalTheory_Fc_working_classes_frozen


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Pk Formalism.MainNotions.Lnk Formalism.MainNotions.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory Formalism.MainNotions.RT GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Fc
open GlobalTheory GlobalTheory.Fc
namespace GlobalTheory.Fc
theorem _root_.solution : (∀ (𝒜 : FamClass) (eps : ℝ) (Fm : FamP eps), (GlobalTheory.Cp.D3 3 𝒜 Fm ↔ W3 𝒜 Fm) ∧
    (Formalism.MainNotions.WithTw (Formalism.MainNotions.WithSm (GlobalTheory.Cp.WithChN 𝒜)) Fm ↔ W1 𝒜 Fm)) ∧
    ∀ (eps : ℝ) (Fm : FamP eps), DQ.Duty7 Fm → GlobalTheory.Cp.Duty Fm := by
  refine ⟨fun 𝒜 eps Fm => ⟨(working_classes_frozen.1 𝒜 eps Fm).2, (working_classes_frozen.1 𝒜 eps Fm).1⟩, fun eps Fm h => ?_⟩
  obtain ⟨a, b, c, d, e, f, g⟩ := GlobalTheory.EX.DQ.duty_seven_library eps Fm h
  refine ⟨a, b, c, d, e, f, ?_⟩
  obtain ⟨x0, hx0⟩ := g
  exact ⟨x0, fun x hx hx1 i => hx0 x hx hx1 i⟩
end GlobalTheory.Fc
