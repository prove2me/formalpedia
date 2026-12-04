-- Prove2me | solution 1 for GlobalTheory.Fc.familyClassWithFurtherProperties_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T14:35:08.964638+00:00
-- url     : https://prove2.me/submissions/02fa61a9-28a2-4ae1-8f0b-b8bda8302f54

import Mathlib
import Definitions.hex_86.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RationalRootsDef
import Definitions.hex_30.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_FamilyClassSevenDutiesAndStableLattices
import Definitions.hex_26.hex_05.Def_Formalism_SharpRestriction_SmoothDesignExistence_DGamSmooth
import Definitions.hex_87.hex_10.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_Scales
import Definitions.hex_aa.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ValidForConstructedPointClassesEventuallyWorking

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Fc
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Top
namespace GlobalTheory.Fc
theorem _root_.solution {QO QO' : ∀ D : D7, Obj D → Prop} (h : ∀ D O, QO D O → QO' D O) {eps : ℝ} (Fm : FamP eps)
    (hc : DQ.cls7 QO Fm) : DQ.cls7 QO' Fm :=
  ⟨fun x hx i => let t := hc.1 x hx i
    ⟨⟨⟨⟨⟨h _ _ t.1.1.1.1.1, t.1.1.1.1.2⟩, t.1.1.1.2⟩, t.1.1.2⟩, t.1.2⟩, t.2⟩, hc.2⟩
end GlobalTheory.Fc
