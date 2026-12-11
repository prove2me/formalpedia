-- Prove2me | solution 1 for GlobalTheory.CoefDuty.OPinModel.labFixed_withLoc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-10T20:58:05.399489+00:00
-- url     : https://prove2.me/submissions/34700eb6-cf6a-4998-aacb-dbe8cc9e04e5

import Mathlib
import Definitions.hex_53.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_OExt
import Definitions.hex_0f.hex_56.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabFixedOfTypesTrue

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CoefDuty GlobalTheory.CoefDuty.OPinModel
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2 Formalism.L2.Host GlobalTheory.Mem GlobalTheory.Mem.Top GlobalTheory.Mem.Top.Bl GlobalTheory.HeightCounting GlobalTheory.Mem.Col2
namespace GlobalTheory.CoefDuty.OPinModel
theorem _root_.solution {D : D7} (L : LocAll (lay0 D)) : LabFixed (withLoc L) ↔ LabFixed D := Iff.rfl
end GlobalTheory.CoefDuty.OPinModel
