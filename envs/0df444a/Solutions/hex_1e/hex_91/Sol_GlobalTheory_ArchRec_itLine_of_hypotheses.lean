-- Prove2me | solution 1 for GlobalTheory.ArchRec.itLine_of_hypotheses
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T02:30:11.02463+00:00
-- url     : https://prove2.me/submissions/c7c59565-9d05-4f17-bd39-862413b2abcf

import Mathlib
import Definitions.hex_e8.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_L2UnitaryRepresentationData
import Definitions.hex_eb.hex_59.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RealThetaIntertwinersProportionalOfDiscreteSerieStatement
import Definitions.hex_56.hex_53.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RealThetaIntertwinersProportionalOfHarishChandra
import Theorems.hex_69.hex_0c.Thm_GlobalTheory_T_realThetaIntertwiners_proportional_of_discreteSeries


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ArchRec
namespace GlobalTheory.ArchRec
theorem _root_.solution :
    GlobalTheory.Published.DiscreteSeriesCover → GlobalTheory.Published.HarishChandraModules → ∀ D : D7, GlobalTheory.Chain.ItLine D :=
  GlobalTheory.T.realThetaIntertwiners_proportional_of_discreteSeries
end GlobalTheory.ArchRec
