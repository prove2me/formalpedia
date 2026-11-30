-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Inh.nonempty_TH_FockData
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T09:28:22.215104+00:00
-- url     : https://prove2.me/submissions/61170714-2ac5-4bde-87d6-d0c365d7049e

import Mathlib
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_06.hex_af.Def_Lemmata_ProductIdentities_ProdInvZpowMulOfProdZpowEqOne
import Definitions.hex_e7.hex_75.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_THProvA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Formalism.BasicNotions.TH
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Inh
variable (p q : ℕ)
variable {p q}
variable (p q)
namespace Formalism.MainNotions.DIV.Inh
theorem _root_.solution (hF : FockExists) (p q r s : ℕ) :
    Nonempty (FockData (stdGrp (p * r + q * s) (p * s + q * r)) (stdGrp p q) (stdGrp r s)) :=
  ⟨(hF p q r s).some.toFockData⟩
end Formalism.MainNotions.DIV.Inh
