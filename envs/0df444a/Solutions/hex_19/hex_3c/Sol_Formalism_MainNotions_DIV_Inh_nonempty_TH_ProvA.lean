-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Inh.nonempty_TH_ProvA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T16:23:31.71103+00:00
-- url     : https://prove2.me/submissions/e30e9494-d378-4d9a-8172-0e8d05bea930

import Mathlib
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_06.hex_af.Def_Lemmata_ProductIdentities_ProdInvZpowMulOfProdZpowEqOne
import Definitions.hex_e7.hex_75.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_THProvA
import Theorems.hex_1c.hex_cd.Thm_Formalism_MainNotions_DIV_Inh_nonempty_TH_FockData
import Theorems.hex_eb.hex_ab.Thm_Formalism_MainNotions_DIV_Inh_nonempty_TH_DSRep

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
theorem _root_.solution (hF : FockExists) (hD : DSExists) : Nonempty ProvA :=
  ⟨{ grp := stdGrp
     fock := fun p q r s => (nonempty_TH_FockData hF p q r s).some
     ds := fun p q _ => (nonempty_TH_DSRep hD p q).some }⟩
end Formalism.MainNotions.DIV.Inh
