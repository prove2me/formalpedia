-- Prove2me | solution 1 for Formalism.L2.Fam.DivCQ.xiRamFin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T18:10:27.781233+00:00
-- url     : https://prove2.me/submissions/b36ece73-5643-445a-a9bb-88d7dedb113b

import Definitions.hex_6b.hex_1b.Def_Formalism_LocalToGlobal_UnitaryNorms_CharDiv
import Definitions.hex_70.hex_16.Def_Formalism_LocalToGlobal_UnitaryNorms_UnrAEPf
import Definitions.hex_29.hex_8e.Def_Formalism_LocalToGlobal_NumberFieldFamilies_RamifiedPrimesTrivialTuple
import Theorems.hex_4c.hex_3b.Thm_Formalism_L2_Fam_DivCQ_xiRamFin_of
import Theorems.hex_5a.hex_dc.Thm_Formalism_L2_Fam_DivCQ_xiRamFinE

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.Fam Formalism.L2.Fam.DivCQ
open Formalism.BasicNotions Formalism.L2.Host
variable {D : D7} {C : CharFrame D} {nch : NChoice D}
namespace Formalism.L2.Fam.DivCQ
theorem _root_.solution (Tp : TupTied D C nch) : XiRamFin Tp := xiRamFin_of Tp (xiRamFinE Tp)
end Formalism.L2.Fam.DivCQ
