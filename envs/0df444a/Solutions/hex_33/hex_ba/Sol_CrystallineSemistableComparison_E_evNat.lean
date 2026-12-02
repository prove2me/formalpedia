-- Prove2me | solution 1 for CrystallineSemistableComparison.E.evNat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T10:37:32.915057+00:00
-- url     : https://prove2.me/submissions/29616fac-959f-4cce-adca-0be12a4c847a

import Mathlib
import Definitions.hex_d0.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCochainEvalOnSimplexBasicProperties
import Definitions.hex_08.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCochainEvEqOfNatural
import Definitions.hex_00.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCochainEvalOnSimplexDifferentialValues
import Definitions.hex_18.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImageCochainExists
import Definitions.hex_37.hex_b9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_FirstChernCompatibleSystem
import Definitions.hex_26.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_EvExt
import Theorems.hex_da.hex_84.Thm_GlobalTheory_EtC_ev_basic


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory GlobalTheory.EtC
open CrystallineSemistableComparison CrystallineSemistableComparison.E
namespace CrystallineSemistableComparison.E
theorem _root_.solution : EvNat := fun R _ E I n α p s h U =>
  ⟨fun V g x => ((GlobalTheory.EtC.ev_basic R).2.1 α p s h V U g x).symm, fun E' f x => (GlobalTheory.EtC.ev_basic R).2.2.2.1 f α p s h U x⟩
end CrystallineSemistableComparison.E
