-- Prove2me | solution 1 for GlobalTheory.GoodDepth.ConjPkg.phiCBd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T18:29:02.711513+00:00
-- url     : https://prove2.me/submissions/b567d8e7-beb4-4276-9098-44f39e879db6

import Mathlib
import Definitions.hex_36.hex_8a.Def_Development_AbelianVarietyTheory_Definitions_Jets_DepthNumbersThresholdEq
import Definitions.hex_09.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_OddLevelBlockBoundAttainedStatement
import Definitions.hex_c4.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_CharacterBlocksAttainBound
import Definitions.hex_0e.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_MonomialBlockSupplyBothTypingsStatement
import Definitions.hex_c6.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ComplexConjFrobeniusDepthContentBoundProof
import Theorems.hex_d1.hex_da.Thm_GlobalTheory_GoodDepth_ConjPkg_of_supplies
import Theorems.hex_fe.hex_7d.Thm_GlobalTheory_CharBlock_chSupply
import Theorems.hex_5a.hex_90.Thm_GlobalTheory_T_monomialBlock_supply_both_typings
import Theorems.hex_ae.hex_04.Thm_GlobalTheory_T_oddLevelBlock_bound_attained


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds Formalism.UnitaryBoundIntegral
open scoped BigOperators
open GlobalTheory GlobalTheory.GoodDepth GlobalTheory.GoodDepth.ConjPkg
namespace GlobalTheory.GoodDepth.ConjPkg
theorem _root_.solution : PhiCBd := of_supplies GlobalTheory.T.oddLevelBlock_bound_attained.2 GlobalTheory.CharBlock.chSupply.2 GlobalTheory.T.monomialBlock_supply_both_typings.2
end GlobalTheory.GoodDepth.ConjPkg
