-- Prove2me | solution 1 for P2M_GlobalTheory_IwLevel_IwInhab__G_irr_108005bc80af
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T13:11:12.495489+00:00
-- url     : https://prove2.me/submissions/1843ae26-995c-46da-8175-f3e08e3f3c4b

import Mathlib
import Definitions.hex_65.hex_44.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_IwSemistable
import Definitions.hex_b6.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDatumAOne
import Definitions.hex_f7.hex_0b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__IsStrictlySemistableBase_32f3e6770f7c7d97
import Definitions.hex_9d.hex_56.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_IsDivisionOfMOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped NumberField TensorProduct
open GlobalTheory.UPel.HT
open GlobalTheory GlobalTheory.IwLevel GlobalTheory.IwLevel.IwInhab
namespace GlobalTheory.IwLevel.IwInhab
theorem _root_.solution : Irreducible ϖG := Classical.choose_spec (IsDiscreteValuationRing.exists_irreducible RG)
end GlobalTheory.IwLevel.IwInhab
