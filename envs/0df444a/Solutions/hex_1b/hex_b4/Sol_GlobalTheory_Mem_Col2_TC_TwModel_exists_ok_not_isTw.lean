-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.TC.TwModel.exists_ok_not_isTw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-10T11:18:52.135674+00:00
-- url     : https://prove2.me/submissions/73d73682-051d-47bc-8766-364513fe869c

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_e7.hex_93.Def_Formalism_LocalToGlobal_Columns_KOneCharacterTrivialNearOne
import Definitions.hex_16.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ProdAbsNormDivsDvd
import Definitions.hex_78.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsTwIffCanonEq
import Definitions.hex_93.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsOkPins
import Definitions.hex_57.hex_01.Def_Formalism_LocalToGlobal_Columns_ChainTwKer
import Definitions.hex_d6.hex_98.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertAtLeCongN
import Definitions.hex_26.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinAfMemIntUIff
import Definitions.hex_d9.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TwistedLevelExtension
import Theorems.hex_e3.hex_26.Thm_GlobalTheory_Mem_Col2_TC_TwModel_exists_deep

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2
  GlobalTheory.Mem.Col2.TC Matrix
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.TC.TwModel
attribute [local instance] GlobalTheory.Mem.Col2.starE
namespace GlobalTheory.Mem.Col2.TC.TwModel
theorem _root_.solution : ∃ (B : Base) (X : PreX B.toPre) (I : TC B X), I.Ok ∧ I.Deep ∧ ¬ I.IsTw := by
  obtain ⟨B, X, I, -, h, -, hD, hA⟩ := exists_deep
  refine ⟨B, X, I, h, hD, fun ht => ?_⟩
  have e := hA I.mu0
  rw [ht.cst_eq] at e
  exact Nat.succ_ne_self _ e
end GlobalTheory.Mem.Col2.TC.TwModel
