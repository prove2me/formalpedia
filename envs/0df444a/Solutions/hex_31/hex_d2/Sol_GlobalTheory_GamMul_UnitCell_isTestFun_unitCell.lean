-- Prove2me | solution 1 for GlobalTheory.GamMul.UnitCell.isTestFun_unitCell
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T08:07:09.458454+00:00
-- url     : https://prove2.me/submissions/73f88f1a-f415-4b43-b2a4-7870003b7b6b

import Mathlib
import Definitions.hex_bd.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCuspSpaceBot
import Definitions.hex_b0.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasCompactSupportDescend
import Definitions.hex_7b.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantIntegralUnipotentCompactStatement
import Definitions.hex_99.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmallOpenCompactNormalStatement
import Definitions.hex_a0.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvariantIntegralVanishesIwahori
import Theorems.hex_fa.hex_5f.Thm_GlobalTheory_GamMul_UnitCell_setOf_eq_mul
import Theorems.hex_fb.hex_7e.Thm_GlobalTheory_LocLanglands_InvInt_isTestFun_indicator


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix MeasureTheory
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.Whittaker GlobalTheory.LocLanglands GlobalTheory.GamMul DiscreteGroups.sglob.LConv
open scoped Pointwise
noncomputable section
open GlobalTheory GlobalTheory.GamMul GlobalTheory.GamMul.UnitCell
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {m : ℕ}
namespace GlobalTheory.GamMul.UnitCell
theorem _root_.solution :
    IsTestFun (Set.indicator {g : GL (Fin m) k | ∃ u ∈ unipB k (Fin m), ∃ c ∈ KO k (Fin m), g = u * c}
      (fun _ => (1 : ℂ))) := by
  rw [setOf_eq_mul]
  exact InvInt.isTestFun_indicator
end GlobalTheory.GamMul.UnitCell
