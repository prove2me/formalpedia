-- Prove2me | solution 1 for GlobalTheory.IndEq.funOf_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T03:03:37.958573+00:00
-- url     : https://prove2.me/submissions/3c0343fc-5610-4aad-9883-c9ed41939945

import Mathlib
import Definitions.hex_b1.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinePlace
import Definitions.hex_ce.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorIntMMemSB
import Definitions.hex_e8.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducedTwoBlockEquiv
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter Topology
open GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.LeviBlockExponent GlobalTheory.CuspBlock GlobalTheory.JacLineSplit GlobalTheory.SplitWeil GlobalTheory.SplitFlip GlobalTheory.KSplit
open GlobalTheory GlobalTheory.IndEq
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.IndEq
theorem _root_.solution (b : Fin 2 → ℕ) (χ : Fin 2 → kˣ →* ℂˣ) : Function.Injective (funOf b χ) :=
  fun _ _ h => Subtype.ext (Subtype.ext h)
end GlobalTheory.IndEq
