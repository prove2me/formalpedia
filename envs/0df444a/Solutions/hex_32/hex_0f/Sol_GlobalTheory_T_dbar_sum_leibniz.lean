-- Prove2me | solution 1 for GlobalTheory.T.dbar_sum_leibniz
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-07T19:25:14.69607+00:00
-- url     : https://prove2.me/submissions/6acec7d9-2084-44d9-b229-9289acbb8b7a

import Mathlib
import Definitions.hex_0d.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarSumLeibniz
import Mathlib
import Definitions.hex_d5.hex_12.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsTypeIsRealConst_d34033258439b38c
import Definitions.hex_5c.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarSumLeibnizStatement
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_CxForm_dbarAt_sum_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Set Filter Topology
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.GoodMetric (coordVec)
open GlobalTheory.CxForm
open scoped ComplexConjugate ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {n : ℕ} {ι : Type} [Fintype ι] {c : ι → V n → ℂ} {F : ι → V n → Alt n} {v : V n}, (∀ i, DifferentiableAt ℝ (c i) v) → (∀ i S, DifferentiableAt ℝ (fun x => (bas n).repr (F i x) S) v) → dbarAt (fun x => ∑ i, c i x • F i x) v = ∑ i, ((∑ a, GlobalTheory.dbar (c i) v (coordVec a) • dzb a) * F i v + c i v • dbarAt (F i) v) := by
  first | exact @GlobalTheory.CxForm.dbarAt_sum_smul | exact GlobalTheory.CxForm.dbarAt_sum_smul | (intros; apply GlobalTheory.CxForm.dbarAt_sum_smul <;> assumption)
end _root_.GlobalTheory.T
