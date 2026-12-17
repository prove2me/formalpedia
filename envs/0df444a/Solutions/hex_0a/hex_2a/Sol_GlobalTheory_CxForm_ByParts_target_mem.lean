-- Prove2me | solution 1 for GlobalTheory.CxForm.ByParts.target_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T15:33:52.323996+00:00
-- url     : https://prove2.me/submissions/c752dacd-b450-4cd5-bb86-73c418c7c17c

import Mathlib
import Definitions.hex_ea.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineSCShortExact
import Definitions.hex_13.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothFormsCalculusHolomorphicAtlasStatement
import Definitions.hex_ca.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolAtlasTopFormIntegralFiniteAdditiveHomogeneousStatement
import Definitions.hex_c3.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralDelDbarZeroStatement
import Definitions.hex_39.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DelOperatorAtDbarOperatorAtLeibnizOfCommute
import Definitions.hex_f4.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DelOperatorAtDbarOperatorAtLinearLocal
import Definitions.hex_0d.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarSumLeibniz
import Definitions.hex_f7.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicDelOperatorAtSumSmulLeibniz
import Definitions.hex_ed.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DdcIntegrationByParts
import Theorems.hex_9f.hex_05.Thm_GlobalTheory_DivisibleUnits_target
import Theorems.hex_f9.hex_9d.Thm_GlobalTheory_FibreFlat_FlatOver_target
import Theorems.hex_cd.hex_43.Thm_GlobalTheory_NatMulMemUnitaryExistence_target


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open MeasureTheory Filter
open GlobalTheory GlobalTheory.CxForm GlobalTheory.LineForm
open GlobalTheory.GoodMetric (coordVec)
open ReciprocityTheory.L2DbarEstimates (V)
open scoped ContDiff Topology
open GlobalTheory GlobalTheory.CxForm GlobalTheory.CxForm.ByParts
variable {M : Type} [TopologicalSpace M] {n : ℕ} (A : HolAtlas M n)
namespace GlobalTheory.CxForm.ByParts
theorem _root_.solution (x : A.Pt) : (A.e x.1.1).target ∈ 𝓝 x.crd :=
  (A.e x.1.1).open_target.mem_nhds (x.ch.map_source x.2)
end GlobalTheory.CxForm.ByParts
