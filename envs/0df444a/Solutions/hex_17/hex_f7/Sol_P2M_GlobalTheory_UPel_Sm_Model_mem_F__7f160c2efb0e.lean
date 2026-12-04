-- Prove2me | solution 1 for P2M_GlobalTheory_UPel_Sm_Model_mem_F__7f160c2efb0e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T06:07:53.598567+00:00
-- url     : https://prove2.me/submissions/3a183289-eb24-4007-ad5a-0dab0cbdfd93

import Mathlib
import Definitions.hex_b6.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_InfUniv
import Definitions.hex_f2.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsObjMap
import Definitions.hex_da.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ObjMapCompAlt
import Definitions.hex_b1.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LbIsoPullCompOfEq
import Definitions.hex_bd.hex_1c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KottwitzDimSignatureOneOne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UPel GlobalTheory.UPel.Sm GlobalTheory.UPel.Sm.Model
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel
variable (k : Type) [Field k]
namespace GlobalTheory.UPel.Sm.Model
theorem _root_.solution (x : Fin 4 → k) : x ∈ F₄ k ↔ x 1 = 0 ∧ x 2 = 0 := Iff.rfl
end GlobalTheory.UPel.Sm.Model
