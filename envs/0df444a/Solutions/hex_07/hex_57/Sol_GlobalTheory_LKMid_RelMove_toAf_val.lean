-- Prove2me | solution 1 for GlobalTheory.LKMid.RelMove.toAf_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T05:39:58.950607+00:00
-- url     : https://prove2.me/submissions/15665ae3-aaf5-4873-9932-90f98073f4bb

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_1b.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KottwitzIsogenyClassPointSumCompMulEquivStatement
import Definitions.hex_87.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelatedPairsSamePolarizationStatement
import Definitions.hex_55.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KottwitzPairTermEqPointSumAnyTrivialisationStatement
import Definitions.hex_ba.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TermEqOfSimilitudeRel
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.LKMid GlobalTheory.LKMid.RelMove
variable {p : ℕ} [Fact p.Prime] {G : HTGroup p}
namespace GlobalTheory.LKMid.RelMove
theorem _root_.solution (P : Pair G) (x : (AfP p ⊗[ℚ] G.C)ˣ) (t : (AfP p)ˣ) (hx : Triv G (AfP p) P.β x t) (v : P.cent) :
    ((P.toAf x t hx v : G.GAf) : (AfP p ⊗[ℚ] G.C)ˣ × (AfP p)ˣ) =
      (x * Units.map (inC G (AfP p)).toMonoidHom v.1.1 * x⁻¹, Units.map (algebraMap ℚ (AfP p)).toMonoidHom v.1.2) :=
  rfl
end GlobalTheory.LKMid.RelMove
