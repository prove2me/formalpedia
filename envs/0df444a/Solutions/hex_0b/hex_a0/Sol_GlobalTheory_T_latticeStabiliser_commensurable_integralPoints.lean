-- Prove2me | solution 1 for GlobalTheory.T.latticeStabiliser_commensurable_integralPoints
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T14:17:05.785363+00:00
-- url     : https://prove2.me/submissions/770c1e8a-dba2-4b45-a5fd-08ac5fc896e4

import Mathlib
import Definitions.hex_3a.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LatticeStabiliserCommensurableIntegralPoints
import Mathlib
import Definitions.hex_e7.hex_b4.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GFrames
import Definitions.hex_71.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CommonStabilizerStabilizersCommensurableVolume
import Definitions.hex_b3.hex_18.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianLatticeMassEqFinprodLocalStatement
import Definitions.hex_2e.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LatticeStabiliserCommensurableIntegralPointsStatement
import Theorems.hex_75.hex_af.Thm_GlobalTheory_HL_CommInt_stabL_relIndex_K0_ne_zero_of_four_mul_add_seven_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.HL
open scoped Pointwise Classical
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {sig : E →ₐ[F] E} (A : Places F E sig) (r k : ℕ) (G : GFrames A r k), 4 * r + 7 ≤ k → ∀ Λ : G.Lt, Submodule.IsLattice E Λ → (G.stabL Λ).relIndex G.K0 ≠ 0 ∧ G.K0.relIndex (G.stabL Λ) ≠ 0 := by
  first | exact @GlobalTheory.HL.CommInt.stabL_relIndex_K0_ne_zero_of_four_mul_add_seven_le | exact GlobalTheory.HL.CommInt.stabL_relIndex_K0_ne_zero_of_four_mul_add_seven_le | (intros; apply GlobalTheory.HL.CommInt.stabL_relIndex_K0_ne_zero_of_four_mul_add_seven_le <;> assumption)
end _root_.GlobalTheory.T
