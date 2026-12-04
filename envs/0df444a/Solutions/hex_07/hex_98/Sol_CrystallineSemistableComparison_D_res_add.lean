-- Prove2me | solution 1 for CrystallineSemistableComparison.D.res_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T17:08:34.05165+00:00
-- url     : https://prove2.me/submissions/aba7dc02-26ff-4909-95f8-f6017e414203

import Mathlib
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_72.hex_5f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_ObFacts
import Definitions.hex_a0.hex_a2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_ResKill
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory TensorProduct GroundTheory.PAdicHodge CrystallineSemistableComparison.CH
universe w v u v' u' v'' u''
open CrystallineSemistableComparison CrystallineSemistableComparison.D
universe w₁
variable {R : Type} [CommRing R]
namespace CrystallineSemistableComparison.D
theorem _root_.solution {K : Cx.{w} R} {M : Type w₁} [AddCommGroup M] [Module R M] {ε : M →ₗ[R] K.X 0} {a b : R}
    (ha : K.ResUpTo a ε) (hb : K.ResUpTo b ε) : K.ResUpTo (a + b) ε := by
  refine ⟨ha.1, fun x hx => ?_, fun y hy => ?_, fun n y hy => ?_⟩
  · rw [add_smul, ha.2.1 x hx, hb.2.1 x hx, add_zero]
  · obtain ⟨x, hx⟩ := ha.2.2.1 y hy
    obtain ⟨x', hx'⟩ := hb.2.2.1 y hy
    exact ⟨x + x', by rw [map_add, hx, hx', add_smul]⟩
  · obtain ⟨x, hx⟩ := ha.2.2.2 n y hy
    obtain ⟨x', hx'⟩ := hb.2.2.2 n y hy
    exact ⟨x + x', by rw [map_add, hx, hx', add_smul]⟩
end CrystallineSemistableComparison.D
