-- Prove2me | solution 1 for GlobalTheory.ThetaConj.CjF.mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T11:27:49.628285+00:00
-- url     : https://prove2.me/submissions/280d05cd-63bf-4aa9-9253-ff451056025a

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_18.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_PderivIterEqPderivListOfDifferentiableOn
import Definitions.hex_b2.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsTraceCompatibleTorusEmbeddingStandardTorus
import Theorems.hex_e7.hex_93.Thm_GlobalTheory_ThetaConj_cj_mul
import Theorems.hex_85.hex_eb.Thm_GlobalTheory_ThetaConj_taylor_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.ThetaConj
namespace GlobalTheory.ThetaConj
namespace CjF
theorem _root_.solution {D : D7} {N N' : ℕ} {M : IntermediateField ℚ ℂ} {ρ : M →ₐ[ℚ] ℂ}
    {F F' : VC D N N' → ℂ} (h : CjF D M ρ F F') {c : ℂ} (hc : c ∈ M) :
    CjF D M ρ (fun z => c * F z) (fun z => cj M ρ c * F' z) :=
  ⟨h.1.const_mul c, h.2.1.const_mul _, fun α => by
    rw [taylor_mul D _ h.1, taylor_mul D _ h.2.1, cj_mul ρ hc (h.2.2 α).1, (h.2.2 α).2]
    exact ⟨mul_mem hc (h.2.2 α).1, rfl⟩⟩
end CjF
end GlobalTheory.ThetaConj
