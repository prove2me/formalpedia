-- Prove2me | solution 2 for GlobalTheory.HolRead.Holo.hasStrict_expFr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T18:29:58.262469+00:00
-- url     : https://prove2.me/submissions/d809b495-5a1f-4f2a-9457-b394bb383777

import Mathlib
import Definitions.hex_36.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothReal
import Definitions.hex_69.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramSchmidtFlagDomainOrthonormalFramesStatement
import Definitions.hex_47.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DifferentiableOnFramesOfKilledNilpotentDerivativ
import Theorems.hex_77.hex_5e.Thm_GlobalTheory_HolRead_Holo_hasStrict_exp_entry

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.HolRead Filter
open scoped Topology Classical
open GlobalTheory GlobalTheory.HolRead GlobalTheory.HolRead.Holo
variable {E : Type} [Field E] {Ψ : Finset (E →+* ℂ)} {r : ℕ}
namespace GlobalTheory.HolRead.Holo
theorem _root_.solution : HasStrictFDerivAt (expFr : Frame Ψ r → Frame Ψ r) (ContinuousLinearMap.id ℝ _) 0 := by
  refine hasStrictFDerivAt_pi'.2 fun τ => hasStrictFDerivAt_pi'.2 fun a => hasStrictFDerivAt_pi'.2 fun c => ?_
  have h := (hasStrict_exp_entry a c).comp (0 : Frame Ψ r)
    (ContinuousLinearMap.proj τ : Frame Ψ r →L[ℝ] (Fin r → Fin r → ℂ)).hasStrictFDerivAt
  exact h
end GlobalTheory.HolRead.Holo
