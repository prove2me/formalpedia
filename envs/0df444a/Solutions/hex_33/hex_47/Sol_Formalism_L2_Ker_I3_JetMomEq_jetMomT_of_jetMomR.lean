-- Prove2me | solution 1 for Formalism.L2.Ker.I3.JetMomEq.jetMomT_of_jetMomR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:40:52.559134+00:00
-- url     : https://prove2.me/submissions/53a78f8b-466d-40bb-b066-d1aca2a3b9f7

import Mathlib
import Definitions.hex_4d.hex_96.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_JetMomTA
import Definitions.hex_83.hex_14.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_JetMomEquiv
import Theorems.hex_9a.hex_f3.Thm_Formalism_L2_Ker_I3_JetMomEq_momSplit_of_momSplitR

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker Formalism.L2.Ker.I3 Formalism.L2.Ker.I3.JetMomEq
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker Formalism.L2.Ker.I3.JetMomA
variable (D : D7) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (B : Base D cc δ) (χ : IdE D → ℂ) (q : ℕ) [Fact q.Prime]
  (lam : Qbar →+* ℂ_[q]) (Ω : ℂ_[q])
namespace Formalism.L2.Ker.I3.JetMomEq
theorem _root_.solution (h : JetMomR) : JetMomT := by
  intro D cc δ B hc hd χ hχ q _ hs hcop lam
  obtain ⟨hI, hR, hM3⟩ := h D cc δ B hc hd χ hχ q hs hcop lam
  exact ⟨hI, momSplit_of_momSplitR D cc δ B χ q lam hR, hM3⟩
end Formalism.L2.Ker.I3.JetMomEq
