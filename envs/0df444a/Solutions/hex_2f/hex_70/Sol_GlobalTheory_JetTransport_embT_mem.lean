-- Prove2me | solution 1 for GlobalTheory.JetTransport.embT_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T14:01:49.744085+00:00
-- url     : https://prove2.me/submissions/b1005282-7f64-4ed1-803e-f69e701525ba

import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_8b.hex_6f.Def_Formalism_LocalToGlobal_KernelLattices_LateralTheory
import Definitions.hex_4c.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IteratedFDerivAlgebraicDirectionsJetTransport

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Classical Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker GlobalTheory.MomN
noncomputable section
open GlobalTheory GlobalTheory.JetTransport
variable {D : D7} {N N' : ℕ}
namespace GlobalTheory.JetTransport
theorem _root_.solution (τ : D.what₂.Tau) (x : D.host.E) : embT D τ x ∈ Qbar :=
  mem_algebraicClosure_iff.2 ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x).algHom (embT D τ).toRatAlgHom)
end GlobalTheory.JetTransport
