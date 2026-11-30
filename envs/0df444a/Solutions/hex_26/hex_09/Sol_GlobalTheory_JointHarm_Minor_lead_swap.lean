-- Prove2me | solution 1 for GlobalTheory.JointHarm.Minor.lead_swap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T01:54:03.377432+00:00
-- url     : https://prove2.me/submissions/91af7006-0d8e-473c-b59e-0e9b167ce8a5

import Mathlib
import Definitions.hex_f8.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ISupEigenspaceEqTop
import Definitions.hex_72.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DerivationProdPow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.Capelli Formalism.BasicNotions.TH GlobalTheory.JointHarm
open GlobalTheory GlobalTheory.JointHarm GlobalTheory.JointHarm.Minor
variable {σ : Type} {p r : ℕ}
namespace GlobalTheory.JointHarm.Minor
theorem _root_.solution (z : Fin p × Fin r → σ) {n : ℕ} (hp : n ≤ p) (hr : n ≤ r) :
    lead (fun w : Fin r × Fin p => z w.swap) hr hp = lead z hp hr := by
  unfold lead
  rw [← Matrix.det_transpose]
  congr 1
end GlobalTheory.JointHarm.Minor
