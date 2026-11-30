-- Prove2me | solution 1 for GlobalTheory.JointHarm.Minor.lead_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T02:12:29.466216+00:00
-- url     : https://prove2.me/submissions/8a57fc53-fb9b-42b9-9ed1-8f1f3bf57afe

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
    lead z hp hr ∈ supported ℂ (Set.range z) := by
  have hx : ∀ c d : Fin n, (X (z (Fin.castLE hp c, Fin.castLE hr d)) : MvPolynomial σ ℂ) ∈
      supported ℂ (Set.range z) :=
    fun c d => MvPolynomial.X_mem_supported.mpr (Set.mem_range_self _)
  let N : Matrix (Fin n) (Fin n) (supported ℂ (Set.range z)) := Matrix.of fun c d => ⟨_, hx c d⟩
  have e : lead z hp hr = ((supported ℂ (Set.range z)).val.toRingHom.mapMatrix N).det := by
    unfold lead
    congr 1
  rw [e, ← RingHom.map_det]
  exact N.det.2
end GlobalTheory.JointHarm.Minor
