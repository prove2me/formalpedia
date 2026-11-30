-- Prove2me | solution 1 for Formalism.L2.Ker.I3.JetMomEq.splitIntegrality_of_packetIntegrality
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:47:23.580108+00:00
-- url     : https://prove2.me/submissions/24d6e51e-53f4-4723-9618-96a0a4d58b04

import Mathlib
import Definitions.hex_4d.hex_96.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_JetMomTA
import Definitions.hex_83.hex_14.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_JetMomEquiv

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
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} (B : Base D cc δ) (χ : IdE D → ℂ)
namespace Formalism.L2.Ker.I3.JetMomEq
theorem _root_.solution (h : int22 D B.tor (B.eNat χ)) {q : ℕ} [Fact q.Prime] (lam : Qbar →+* ℂ_[q])
    (hs : JetMomA.SplitK D q) (hd : q ≠ D.host.d) : IntSplit D cc δ B χ q lam := by
  intro N N' L L' hA F hF
  obtain ⟨-, h2, h3⟩ := (h q lam N N' L L' hA).1 hd F hF
  exact ⟨h3 hs, h2⟩
end Formalism.L2.Ker.I3.JetMomEq
